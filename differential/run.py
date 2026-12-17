#!/usr/bin/env python3
"""Compare Icarus execution of source RTL with both Lean evaluators."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from random import Random
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
SEED = 0xF034
# Port order here fixes stimulus packing independently of the translator.
# Clocked fixtures use a separate clk input and active-low synchronous reset.
CASES = {
    "arithmetic": (
        dict(a=5, b=3, u=3),
        dict(sum=9, delta=9, product=9, wrapped=4, mixed=8, comparisons=6, reductions=8),
    ),
    "shifts": (
        dict(a=5, amount=7),
        dict(asr=9, lsr=9, lsl=9, truncated=3, narrow=5, narrow_lsr=5),
    ),
    "hierarchy": (
        dict(a=24, b=24, choose=8),
        dict(packed_lanes=24, extra=5, rearranged=37),
    ),
    "wide": (
        dict(a=67, b=35),
        dict(product=102, sum=68, permuted=70),
    ),
    "memory": (
        dict(reset_n=1, write_en=2, read_addr=2, write_addr=2, data_in=8),
        dict(sampled=8, live=8),
    ),
    "sequential": (
        dict(reset_n=1, enable=1, swap=1, bypass=1, data_in=9),
        dict(x=9, y=9, count=4, visible=9),
    ),
}


def command(args, cwd=ROOT):
    proc = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=180)
    if proc.returncode:
        raise RuntimeError(f"{args} exited {proc.returncode}\n{proc.stdout[-3000:]}\n{proc.stderr[-3000:]}")
    return proc.stdout


def stimulus(name, width):
    if name in ("arithmetic", "shifts"):
        return list(range(1 << width))
    rng = Random(SEED)
    if "reset_n" in CASES[name][0]:
        return [(int(i % 103 != 0) << (width - 1)) | rng.getrandbits(width - 1)
                for i in range(512)]
    mask = (1 << width) - 1
    directed = [0, mask] + [n for i in range(width) for n in (1 << i, mask ^ (1 << i))]
    return directed + [rng.getrandbits(width) for _ in range(512 - len(directed))]


def testbench(inputs, outputs, n, clocked):
    pins = list(inputs) + list(outputs)
    decl = [f"{kind} [{w-1}:0] {k};" for kind, ports in (("reg", inputs), ("wire", outputs))
            for k, w in ports.items()]
    sample = '$display("TRACE %0d", {' + ", ".join(outputs) + '});'
    if clocked:
        decl.append("reg clk = 0;")
        pins.append("clk")
        # Allow nonblocking assignments and all combinational updates to settle.
        sample = f"if (i != 0) {sample}\n#1 clk = 1; #1 clk = 0; #1 {sample}"
    return f"""module test;
    {' '.join(decl)}
    dut instance0({', '.join(f'.{p}({p})' for p in pins)});
    reg [{sum(inputs.values())-1}:0] rows[0:{n-1}];
    integer i;
    initial begin
        $readmemh("stim.hex", rows);
        for (i = 0; i < {n}; i = i+1) begin
            {{{', '.join(inputs)}}} = rows[i];
            #1 {sample}
        end
    end
endmodule
"""


def check_ports(meta, inputs, outputs, clocked):
    for bank, expected in (("inputs", inputs), ("outputs", outputs)):
        ports = meta[bank]
        actual = {p["name"]: p["width"] for p in ports}
        if len(actual) != len(ports) or len({p["id"] for p in ports}) != len(ports):
            raise ValueError(f"duplicate names or IDs in {bank}")
        if clocked and bank == "inputs":
            expected = dict(expected, clk=1)
        if actual != expected:
            raise ValueError(f"{bank} changed from {expected} to {actual}")
    if meta["choices"]:
        raise ValueError("unexpected nondeterminism")
    if meta["clock"] != ({"name": "clk", "edge": "rising"} if clocked else None):
        raise ValueError("clock mismatch")
    if bool(meta["registers"]) != clocked:
        raise ValueError("unexpected register bank")


def lean_check(case, meta, inputs, outputs, clocked, path):
    ids = {p["name"]: p["id"] for p in meta["inputs"]}
    stmts = []
    shift = sum(inputs.values())
    for name, w in inputs.items():
        shift -= w
        stmts.append(f"let v := write v {w} {ids[name]} (row >>> {shift})")
    ids = {p["name"]: p["id"] for p in meta["outputs"]}
    value = "(0 : Nat)"
    for name, w in outputs.items():
        value = f"(Nat.add (Nat.shiftLeft {value} {w}) (out {w} {ids[name]}).toNat)"
    initialize = "\n    ".join(stmts)
    observations = """if _i > 0 then sample handle output
    let (_, post) := source.cachedTick next v
    let (_, compiledPost) := target.cachedTick compiledNext v
    checkOutputs post compiledPost
    sample handle post""" if clocked else "sample handle output"
    return f"""
namespace Differential
open Verilog2Lean.Circuit Generated

def sample (handle : IO.FS.Handle) (out : Env) : IO Unit :=
  handle.putStrLn ("TRACE " ++ toString ({value} : Nat))

def checkOutputs (a b : Env) : IO Unit := do
  for p in design.outputs do
    unless a p.width p.id == b p.width p.id do
      throw (IO.userError "{case} compiled observation differs")

def runCheck : IO Unit := do
  let start ← IO.monoMsNow
  let text ← IO.FS.readFile {json.dumps(str(path))}
  let handle ← IO.FS.Handle.mk {json.dumps(str(path.with_name("observed.txt")))} .write
  let mut state : Env := zeros
  let source := design.source
  let target := design.program
  for (line, _i) in ((text.splitOn "\\n").filter (· != "")).zipIdx do
    let row := line.toNat!
    let v := zeros
    {initialize}
    let (next, output) := source.cachedTick state v
    let (compiledNext, compiledOutput) := target.cachedTick state v
    for p in design.next do
      unless next p.width p.id == compiledNext p.width p.id do
        throw (IO.userError "{case} compiled next state differs")
    checkOutputs output compiledOutput
    {observations}
    state := next
  handle.putStrLn ("ELAPSED " ++ toString ((← IO.monoMsNow) - start))
  handle.flush

end Differential
"""


def unpack(value, ports):
    result = {}
    for name, w in reversed(ports.items()):
        result[name] = value % (1 << w)
        value >>= w
    return result


def trace(text, expected, width, prefix="TRACE "):
    data = [line[len(prefix):] for line in text.splitlines() if line.startswith(prefix)]
    if len(data) != expected or any(not x.isdecimal() or int(x) >= 1 << width for x in data):
        raise ValueError(f"expected {expected} known {width}-bit values, got {len(data)} samples "
                         f"with unknowns {[x for x in data if not x.isdecimal()][:4]}")
    return [int(x) for x in data]


def prepare(name, directory):
    inputs, outputs = CASES[name]
    clocked = "reset_n" in inputs
    rows = stimulus(name, sum(inputs.values()))
    rtl = ROOT / "differential" / (name + ".sv")
    count = 2 * len(rows) - 1 if clocked else len(rows)
    width = sum(outputs.values())
    directory.mkdir(parents=True)
    (directory / "bench.sv").write_text(testbench(inputs, outputs, len(rows), clocked))
    (directory / "stim.hex").write_text("".join(f"{r:x}\n" for r in rows))
    decimals = directory / "stim.txt"
    decimals.write_text("".join(f"{r}\n" for r in rows))
    command(["iverilog", "-g2012", "-s", "test", "-o", "sim", rtl, "bench.sv"], directory)
    original = trace(command(["vvp", "sim"], directory), count, width)
    model = directory / "Dut.lean"
    command([sys.executable, "-m", "verilog2lean", rtl.relative_to(ROOT),
             "--top", "dut", "--out", model])
    meta = json.loads(model.with_suffix(".json").read_text())
    check_ports(meta, inputs, outputs, clocked)
    source_hash = hashlib.sha256(rtl.read_bytes()).hexdigest()
    if [entry["sha256"] for entry in meta["sources"]] != [source_hash]:
        raise ValueError("source hash mismatch")
    if meta["lean_sha256"] != hashlib.sha256(model.read_bytes()).hexdigest():
        raise ValueError("Lean model hash mismatch")
    # A second Icarus run isolates discrepancies introduced during synthesis.
    net = directory / "Synthesis.v"
    command([os.environ.get("YOSYS", "yosys"), "-q", "-p",
             meta["synthesis"] + f'; write_verilog -noattr "{net}"'])
    command(["iverilog", "-g2012", "-s", "test", "-o", "netsim", net, "bench.sv"], directory)
    synthesized = trace(command(["vvp", "netsim"], directory), count, width)
    compare(name, "Yosys", rows, original, synthesized)
    # A fresh enclosing namespace per case allows a single Lean invocation.
    header, body = model.read_text().split("\n", 1)
    if header != "import Verilog2Lean.Validate":
        raise ValueError(f"unexpected model header {header!r}")
    code = (f"namespace Fixture_{name}\n" + body
            + lean_check(name, meta, inputs, outputs, clocked, decimals)
            + f"end Fixture_{name}\n")
    record = dict(case=name, source_sha256=source_hash, model_sha256=meta["lean_sha256"],
                  output_sha256=hashlib.sha256(json.dumps(original).encode()).hexdigest(),
                  input_sha256=hashlib.sha256(decimals.read_bytes()).hexdigest(),
                  vectors=len(rows), observations=count, output_bits=width)
    return code, record, original, rows


def compare(name, backend, rows, original, replay):
    inputs, outputs = CASES[name]
    clocked = "reset_n" in inputs
    for i, (v, l) in enumerate(zip(original, replay, strict=True)):
        if v != l:
            idx = (i + 1) // 2 if clocked else i
            phase = ("pre" if i % 2 else "post") if clocked else "comb"
            raise ValueError(f"{name} {phase} sample {i}, input {idx} {unpack(rows[idx], inputs)}: "
                             f"Icarus {unpack(v, outputs)} {backend} {unpack(l, outputs)}")


def replay_batch(directory, cases, batch, mode):
    check = directory / "Check.lean"
    code = Path(__file__).with_name("Evaluate.lean").read_text() + "".join(c[0] for c in batch)
    body = "\n".join(f"  Fixture_{name}.Differential.runCheck" for name in cases)
    if mode == "eval":
        check.write_text(code + "#eval do\n" + body + "\n")
        command(["lake", "env", "lean", check])
    else:
        # Native execution accelerates simulation only. No theorem relies on
        # native reduction. Lean still elaborates and checks the generated file.
        check.write_text(code + "def main : IO Unit := do\n" + body + "\n")
        cfile = directory / "Check.c"
        binary = directory / "replay"
        command(["lake", "env", "lean", "-R", directory, "-c", cfile, check])
        ir = ROOT / ".lake" / "build" / "ir" / "Verilog2Lean"
        libs = [ir / f"{m}.c" for m in ("Compiler", "Netlist", "Validate")]
        command(["lake", "env", "leanc", "-O2", "-o", binary, cfile, *libs])
        command(["lake", "env", binary])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=list(CASES))
    parser.add_argument("--report", type=Path)
    parser.add_argument("--mode", choices=("eval", "native"), default="eval")
    args = parser.parse_args()
    start = time.perf_counter()
    results = []
    with TemporaryDirectory() as td:
        cases = [args.case] if args.case else CASES
        batch = [prepare(name, Path(td) / name) for name in cases]
        replay_batch(Path(td), cases, batch, args.mode)
        for _, record, original, rows in batch:
            name = record["case"]
            replay = (Path(td) / name / "observed.txt").read_text()
            observed = trace(replay, len(original), record["output_bits"])
            record["lean_evaluation_ms"] = trace(replay, 1, 64, "ELAPSED ")[0]
            compare(name, "Lean", rows, original, observed)
            results.append(record)
            print(f"{name}: {len(original)} observations agreed", flush=True)
    report = dict(evidence="finite differential simulation", seed=SEED, cases=results,
                  python=sys.version.split()[0], mode=args.mode, model_api_tokens=0,
                  wall_seconds=round(time.perf_counter() - start, 3),
                  peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
                  if sys.platform.startswith("linux") else None,
                  iverilog=command(["iverilog", "-V"]).splitlines()[0],
                  lean=command(["lean", "--version"]).strip(),
                  yosys=command([os.environ.get("YOSYS", "yosys"), "-V"]).strip())
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()

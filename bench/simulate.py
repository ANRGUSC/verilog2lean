"""Compare a generated Lean model with Verilator on one random stimulus.

Verilator parses the original source with its own front end, so agreement
exercises parsing, elaboration, lowering and evaluation together. Registers
start at zero or at their declared initial value in both runs. A design with
choice inputs runs with all choices zero. Bits that differ are then compared
with a run on all ones. If the model leaves each of them open, the runs agree
up to open bits. Verilator has two values and its own reading of unknown and
out-of-range cases. For any other difference, a four-state Icarus run decides:
the model passes only if it denies no bit that Icarus knows. Where a case
statement has several matches, a last run lets the model take the branch that a
simulator takes, which is one of its allowed values. If Icarus cannot
run or knows no bit, the result stays inconclusive."""
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess

from verilog2lean.lower import LATCH, Circuit

ROOT = Path(__file__).resolve().parents[1]
CYCLES = 80
WARMUP = 6
SETTLE = 4
HARNESS = r'''#include "Vm.h"
#include "verilated.h"
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <vector>
template<class T> void put(T&p,const uint32_t*w){ if(sizeof(T)==8) p=(T)(((uint64_t)w[1]<<32)|w[0]); else p=(T)w[0]; }
template<std::size_t N> void put(VlWide<N>&p,const uint32_t*w){for(size_t i=0;i<N;i++)p[i]=w[i];}
template<class T> void show(const T&p){printf(" %llx",(unsigned long long)p);}
template<std::size_t N> void show(const VlWide<N>&p){printf(" ");for(size_t i=N;i--;)printf("%08x",p[i]);}
// Element order of an unpacked array port depends on its declaration. Do not guess.
template<class T,std::size_t N> void put(VlUnpacked<T,N>&,const uint32_t*)=delete;
template<class T,std::size_t N> void show(const VlUnpacked<T,N>&)=delete;
template<class T,std::size_t N> void put(T(&)[N],const uint32_t*)=delete;
template<class T,std::size_t N> void show(T(&)[N])=delete;
int main(int, char**argv){VerilatedContext c;Vm t{&c};std::ifstream f(argv[1]);std::vector<uint32_t> s;uint32_t x;while(f>>x)s.push_back(x);
const uint32_t*p=s.data();@LOW@ for(int k=0;k<@CYCLES@;k++){@SET@ t.eval();@SHOW@ @HIGH@ t.eval();@SHOW@ @LOW@ t.eval();@SHOW@} return 0;}
'''
DRIVER = '''
namespace Simulation
open Verilog2Lean.Circuit Generated
def load (row : Array Nat) (clk : Nat) (events : List Nat) : Env :=
  let t : Cache := (({ports} : List (Nat × Nat)).zipIdx).foldl (fun t (p, k) => t.insert p row[k]!) ∅
  let t := ({choices} : List (Nat × Nat × Nat)).foldl (fun t (w, i, v) => t.insert (w, i) v) t
  let t := ({clocks} : List Nat).foldl (fun t i => t.insert (1, i) clk) t
  overlay zeros (events.foldl (fun t i => t.insert (1, i) 1) t)
def emit (o : Env) : String :=
  "T" ++ String.join (({outputs} : List (Nat × Nat)).map fun (w, i) => " " ++ toString (o w i).toNat)
def run : IO Unit := do
  let p := design.program
  let mut s : Env := overlay zeros (({initial} : List (Nat × Nat × Nat)).foldl (fun t (w, i, v) => t.insert (w, i) v) (∅ : Cache))
  let text ← IO.FS.readFile {stimulus}
  for line in text.splitOn "\\n" do
    if line == "" then continue
    let row := ((line.splitOn " ").map String.toNat!).toArray
    for (before, after, events, edge) in ({phases} : List (Nat × Nat × List Nat × Bool)) do
      if edge then s := (p.cachedTick s (load row before events)).1
      for _ in List.range {settle} do s := (p.cachedTick s (load row after [])).1
      IO.println (emit (p.cachedTick s (load row after [])).2)
end Simulation
#eval Simulation.run
'''


def call(command, timeout, **extra):
    try:
        p = subprocess.run([str(x) for x in command], capture_output=True, text=True,
                           timeout=timeout, errors="replace", **extra)
        return p.returncode, p.stdout if p.returncode == 0 else p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return -9, "timeout"


def stimulus(ports, seed=7):
    rng, rows = random.Random(seed), []
    for k in range(CYCLES):
        row = []
        for p in ports:
            name, w = p["name"].lower(), p["width"]
            value = rng.getrandbits(w)
            if rng.random() < .15:
                value = rng.choice([0, (1 << w)-1, 1])
            if re.search(r"rst|reset|clr\b|clear", name) and w <= 4:
                low = bool(re.search(r"(n|ni|n_i|_b|_l|_low)$", name))
                active = k < WARMUP or rng.random() < .02
                value = 0 if active == low else (1 << w)-1
            row.append(value)
        rows.append(row)
    return rows


def icarus(design, info, clocks, data, rows, outputs, work):
    """Four-state run of the source on the same stimulus, or None."""
    name = lambda p: p["name"]
    if not all(re.fullmatch(r"[A-Za-z_]\w*", name(p)) for p in info["inputs"] + outputs):
        return None
    show = '$display("#V#' + " %b"*len(outputs) + '",' + ",".join(map(name, outputs)) + ");"
    level = lambda v: "".join(f"{n}={v};" for n in sorted(clocks))
    lines = [level(0)]
    for row in rows:
        lines.append("".join(f"{p['name']}={p['width']}'h{v:x};" for p, v in zip(data, row))
                     + f" #5000 {show} {level(1)} #5000 {show} {level(0)} #5000 {show}")
    pins = ", ".join(f".{name(p)}({name(p)})" for p in info["inputs"] + outputs)
    declared = [f"reg [{p['width']-1}:0] {p['name']};" for p in info["inputs"]]
    declared += [f"wire [{p['width']-1}:0] {p['name']};" for p in outputs]
    bench = work/"bench.sv"
    bench.write_text("`timescale 1ps/1ps\nmodule third_opinion;\n" + "\n".join(declared)
                     + f"\n{design['top']} dut({pins});\ninitial begin\n" + "\n".join(lines) + "\n$finish;\nend\nendmodule\n")
    code, _ = call(["iverilog", "-g2012", "-DSYNTHESIS", "-s", "third_opinion", "-o", work/"third", bench,
                    *[f"-I{d}" for d in design["incdirs"]], *design["files"]], 90)
    if code and shutil.which("sv2v"):
        code, text = call(["sv2v", "-DSYNTHESIS", *[f"-I{d}" for d in design["incdirs"]], *design["files"]], 60)
        if not code:
            (work/"converted.v").write_text(text)
            code, _ = call(["iverilog", "-g2012", "-s", "third_opinion", "-o", work/"third", bench, work/"converted.v"], 90)
    if code:
        return None
    code, log = call(["vvp", (work/"third").resolve()], 90, cwd=work.resolve()/"a/b/c/d/e/f")
    trace = [line.split()[1:] for line in log.splitlines() if line.startswith("#V#")]
    return trace if code == 0 and len(trace) == 3*len(rows) else None


def contradictions(trace, runs, first):
    """Known source bits, and those that every choice value of the model denies."""
    known = denied = 0
    for k in range(first, len(trace)):
        for j, word in enumerate(trace[k]):
            for b, bit in enumerate(reversed(word)):
                if bit in "01":
                    known += 1
                    denied += {(run[k][j] >> b) & 1 for run in runs} == {1 - int(bit)}
    return known, denied


def compare(design, c, work, dependencies=(), readings=()):
    """Grade one built circuit. Paths in `design` are relative to the current directory."""
    info = c.info
    if any(p.get("direction") == "inout" for p in info["inputs"]):
        return dict(status="skipped", reason="bidirectional port")
    outputs = [p for p in info["outputs"] if ":" not in p["name"] and not p["name"].endswith("$oe")]
    if not outputs:
        return dict(status="skipped", reason="no output port")
    if len(info["gates"]) > 4000 or sum(p["width"] for p in info["inputs"]+outputs) > 6000:
        return dict(status="skipped", reason="size")
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)
    names = {p["name"] for p in info["inputs"]}
    clocks = {e["clock"]["name"] for e in info["events"]}
    clocks |= {info["clock"]["name"]} if info["clock"] else set()
    clocks |= {r["name"].removeprefix("$previous.") for r in info["registers"] if r["kind"] == "$previous"} & names
    data = [p for p in info["inputs"] if p["name"] not in clocks]
    rows = stimulus(data)
    words = lambda v, w: [(v >> (32*i)) & 0xffffffff for i in range(max(1, (w+31)//32))]
    (work/"words.txt").write_text(" ".join(str(x) for row in rows for v, p in zip(row, data)
                                           for x in words(v, p["width"])) or "0")
    port = lambda n: "t." + n.replace("__", "___05F")
    level = lambda v: "".join(f"{port(n)}={v};" for n in sorted(clocks))
    text = HARNESS
    for key, value in dict(
            SET="".join(f"put({port(p['name'])},p);p+={len(words(0, p['width']))};" for p in data),
            SHOW='printf("#V#");' + "".join(f"show({port(p['name'])});" for p in outputs) + 'printf("\\n");',
            LOW=level(0), HIGH=level(1), CYCLES=str(CYCLES)).items():
        text = text.replace(f"@{key}@", value)
    (work/"main.cpp").write_text(text)
    here = Path.cwd()
    code, log = call(["verilator", "--cc", "--exe", "--build", "-j", "1", "-Wno-fatal", "-Wno-lint", "-Wno-style",
                      "--x-assign", "0", "--x-initial", "0", "--no-timing", "-DSYNTHESIS", "-DYOSYS",
                      "--prefix", "Vm", "--top-module", design["top"], "-Mdir", work/"obj", "-CFLAGS", "-O0",
                      "-MAKEFLAGS", "OPT_FAST=-O0 OPT_SLOW=-O0 OPT_GLOBAL=-O0 OBJCACHE=ccache", "-o", "sim",
                      *[f"-I{here/d}" for d in design["incdirs"]], *[here/f for f in design["files"]], work/"main.cpp"], 200)
    if "deleted function" in log:
        return dict(status="skipped", reason="unpacked array port")
    if code:
        return dict(status="skipped", reason="Verilator rejects the source", detail=log[-400:])
    # Simulators open memory images relative to their own directory at run time.
    # A nested directory leaves room for paths that start with "..".
    place = work.resolve()/"a/b/c/d/e/f"
    place.mkdir(parents=True)
    for row in dependencies:
        target = Path(os.path.normpath(place/row.get("literal", "/")))
        if target.is_relative_to(work.resolve()) and row.get("literal"):
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(row["path"], target)
    code, log = call([(work/"obj"/"sim").resolve(), (work/"words.txt").resolve()], 60, cwd=place)
    shutil.rmtree(work/"obj", ignore_errors=True)
    if code:
        return dict(status="skipped", reason="Verilator run failed", detail=log[-400:])
    # A distinct mark, since the design itself may print.
    expected = [[int(x, 16) for x in line.split()[1:]] for line in log.splitlines() if line.startswith("#V#")]
    events = lambda edge: [e["id"] for e in info["events"] if e["clock"]["edge"] == edge]
    edge = info["clock"]["edge"] if info["clock"] else None
    # Pure level models step only by settling. Synchronous models never settle.
    # A ripple chain needs one step for each derived clock.
    chain = sum(r["kind"] == "$previous" for r in info["registers"])
    settle = min(SETTLE + chain, 40) if c.levels else 2 if c.events or any(r["kind"] in LATCH for r in info["registers"]) else 0
    phase = lambda before, after, name: (
        f"({before}, {after}, {events(name) if name else []}, "
        f"{str(bool(name) and (c.events or edge == name)).lower()})")
    pairs = lambda xs: "[" + ", ".join(f"({', '.join(map(str, x))})" for x in xs) + "]"
    (work/"rows.txt").write_text("".join((" ".join(map(str, r)) or "0") + "\n" for r in rows))
    env = dict(os.environ, LEAN_PATH=str(ROOT/".lake/build/lib/lean"), LEAN_NUM_THREADS="1")

    def evaluate(ones, c=c):
        info, driver = c.info, DRIVER
        model = c.emit().replace("#print axioms compiled_trace\n", "").split("\n", 1)[1]
        outputs = [p for p in info["outputs"] if ":" not in p["name"] and not p["name"].endswith("$oe")]
        data = [p for p in info["inputs"] if p["name"] not in clocks]
        initial = [(r["width"], r["id"], hex(int(r.get("init", "0").replace("x", "0"), 2))) for r in info["registers"]]
        choices = [(p["width"], p["id"], hex((1 << p["width"])-1) if ones else 0) for p in info["choices"]]
        for key, value in dict(ports=pairs((p["width"], p["id"]) for p in data), choices=pairs(choices),
                               clocks=str([p["id"] for p in info["inputs"] if p["name"] in clocks]),
                               outputs=pairs((p["width"], p["id"]) for p in outputs), initial=pairs(initial),
                               stimulus=json.dumps(str((work/"rows.txt").resolve())), settle=str(settle),
                               phases="[" + ", ".join([phase(0, 0, None), phase(0, 1, "rising"), phase(1, 0, "falling")]) + "]").items():
            driver = driver.replace("{" + key + "}", value)
        check = work/"Check.lean"
        check.write_text((ROOT/"differential"/"Evaluate.lean").read_text() + "\n" + model + driver)
        code, log = call(["lean", "-s", "64000", check.resolve()], 150, env=env)
        if code:
            return code, log
        return 0, [[int(x) for x in line.split()[1:]] for line in log.splitlines() if line.startswith("T")]

    code, actual = evaluate(False)
    if code == -9:
        return dict(status="timeout")
    if code:
        return dict(status="lean error", detail=actual[-600:])
    if len(actual) != len(expected):
        return dict(status="harness error", detail=f"{len(actual)} samples against {len(expected)}")
    first = 3*WARMUP if info["registers"] else 0
    labels = [p["name"] for p in outputs]
    wrong = [(k, n, a, b) for k in range(first, len(actual)) for n, a, b in zip(labels, actual[k], expected[k]) if a != b]
    moving = sum(len({r[j] for r in expected[first:]}) > 1 for j in range(len(labels)))
    result = dict(outputs=len(labels), moving=moving, choices=len(info["choices"]))
    if wrong:
        runs = [actual]
        if info["choices"]:
            # A difference is explained if the model leaves exactly those bits open.
            code, other = evaluate(True)
            if code == 0:
                runs.append(other)
                if all((actual[k][j] ^ expected[k][j]) & ~(actual[k][j] ^ other[k][j]) == 0
                       for k in range(first, len(actual)) for j in range(len(labels))):
                    return dict(result, status="agree up to open bits", differences=len(wrong))
        result.update(differences=len(wrong), ports=sorted({w[1] for w in wrong})[:6], first=str(wrong[0]))
        trace = icarus(design, info, clocks, data, rows, outputs, work)
        if trace is not None:
            known, denied = contradictions(trace, runs, first)
            result.update(icarus_known=known, icarus_denied=denied)
            if known and not denied:
                return dict(result, status="agree with Icarus, not Verilator")
        # The real value of a conflict depends on the state. Follow a simulator.
        for order in ("first", "last") if info["choices"] else ():
            w = Circuit(c.module, True, events=c.events, ports_only=c.ports_only, features=c.features, witness=order).build()
            code, run = evaluate(False, w)
            if code == 0 and (run[first:] == expected[first:] or (
                    trace is not None and contradictions(trace, [run], first)[1] == 0 < result["icarus_known"])):
                return dict(result, status="agree for a chosen branch")
        if any(r["reading"] != "not scanned" for r in readings):
            return dict(result, status="differs under a declared reading")
        return dict(result, status="mismatch" if result.get("icarus_denied") else "inconclusive")
    return dict(result, status="agree")

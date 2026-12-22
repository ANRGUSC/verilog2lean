#!/usr/bin/env python3
"""Compare automatic-mode models with four-state Icarus runs of the source.

Every sample sets all inputs, clocks included, waits for the design to settle
and reads the outputs. Icarus values that are x or z impose no constraint on
the model. The report counts them so that a mostly unknown run is visible."""
import json
import os
from pathlib import Path
from random import Random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verilog2lean.automatic import automatic  # noqa: E402
from verilog2lean.frontend import Options, elaborate  # noqa: E402
from verilog2lean.lower import Circuit  # noqa: E402

SETTLE = 4
# Clocks alternate each sample. `drive` gives the idle condition of a pad.
CASES = dict(
    gated=dict(clocks=["clk"], first=dict(clear_n=0), rare=dict(clear_n=0), hold=["d"]),
    pads=dict(clocks=[], drive=dict(bus="!oe", line="!oe && !sel")),
    divide=dict(clocks=[]),
    store=dict(clocks=["clk"], hold=["lanes", "second", "wa", "wb", "d", "e"]),
    setreset=dict(clocks=["clk"], first=dict(clr=1, set=0), rare=dict(clr=1, set=1), hold=["d"]),
    unknowns=dict(clocks=[]),
)
SAMPLES = 1200


def run(command, cwd=None, env=None):
    p = subprocess.run([str(x) for x in command], cwd=cwd, env=env, capture_output=True, text=True, timeout=240)
    if p.returncode:
        raise RuntimeError(f"{command} exited {p.returncode}\n{p.stdout[-2000:]}{p.stderr[-2000:]}")
    return p.stdout


def stimulus(case, ports):
    rng, rows, level = Random(20), [], 0
    for k in range(SAMPLES):
        level ^= 1
        row = {}
        for p in ports:
            name, w = p["name"], p["width"]
            if name in case["clocks"]:
                row[name] = level
            elif k < 4 and name in case.get("first", {}):
                row[name] = case["first"][name]
            elif name in case.get("rare", {}):
                asserted = case["rare"][name]
                row[name] = asserted if rng.random() < .06 else 1 - asserted
            elif name in case.get("hold", []) and level and rows:
                row[name] = rows[-1][name]  # Data is stable when the clock rises.
            else:
                row[name] = rng.getrandbits(w)
        rows.append(row)
    return rows


def simulate(name, case, info, rows, work):
    inputs = info["inputs"]
    inout = {p["name"] for p in inputs if p.get("direction") == "inout"}
    outputs = [p for p in info["outputs"] if "$" not in p["name"]]
    decl = [f"reg [{p['width']-1}:0] {p['name']}{'_x' if p['name'] in inout else ''};" for p in inputs]
    decl += [f"wire [{p['width']-1}:0] {p['name']};" for p in outputs]
    decl += [f"assign {n} = ({case['drive'][n]}) ? {n}_x : 'bz;" for n in sorted(inout)]
    pins = dict.fromkeys([p["name"] for p in inputs + outputs])
    body = []
    for row in rows:
        body.append("".join(f"{p['name']}{'_x' if p['name'] in inout else ''}={row[p['name']]};" for p in inputs)
                    + ' #5 $display("T' + " %b"*len(outputs) + '",' + ",".join(p["name"] for p in outputs) + ");")
    (work/"bench.sv").write_text("module bench;\n" + "\n".join(decl) + f"\n{name} dut({', '.join(f'.{p}({p})' for p in pins)});\n"
                                 + "initial begin\n" + "\n".join(body) + "\nend\nendmodule\n")
    run(["iverilog", "-g2012", "-s", "bench", "-o", work/"sim", work/"bench.sv", ROOT/"differential/hardware"/f"{name}.sv"])
    return outputs, [line.split()[1:] for line in run(["vvp", work/"sim"]).splitlines() if line.startswith("T")]


def evaluate(c, rows, outputs, choices, work):
    """Lean evaluation of the compiled model, for one constant choice value."""
    info = c.info
    pairs = lambda xs: "[" + ", ".join(f"({', '.join(map(str, x))})" for x in xs) + "]"
    initial = pairs((r["width"], r["id"], hex(int(r.get("init", "0").replace("x", "0"), 2))) for r in info["registers"])
    given = [(p["width"], p["id"], None) for p in info["inputs"]]
    (work/"rows.txt").write_text("".join(" ".join(str(r[p["name"]]) for p in info["inputs"]) + "\n" for r in rows))
    fixed = pairs((p["width"], p["id"], hex((1 << p["width"])-1) if choices else 0) for p in info["choices"])
    ticks = [e["id"] for e in info["events"]]
    if ticks or info["clock"]:
        raise RuntimeError("hardware cases must use combinational or clock-level models")
    code = (ROOT/"differential/Evaluate.lean").read_text() + "\n" + c.emit().split("\n", 1)[1] + f"""
namespace Hardware
open Verilog2Lean.Circuit Generated
def run : IO Unit := do
  let p := design.program
  let fill (xs : List (Nat × Nat × Nat)) (t : Cache) : Cache := xs.foldl (fun t (w, i, v) => t.insert (w, i) v) t
  let mut s : Env := overlay zeros (fill {initial} ∅)
  for line in (← IO.FS.readFile {json.dumps(str((work/'rows.txt').resolve()))}).splitOn "\\n" do
    if line == "" then continue
    let row := (line.splitOn " ").map String.toNat!
    let u := overlay zeros (fill ((({pairs(g[:2] for g in given)} : List (Nat × Nat)).zip row).map fun ((w, i), v) => (w, i, v)) (fill {fixed} ∅))
    for _ in List.range {SETTLE} do s := (p.cachedTick s u).1
    let o := (p.cachedTick s u).2
    IO.println ("T" ++ String.join (({pairs((p["width"], p["id"]) for p in outputs)} : List (Nat × Nat)).map fun (w, i) => " " ++ toString (o w i).toNat))
end Hardware
#eval Hardware.run
"""
    (work/"Run.lean").write_text(code)
    env = dict(os.environ, LEAN_PATH=str(ROOT/".lake/build/lib/lean"))
    return [[int(x) for x in line.split()[1:]] for line in run(["lean", work/"Run.lean"], env=env).splitlines() if line.startswith("T")]


def check(name, case):
    source = f"differential/hardware/{name}.sv"
    c, meta = automatic([source], name, {}, [])
    if case["clocks"] and not c.levels:
        module, _ = elaborate([source], name, {}, [], options=Options.load(meta))
        c = Circuit(module, True, features={"levels", *c.features}).build()
    with TemporaryDirectory(dir=ROOT/"build") as directory:
        work = Path(directory)
        rows = stimulus(case, c.info["inputs"])
        outputs, expected = simulate(name, case, c.info, rows, work)
        runs = [evaluate(c, rows, outputs, v, work) for v in ([0, 1] if c.info["choices"] else [0])]
    known = unknown = 0
    for k, want in enumerate(expected):
        for j, p in enumerate(outputs):
            for offset, bit in enumerate(reversed(want[j])):
                got = {(r[k][j] >> offset) & 1 for r in runs}
                if bit in "xz":
                    unknown += 1
                    # A source value of x or z must stay open in the model.
                    if c.info["choices"] and got != {0, 1}:
                        raise RuntimeError(f"{name}: sample {k} {p['name']}[{offset}] is {bit} but the model fixes {got}")
                else:
                    known += 1
                    if got != {int(bit)}:
                        raise RuntimeError(f"{name}: sample {k} {p['name']}[{offset}] is {bit}, model gives {got} for {rows[k]}")
    if known < unknown:
        raise RuntimeError(f"{name}: too few known samples")
    print(f"{name}: {known} known bits agreed, {unknown} open bits stayed open", flush=True)


if __name__ == "__main__":
    os.chdir(ROOT)
    (ROOT/"build").mkdir(exist_ok=True)
    for case_name in sys.argv[1:] or CASES:
        check(case_name, CASES[case_name])

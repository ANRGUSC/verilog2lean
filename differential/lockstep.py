"""Run source RTL and its Lean model on one stimulus and compare every output bit.

The source runs in four-state Icarus, and in Verilator if asked. The model runs in
the Python circuit simulator and in Lean. The model of a design with open values has
many runs, one for each value of its choice inputs and of its registers without an
initial value. It is right if one of its runs shows what the source does. An SMT solver
finds that run, or shows that there is none. Lean then replays exactly this run.

Each row of the stimulus gives three observations: before the active edge of its clocks,
after it, and after the clocks have returned."""
from collections import Counter
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
from random import Random
import subprocess
import time

import z3
import z3.z3util

from verilog2lean.lower import LATCH
from verilog2lean.simulate import HELPERS, Simulator

ROOT = Path(__file__).resolve().parents[1]
SETTLE = 3
PHASES = ("before", "after", "back")


@dataclass
class Case:
    """Names, widths and packing come from the caller and not from the translator."""
    top: str
    inputs: dict
    outputs: dict
    clocks: dict = field(default_factory=dict)      # Name to "posedge" or "negedge".
    rows: list = field(default_factory=list)        # One dict of input values for each row.
    ticks: list | None = None                       # The clocks that tick in each row. All of them by default.

    def __post_init__(self):
        if self.ticks is None:
            self.ticks = [set(self.clocks)]*len(self.rows)


MEMORY = 1 << 30        # A runaway program must not take the machine with it.


def call(command, timeout=240, memory=None, **extra):
    if memory:
        command = ["prlimit", f"--as={memory}", "--", *command]
    p = subprocess.run([str(x) for x in command], capture_output=True, text=True, timeout=timeout, errors="replace", **extra)
    if p.returncode:
        raise RuntimeError(f"{Path(str(command[0])).name} exited {p.returncode}: {(p.stdout + p.stderr)[-3000:]}")
    return p.stdout


# The source.

def testbench(cases, work):
    """One wrapper for each case and a top that holds them all."""
    text = ["`timescale 1ps/1ps"]
    for k, case in enumerate(cases):
        clocks, idle = list(case.clocks), [int(e == "negedge") for e in case.clocks.values()]
        bits = lambda v: f"{len(v)}'b" + "".join(map(str, v))
        width = sum(case.inputs.values()) + len(clocks)
        words = []
        for row, ticks in zip(case.rows, case.ticks):
            word = 0
            for name, w in case.inputs.items():
                word = word << w | row[name] & (1 << w)-1
            for name in clocks:
                word = word << 1 | (name in ticks)
            words.append(f"{word:x}\n")
        (work/f"rows{k}.hex").write_text("".join(words))
        pins = [*case.inputs, *clocks, *case.outputs]
        show = f'$display("#V# {k}{" %b"*len(case.outputs)}", {", ".join(case.outputs)});'
        n = len(case.rows)
        text.append(f"module wrapper{k};\n" + "".join(f"reg [{w-1}:0] {p};\n" for p, w in case.inputs.items())
                    + "".join(f"bit {p} = {v};\n" for p, v in zip(clocks, idle))
                    + "".join(f"wire [{w-1}:0] {p};\n" for p, w in case.outputs.items())
                    + f"{case.top} dut({', '.join(f'.{p}({p})' for p in pins)});\n"
                    + f"reg [{max(width, 1)-1}:0] v2l_rows [0:{n-1}]; reg [{max(width, 1)-1}:0] v2l_row; integer v2l_i;\n"
                    + f'initial begin\n$readmemh("rows{k}.hex", v2l_rows);\nfor (v2l_i = 0; v2l_i < {n}; v2l_i = v2l_i + 1) begin\nv2l_row = v2l_rows[v2l_i];\n'
                    + (f"{{{', '.join(case.inputs)}}} = v2l_row[{width-1}:{len(clocks)}];\n" if case.inputs else "") + f"#5000 {show}\n"
                    + (f"{{{', '.join(clocks)}}} = {bits(idle)} ^ v2l_row[{len(clocks)-1}:0];\n" if clocks else "") + f"#5000 {show}\n"
                    + (f"{{{', '.join(clocks)}}} = {bits(idle)};\n" if clocks else "") + f"#5000 {show}\nend\nend\nendmodule")
    text.append("module v2l_bench;\n" + "\n".join(f"wrapper{k} w{k}();" for k in range(len(cases)))
                + f"\ninitial #{max(len(c.rows) for c in cases)*15000 + 1000} $finish;\nendmodule\n")
    path = work/"bench.sv"
    path.write_text("\n".join(text))
    return path


def traces(log, cases):
    out = [[] for _ in cases]
    for line in log.splitlines():
        if line.startswith("#V# "):
            k, *words = line.split()[1:]
            out[int(k)].append(words)
    for case, rows in zip(cases, out):
        if len(rows) != 3*len(case.rows) or any(len(x) != w for row in rows for x, w in zip(row, case.outputs.values(), strict=True)):
            raise RuntimeError(f"incomplete trace of {case.top}")
    return out


def icarus(files, cases, work, defines=()):
    bench = testbench(cases, work)
    call(["iverilog", "-g2012", *(f"-D{d}" for d in defines), "-s", "v2l_bench", "-o", work/"icarus", bench, *files])
    return traces(call(["vvp", "-n", "icarus"], 15, MEMORY, cwd=work), cases)


def verilator(files, cases, work, defines=()):
    bench = testbench(cases, work)
    call(["verilator", "--binary", "--timing", "-j", "1", "-Wno-fatal", "-Wno-lint", "-Wno-style", "--x-assign", "0", "--x-initial", "0",
          *(f"-D{d}" for d in defines), "--top-module", "v2l_bench", "--prefix", "Vm", "-Mdir", work/"obj", "-CFLAGS", "-O0", "-MAKEFLAGS",
          "OPT_FAST=-O0 OPT_SLOW=-O0 OPT_GLOBAL=-O0 OBJCACHE=ccache", "-o", "sim", bench, *files], timeout=900)
    return traces(call([work/"obj"/"sim"], 60, MEMORY, cwd=work), cases)


# The model.

def check_ports(c, case):
    """The translator must keep the names and widths that the case declares."""
    known = {p["name"]: p["width"] for p in c.info["inputs"]}
    outputs = {p["name"]: p["width"] for p in c.info["outputs"] if ":" not in p["name"] and not p["name"].endswith("$oe")}
    if known != {**case.inputs, **dict.fromkeys(case.clocks, 1)} or outputs != case.outputs:
        raise RuntimeError(f"ports of {case.top} changed to {known} and {outputs}")


def schedule(c, case):
    """Steps of the model as (advance, input values by number, observation or None)."""
    info = c.info
    ids = {p["name"]: p["id"] for p in info["inputs"]}
    chain = sum(r["kind"] == "$previous" for r in info["registers"])
    settle = SETTLE + chain if c.levels else 2 if c.events or any(r["kind"] in LATCH for r in info["registers"]) else 0
    edge_of = lambda name, back: "falling" if (case.clocks[name] == "negedge") != back else "rising"
    steps, looks = [], 0
    for row, ticks in zip(case.rows, case.ticks):
        for phase, name in enumerate(PHASES):
            values = {ids[n]: v for n, v in row.items()}
            for n, e in case.clocks.items():
                values[ids[n]] = int(e == "negedge") ^ int(phase == 1 and n in ticks)
            if phase and ticks:
                now = {(n, edge_of(n, phase == 2)) for n in ticks}
                if c.events:
                    fired = {e["id"]: 1 for e in info["events"] if (e["clock"]["name"], e["clock"]["edge"]) in now}
                    if fired:
                        steps.append((True, {**values, **fired}, None))
                elif info["clock"] and (info["clock"]["name"], info["clock"]["edge"]) in now:
                    steps.append((True, values, None))
            steps += [(True, values, None)]*settle
            steps.append((False, values, looks))
            looks += 1
    return steps


class Symbolic:
    """The circuit over numbers and solver terms. A number stays a number."""
    def __init__(self, c):
        self.c = c
        lines = []
        for bank in ("gates", "outputs"):
            lines += [f" w{i} = {self.code(e.tree)}" for i, e in c.bindings[bank]]
        nxt = "".join(self.code(e.tree) + ", " for _, e in c.bindings["next"])
        self.registers = [(i, e.w) for i, e in c.bindings["next"]]
        self.inputs = [(r["id"], r["width"]) for k in ("inputs", "choices", "events") for r in c.info[k]]
        outputs = "".join(f"w{i}, " for i, _ in c.bindings["outputs"])
        head = ["def cycle(s, u):"]
        for rows, name in ((self.registers, "s"), (self.inputs, "u")):
            if rows:
                head.append(" (" + "".join(f"w{i}, " for i, _ in rows) + f") = {name}")
        space = dict(OPS)
        exec(compile("\n".join([*head, *lines, f" return ({outputs}), ({nxt})"]), "<circuit>", "exec"), space)
        self.cycle = space["cycle"]

    def code(self, t):
        tag, w = t[0], t[1]
        if tag == "input":
            return f"w{t[2]}"
        if tag == "lit":
            return hex(t[2])
        if tag == "slice":
            return f"_slice({self.code(t[3])}, {t[2]}, {w}, {t[3][1]})"
        if tag == "inv":
            return f"_inv({self.code(t[2])}, {w})"
        if tag in ("zext", "sext"):
            return f"_{tag}({self.code(t[2])}, {w}, {t[2][1]})"
        if tag == "mux":
            # Both sides are cheap, and a lazy choice needs a number.
            return f"_mux({self.code(t[2])}, {self.code(t[3])}, {self.code(t[4])}, {w})"
        if tag == "cat":
            return f"_cat({self.code(t[2])}, {self.code(t[3])}, {t[2][1]}, {t[3][1]})"
        a, b = self.code(t[3]), self.code(t[4])
        return f"_cmp('{t[2]}', {a}, {b}, {t[3][1]})" if tag == "cmp" else f"_bin('{t[2]}', {a}, {b}, {w})"


def _term(v, w):
    return z3.BitVecVal(v, w) if type(v) is int else v


def _back(t):
    t = z3.simplify(t)
    return t.as_long() if z3.is_bv_value(t) else t


def _slice(a, lo, w, total):
    return a >> lo & (1 << w)-1 if type(a) is int else _back(z3.Extract(lo+w-1, lo, a))


def _inv(a, w):
    return a ^ (1 << w)-1 if type(a) is int else _back(~a)


def _zext(a, w, old):
    return a if type(a) is int else _back(z3.ZeroExt(w-old, a))


def _sext(a, w, old):
    if type(a) is int:
        return (a | (1 << w)-(1 << old)) if a >> old-1 else a
    return _back(z3.SignExt(w-old, a))


def _mux(s, a, b, w):
    if type(s) is int:
        return a if s else b
    if type(a) is int and type(b) is int and a == b:
        return a
    return _back(z3.If(s == 1, _term(a, w), _term(b, w)))


def _cat(a, b, wa, wb):
    return a << wb | b if type(a) is int and type(b) is int else _back(z3.Concat(_term(a, wa), _term(b, wb)))


def _cmp(op, a, b, w):
    if type(a) is int and type(b) is int:
        if op[0] == "s":
            a, b = a ^ 1 << w-1, b ^ 1 << w-1
        return int(a == b if op == "eq" else a < b if op[1:] == "lt" else a <= b)
    a, b = _term(a, w), _term(b, w)
    t = {"eq": lambda: a == b, "ult": lambda: z3.ULT(a, b), "ule": lambda: z3.ULE(a, b), "slt": lambda: a < b, "sle": lambda: a <= b}[op]()
    return _back(z3.If(t, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)))


def _bin(op, a, b, w):
    if type(a) is int and type(b) is int:
        mask = (1 << w)-1
        if op in PLAIN:
            return PLAIN[op](a, b) & mask
        return HELPERS["_"+op](a, b, w)
    # The library fixes division by zero. Lowering replaces that value by a choice.
    a, b = _term(a, w), _term(b, w)
    t = {"and": lambda: a & b, "or": lambda: a | b, "xor": lambda: a ^ b, "add": lambda: a+b, "sub": lambda: a-b, "mul": lambda: a*b,
         "shl": lambda: a << b, "lshr": lambda: z3.LShR(a, b), "ashr": lambda: a >> b,
         "udiv": lambda: z3.If(b == 0, z3.BitVecVal(0, w), z3.UDiv(a, b)), "urem": lambda: z3.URem(a, b),
         "sdiv": lambda: z3.If(b == 0, z3.BitVecVal(0, w), a / b), "srem": lambda: z3.SRem(a, b)}[op]()
    return _back(t)


PLAIN = {"and": int.__and__, "or": int.__or__, "xor": int.__xor__, "add": int.__add__, "sub": int.__sub__, "mul": int.__mul__}
OPS = {f.__name__: f for f in (_slice, _inv, _zext, _sext, _mux, _cat, _cmp, _bin)}


@dataclass
class Verdict:
    """What the comparison of one design found."""
    status: str
    known: int = 0          # Source bits with a value.
    unknown: int = 0        # Source bits that are x or z.
    looser: int = 0         # Known bits that the model leaves open.
    fixed: list = field(default_factory=list)       # Source bits x or z that the model fixes: (observation, output, bit).
    denied: list = field(default_factory=list)      # Known bits that no run of the model has.
    clash: list = field(default_factory=list)       # Known bits to drop so that one run has all others.
    run: tuple | None = None                        # Initial state and all input values of the run that agrees.


def judge(c, case, trace, seconds=20):
    """Find a run of the model that shows the trace of the source."""
    steps = schedule(c, case)
    sym = Symbolic(c)
    places = {p["name"]: k for k, p in enumerate(c.info["outputs"])}
    start = []
    initial = {r["id"]: r.get("init", "x"*r["width"]) for r in c.info["registers"]}
    for i, w in sym.registers:
        bits = initial[i].rjust(w, "x")
        if "x" not in bits:
            start.append(int(bits, 2))
            continue
        v = z3.BitVec(f"s{i}", w)
        mask = int("".join("1" if b in "01" else "0" for b in bits), 2)
        start.append(_back(v & ~z3.BitVecVal(mask, w) | z3.BitVecVal(int(bits.replace("x", "0"), 2), w)) if mask else v)
    choices = {p["id"] for p in c.info["choices"]}
    state, looks, words = tuple(start), [], []
    for n, (advance, values, look) in enumerate(steps):
        u = tuple(z3.BitVec(f"c{n}_{i}", w) if i in choices else values.get(i, 0) for i, w in sym.inputs)
        words.append(u)
        outputs, after = sym.cycle(state, u)
        if look is not None:
            looks.append([outputs[places[name]] for name in case.outputs])
        if advance:
            state = after
    out = Verdict("agree")
    rules, open_bits = [], []
    for t, (want, got) in enumerate(zip(trace, looks, strict=True)):
        for name, w, bits, value in zip(case.outputs, case.outputs.values(), want, got, strict=True):
            known = int("".join("1" if b in "01" else "0" for b in bits), 2)
            expect = int("".join(b if b in "01" else "0" for b in bits), 2)
            out.known += known.bit_count()
            out.unknown += w - known.bit_count()
            if type(value) is int:
                wrong = (value ^ expect) & known
                out.denied += [(t, name, b) for b in range(w) if wrong >> b & 1]
                out.fixed += [(t, name, b) for b in range(w) if not known >> b & 1]
                continue
            for b in range(w):
                bit = _slice(value, b, 1, w)
                if known >> b & 1:
                    if type(bit) is int:
                        if bit != expect >> b & 1:
                            out.denied.append((t, name, b))
                    else:
                        out.looser += 1
                        rules.append(((t, name, b), bit == (expect >> b & 1)))
                elif type(bit) is int:
                    out.fixed.append((t, name, b))
                else:
                    open_bits.append(((t, name, b), bit))
    if out.denied:
        out.status = "denied"
        return out
    solver = z3.Solver()
    solver.set("timeout", 2000)
    # Random runs show most of the open bits. The solver looks at the rest.
    seen = sample(sym, steps, start, words, [place for place, _ in open_bits], case) if open_bits else []
    fixed = set()
    for k, (_, bit) in enumerate(open_bits):
        if any(solver.check(bit == v) == z3.unsat for v in {0, 1} - seen[k]):
            fixed.add(k)
    out.fixed += [open_bits[k][0] for k in sorted(fixed)]
    solver.set("timeout", int(1000*seconds))
    solver.add([r for _, r in rules])
    answer = solver.check()
    if answer == z3.unknown:
        out.status = "undecided"
        return out
    if answer == z3.unsat:
        # Is a single bit impossible, or only the whole run? A simulator treats x as
        # false in one place and as true in another, which no run does.
        end = time.monotonic() + seconds
        for place, rule in rules:
            if time.monotonic() > end:
                break
            alone = z3.Solver()
            alone.set("timeout", 2000)
            if alone.check(rule) == z3.unsat:
                out.denied.append(place)
        out.status = "denied" if out.denied else "denied as a whole"
        some = z3.Solver()
        some.set("timeout", 2000)
        for place, rule in rules if not out.denied else ():
            if time.monotonic() > end or some.check(rule) != z3.sat:
                out.clash.append(place)
            else:
                some.add(rule)
        return out
    model = solver.model()
    number = lambda v: v if type(v) is int else model.eval(v, model_completion=True).as_long()
    out.run = tuple(map(number, start)), [tuple(map(number, u)) for u in words]
    if out.fixed:
        out.status = "unknown in the source, fixed in the model"
    return out


def sample(sym, steps, start, words, places, case, runs=10):
    """Values that each listed output bit takes in a few concrete runs."""
    rng, at = Random(5), {p["name"]: k for k, p in enumerate(sym.c.info["outputs"])}
    found = [set() for _ in places]
    wanted = {}
    for k, (t, name, b) in enumerate(places):
        wanted.setdefault(t, []).append((k, at[name], b))
    for n in range(runs):
        def number(v, w):
            return (0, (1 << w)-1)[n] if n < 2 else rng.getrandbits(w)
        def concrete(v, w):
            if type(v) is int:
                return v
            free = z3.z3util.get_vars(v)
            return z3.simplify(z3.substitute(v, *[(x, z3.BitVecVal(number(x, x.size()), x.size())) for x in free])).as_long()
        state = tuple(concrete(v, w) for v, (_, w) in zip(start, sym.registers))
        for (advance, _, look), u in zip(steps, words):
            outputs, after = sym.cycle(state, tuple(concrete(v, w) for v, (_, w) in zip(u, sym.inputs)))
            for k, j, b in wanted.get(look, ()):
                found[k].add(outputs[j] >> b & 1)
            if advance:
                state = after
    return found


def python_run(c, case, run):
    """The outputs of one run in the Python circuit simulator."""
    sim = Simulator(c)
    ids = {p["name"]: sim.place[p["id"]] for p in c.info["outputs"]}
    state, out = run[0], []
    for (advance, _, look), u in zip(schedule(c, case), run[1], strict=True):
        view, after = sim.cycle(state, u)
        if look is not None:
            out.append([view[ids[name]] for name in case.outputs])
        if advance:
            state = after
    return out


LEAN = """
namespace Lockstep
open Verilog2Lean.Circuit
def pick (table : List (Nat × Nat × Nat)) : Env :=
  overlay zeros (table.foldl (fun t (w, i, v) => t.insert (w, i) v) (∅ : Cache))
def run (tag : String) (n : Netlist) (registers inputs outputs : List (Nat × Nat)) (path : String) : IO Unit := do
  let p := n.program
  let source := n.source
  let given (ports : List (Nat × Nat)) (row : List Nat) := pick ((ports.zip row).map fun ((w, i), v) => (w, i, v))
  let mut s : Env := zeros
  let mut first := true
  for line in (← IO.FS.readFile path).splitOn "\\n" do
    if line == "" then continue
    let row := (line.splitOn " ").map String.toNat!
    if first then
      s := given registers row.tail
      first := false
      continue
    let u := given inputs row.tail
    let (after, seen) := p.cachedTick s u
    if row.head! == 1 then
      s := after
    else
      let direct := (source.cachedTick s u).2
      for (w, i) in outputs do
        unless seen w i == direct w i do throw (IO.userError (tag ++ ": compiled output differs"))
      IO.println ("T " ++ tag ++ String.join (outputs.map fun (w, i) => " " ++ toString (seen w i).toNat))
end Lockstep
"""


def lean_runs(jobs, work, timeout=900):
    """Lean evaluation of many (circuit, case, run) in one process."""
    pairs = lambda rows: "[" + ", ".join(f"({w}, {i})" for i, w in rows) + "]"
    text = [(ROOT/"differential/Evaluate.lean").read_text(), LEAN]
    calls = []
    for k, (c, case, run) in enumerate(jobs):
        registers = [(i, e.w) for i, e in c.bindings["next"]]
        inputs = [(r["id"], r["width"]) for bank in ("inputs", "choices", "events") for r in c.info[bank]]
        ids = {p["name"]: (p["id"], p["width"]) for p in c.info["outputs"]}
        rows = [" ".join(map(str, (0, *run[0])))]
        rows += [" ".join(map(str, (int(advance), *u))) for (advance, _, _), u in zip(schedule(c, case), run[1], strict=True)]
        path = work/f"run{k}.txt"
        path.write_text("\n".join(rows) + "\n")
        model = c.emit().split("\n", 1)[1].replace("#print axioms compiled_trace\n", "")
        text.append(f"namespace Case{k}\n{model}\nend Case{k}")
        calls.append(f'  Lockstep.run "{k}" Case{k}.Generated.design {pairs(registers)} {pairs(inputs)} '
                     f"{pairs(ids[n] for n in case.outputs)} {json.dumps(str(path.resolve()))}")
    text.append("#eval show IO Unit from do\n" + "\n".join(calls))
    check = work/"Lockstep.lean"
    check.write_text("\n".join(text))
    env = dict(os.environ, LEAN_PATH=str(ROOT/".lake/build/lib/lean"), LEAN_NUM_THREADS="1")
    log = call(["lean", "-s", "64000", check.resolve()], timeout, env=env)
    out = [[] for _ in jobs]
    for line in log.splitlines():
        if line.startswith("T "):
            k, *words = line.split()[1:]
            out[int(k)].append([int(x) for x in words])
    return out


def differs(trace, run):
    """The first known source bit that a run does not have, or None."""
    if len(trace) != len(run):
        return "length"
    for t, (want, got) in enumerate(zip(trace, run)):
        for j, (bits, value) in enumerate(zip(want, got, strict=True)):
            for b, bit in enumerate(reversed(bits)):
                if bit in "01" and value >> b & 1 != int(bit):
                    return t, j, b
    return None


def summary(verdicts):
    return dict(Counter(v.status for v in verdicts))

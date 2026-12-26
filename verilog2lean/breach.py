"""Look for a run of a block that breaks its contract, and check it with Lean.

Random senders that hold their offers, and a random receiver, drive the translated circuit.
The run ends when the output shows a word that does not follow from the inputs, or when
an offer on the output changes before it is taken. Lean then proves about the model that this
run exists, so that the block meets no contract of any capacity with this function
(Verilog2Lean/Breach.lean). At last the run is replayed on the source in Icarus Verilog."""
from dataclasses import dataclass
import random
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time

from .contract import HEAD, block_text, compile_lean, namespaced, proof_text, widths
from .expr import Unsupported
from .induct import certify, listed, term
from .mine import const, eq, wire
from .refute import Limit
from .simulate import Coder, HELPERS


@dataclass
class Run:
    state: tuple        # Registers in the first sample.
    inputs: list        # Inputs of each sample.
    pins: list          # Values at the pins in each sample.
    logs: list          # Words that entered, for each input stream, and words that left.
    kind: str           # "order" or "offer".

    def said(self, face):
        t = len(self.inputs) - 1
        if self.kind == "offer":
            return f"the word on offer at {face.output.name} in sample {t-1} is gone or changed in sample {t}, although nobody took it"
        into = " and ".join(f"{s.name} took {', '.join(map(hex, xs)) or 'nothing'}" for s, xs in zip(face.inputs, self.logs))
        return f"up to sample {t} {into}, but {face.output.name} gave {', '.join(map(hex, self.logs[-1]))}"


def function(term_):
    """The function of a word in Python."""
    coder = Coder()
    result, space = coder.code(term_), dict(HELPERS)
    exec("\n".join(["def f(w0):", *(" "+x for x in coder.lines), f" return {result}"]), space)
    return space["f"]


def mingles(xs, out):
    """Whether the words that left are beginnings of those that entered, mixed in any way."""
    places = {tuple(0 for _ in xs)}
    for z in out:
        places = {p[:k] + (p[k]+1,) + p[k+1:] for p in places for k in range(len(xs)) if p[k] < len(xs[k]) and xs[k][p[k]] == z}
    return bool(places)


def attempt(search, rng, length):
    """One random run, up to the first breach."""
    face, sim = search.face, search.prover.sim
    fns = [function(f) for f in search.fns]
    state = first = tuple(rng.getrandbits(w) for _, w in sim.registers)
    offers, logs, out, before = [None]*len(face.inputs), [[] for _ in face.inputs], [], None
    active = int(face.high)
    eager, taking = rng.choice((.3, .6, .9, 1)), rng.choice((.1, .3, .6, .9))
    run = Run(first, [], [], [*logs, out], "")
    entered = [[] for _ in face.inputs]
    for t in range(length):
        if rng.random() < .1:
            taking = rng.choice((0, .1, .5, 1))
        u = {i: 0 for i, _ in sim.inputs}
        u[face.reset] = active if t == 0 else 1-active
        for k, s in enumerate(face.inputs):
            if offers[k] is None and rng.random() < eager:
                offers[k] = rng.getrandbits(s.width)
            u[s.valid], u[s.data] = int(offers[k] is not None), offers[k] if offers[k] is not None else rng.getrandbits(s.width)
        u[face.output.ready] = int(rng.random() < taking)
        now = tuple(u[i] for i, _ in sim.inputs)
        view, state = sim.cycle(state, now)
        at = lambda i: view[sim.place[i]]
        y = face.output
        run.inputs.append(now)
        run.pins.append({i: at(i) for i in [face.reset] + [j for s in (*face.inputs, y) for j in (s.valid, s.data, s.ready)]})
        if t == 0:
            continue
        for k, s in enumerate(face.inputs):
            if at(s.valid) and at(s.ready):
                logs[k].append(at(s.data))
                entered[k].append(fns[k](at(s.data)))
                offers[k] = None
        if before is not None and not (at(y.valid) and at(y.data) == before):
            run.kind = "offer"
            return run
        before = at(y.data) if at(y.valid) and not at(y.ready) else None
        if at(y.valid) and at(y.ready):
            out.append(at(y.data))
            if not mingles(entered, out):
                run.kind = "order"
                return run
    return None


def find(search, seconds=10, seed=1):
    """The shortest breach among many random runs."""
    rng, stop, best = random.Random(seed), time.monotonic() + seconds, None
    while time.monotonic() < stop:
        run = attempt(search, rng, len(best.inputs)-1 if best else 60)
        if run:
            best = run
        elif best and len(best.inputs) < 5:
            break
    return best


def rows(values, widths_):
    return "[" + ", ".join(f"⟨{widths_[i]}, {i}, {v}⟩" for i, v in values) + "]"


def document(search, run, name, seconds=60):
    """Lean text that proves that the run is one of the model and breaks the contract."""
    face, sim, p = search.face, search.prover.sim, search.prover
    y, lo = face.output, min([*p.gates, *p.outputs])
    size = {**dict(sim.registers), **dict(sim.inputs), **dict(sim.outputs)}
    last = len(run.inputs)
    given = [("at", 0, eq(wire(w, i), const(w, v))) for (i, w), v in zip(sim.registers, run.state)]
    given += [("at", t, eq(wire(w, i), const(w, v))) for t, u in enumerate(run.inputs) for (i, w), v in zip(sim.inputs, u)]
    goals = [("at", t, eq(wire(size[i], i), const(size[i], v))) for t, pins in enumerate(run.pins) for i, v in pins.items()]
    proof = certify(p, last, given, goals, seconds)
    names = ["x", "y", "z"][:len(face.inputs)+1]
    one = len(face.inputs) == 1
    marks = [""] if one else ["₁", "₂"]
    fs = " ".join("f"+m for m in marks)
    pins = f"({'stage' if one else 'join'}Pins {widths(face)} {face.reset} {' '.join(names)})"
    if run.kind == "order":
        bad = f"(.inl (by decide +kernel : {'Disorder' if one else 'Jumbled'} seen {widths(face)} {face.reset} {str(face.high).lower()} {fs} {' '.join(names)}))"
    else:
        into = ", ".join(f"({n}, {s.width})" for n, s in zip(names, face.inputs))
        bad = f"(.inr (by decide +kernel : Dropped seen {face.reset} {str(face.high).lower()} [{into}] {names[-1]} {y.width}))"
    out = [namespaced(search.c, name).replace("import Verilog2Lean.Attach\n", "import Verilog2Lean.Breach\n"), "section", *HEAD, "open Verilog2Lean.Witness", *block_text(face)]
    for m, fn, s in zip(marks, search.fns, face.inputs):
        out += [f"def f{m} : BitVec {s.width} → BitVec {y.width} := ({term(fn)} : Expr {y.width}).fn {s.width}"]
    caps, vars_ = ("cap", "(cap : Nat)") if one else ("c d", "(c d : Nat)")
    kind = "stage" if one else "join"
    out += [f"/-- {run.said(face)} -/", "def run : Run where", f"  state := {rows([(i, v) for (i, _), v in zip(sim.registers, run.state)], size)}",
            f"  inputs := {listed(rows([(i, v) for (i, _), v in zip(sim.inputs, u)], size) for u in run.inputs)}",
            "/-- The pins in each sample. -/",
            f"def seen : List (List Row) := {listed(rows(p.items(), size) for p in run.pins)}",
            f"def run_proof : Proof := {proof_text(proof)}",
            f"theorem shape : shaped design {lo} {min(p.outputs)} = true := by decide +kernel",
            f"theorem proper : block.proper {lo} = true := by decide +kernel",
            f"theorem run_ok : run.proper design {lo} = true := by decide +kernel",
            "theorem run_given : check design run_proof run.facts (sights seen) = true := by decide +kernel",
            f"theorem agrees : ∀ t, t < seen.length → Agree {pins} (trace design run.s run.u t) (shownAt seen t) :=",
            "  run_agrees shape run_ok run_given (by decide +kernel)",
            "/-- The block meets no such contract, whatever the capacity. -/",
            f"theorem refuted {vars_} : ¬ block.comp.Meets ({kind} {caps} {fs}) := fun h =>",
            f"  no_{kind} agrees {bad} {caps} ((Block.meets_iff shape proper).mp h run.s run.u)",
            "end", f"end {name}", f"#print axioms {name}.refuted"]
    return "\n".join(out) + "\n"


def replay(search, meta, run, bench, timeout=60):
    """Drive the source with the inputs of the run and compare the pins of all samples after the reset."""
    tool, play = shutil.which("iverilog"), shutil.which("vvp")
    if not tool or not play:
        return "no simulator"
    info, face = search.c.info, search.face
    number, clock = {r["id"]: r for bank in ("inputs", "outputs") for r in info[bank]}, (info["clock"] or dict(name=None, edge="rising"))
    names = [r["name"] for r in number.values()]
    if not all(re.fullmatch(r"[A-Za-z_]\w*", n) for n in names):
        return "not replayed: a port name that needs an escape"
    lines = [f"// {run.said(face)}", "module verilog2lean_replay;"]
    lines += [f"  {'reg' if r in info['inputs'] else 'wire'} [{r['width']-1}:0] {r['name']};" for r in number.values()]
    params = ", ".join(f".{k}({v})" for k, v in meta["parameters"].items())
    lines += [f"  {meta['top']} {f'#({params}) ' if params else ''}replayed ({', '.join(f'.{n}({n})' for n in names)});", "  initial begin"]
    rest = 0 if clock["edge"] == "rising" else 1
    if clock["name"]:
        lines.append(f"    {clock['name']} = {rest};")
    order = [i for i, _ in search.prover.sim.inputs]
    outputs = [s.ready for s in face.inputs] + [face.output.valid, face.output.data]
    for t, u in enumerate(run.inputs):
        lines += [f"    {number[i]['name']} = {number[i]['width']}'d{v};" for i, v in zip(order, u) if number[i]["name"] != clock["name"]]
        lines += ["    #5;", f"    $display(\"SAMPLE {t} {' '.join(['%b']*len(outputs))}\", {', '.join(number[i]['name'] for i in outputs)});"]
        lines += [f"    {clock['name']} = {1-rest}; #5; {clock['name']} = {rest};" if clock["name"] else "    #5;"]
    lines += ["    $finish;", "  end", "endmodule", ""]
    bench.write_text("\n".join(lines))
    with TemporaryDirectory() as tmp:
        p = subprocess.run([tool, "-g2012", "-s", "verilog2lean_replay", "-o", f"{tmp}/run", str(bench), *(s["path"] for s in meta["sources"])],
                           capture_output=True, text=True, timeout=timeout)
        if p.returncode:
            return "the simulator rejects the source: " + p.stderr[:300]
        log = subprocess.run([play, "-n", f"{tmp}/run"], capture_output=True, text=True, timeout=timeout).stdout
    shown = {int(t): bits.split() for t, bits in re.findall(r"^SAMPLE (\d+) (.*)$", log, re.M)}
    for t, pins in enumerate(run.pins):
        for i, bits in zip(outputs, shown.get(t, ())):
            # Without an offer the data pins mean nothing.
            if t and not (i == face.output.data and not pins[face.output.valid]) and bits != format(pins[i], f"0{number[i]['width']}b"):
                return f"sample {t} differs at {number[i]['name']}: {bits}"
    return "confirmed" if len(shown) == len(run.pins) else "the simulation did not end"


def table(face, run):
    """The run for a reader."""
    head = ["sample", *(f"{s.name}_{k}" for s in (*face.inputs, face.output) for k in ("valid", "ready", "data"))]
    lines = ["  " + " ".join(head)]
    for t, pins in enumerate(run.pins):
        cells = [str(t)] + [format(pins[i], "x") if k != 1 or pins[s.valid] else "-" for s in (*face.inputs, face.output) for k, i in ((0, s.valid), (0, s.ready), (1, s.data))]
        lines.append("  " + " ".join(c.rjust(len(h)) for c, h in zip(cells, head)))
    return "\n".join(lines)


def report(search, meta, out):
    """What to tell when a block has no proved contract. Writes the checked run beside `out`."""
    top = meta["top"]
    run = find(search)
    if run is None:
        return (f"{search.face.said}\n{top}: no contract proved, and no run found that breaks one. If the words inside are not a plain buffer, "
                f"describe them in a module {top}_view (docs/composition.md)")
    name = out.stem + "Breach"
    path, bench = out.with_name(name+".lean"), out.with_name(name+".sv")
    out.parent.mkdir(parents=True, exist_ok=True)
    try:
        path.write_text(document(search, run, name))
        compile_lean(path, [f"{name}.refuted"])
        checked = f"Lean checked the run ({name}.refuted)"
    except (Unsupported, Limit) as e:
        checked = f"Lean did not check the run: {e}"
    return f"{search.face.said}\n{top}: NO CONTRACT, {run.said(search.face)}\n{table(search.face, run)}\n{checked}. Icarus Verilog on the source: {replay(search, meta, run, bench)}."

"""Prove that a block with valid and ready wires passes every word on, in order.

  python3 -m verilog2lean.contract blocks.sv --top fifo --out build/Fifo.lean

A block has one or two input streams and one output stream, each with the ports
<name>_valid, <name>_ready and <name>_data. The contract (Verilog2Lean/Contract.lean) says
for every infinite run: the words that leave are the words that entered, in their order,
with none lost or repeated; at most so many are inside; an offer is held until it is taken;
and if the receiver does not refuse forever, every word enters and leaves.

To prove it, one has to know which words are inside the block. The tool finds that for
common buffers. For others, a module <top>_view in the sources computes it from the
registers of the block. A module <top>_function gives the function that the block applies to
each word. A solver proves a few rules about each cycle, Lean's kernel replays the proof, and
Elastic.lean derives the contract. If the rules fail, the tool looks for a run that breaks the contract."""
import argparse
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import random
import re
import subprocess
import time

from .expr import Unsupported
from .frontend import Options, elaborate
from .library import environment
from .induct import (GROUP, WORK, Prover, Result, attempt, certify, discover, finish_invariant, lean, listed, term, uses, weight)
from .blast import emit
from .lower import Circuit
from .mine import const, eq, shifted, wire
from .queues import laws
from .refute import Limit, solve
from .simulate import leaves

PORT = re.compile(r"(?:[io]_)?(?:(.*?)_)?t?(valid|ready|data)(?:_[io])?")


@dataclass
class Stream:
    """Numbers of the ports of a stream, and the width of its words."""
    name: str
    valid: int
    ready: int
    data: int
    width: int

    def lean(self):
        return f"{{ valid := {self.valid}, data := {self.data}, ready := {self.ready} }}"


@dataclass
class Interface:
    reset: int
    high: bool
    inputs: list
    output: Stream
    said: str = ""          # How the reset was read.


def interface(info, reset=None, level=None):
    """The streams of a block, by the names of its ports. The level of the reset is "high", "low" or None to judge by its name."""
    sides, found = [(r, side) for side in ("inputs", "outputs") for r in info[side]], {}
    for r, side in sides:
        m = PORT.fullmatch(r["name"])
        if m and (r["width"] == 1 or m[2] == "data"):
            # Valid and data of a sender are inputs of the block, and its ready is an output.
            into = (side == "inputs") != (m[2] == "ready")
            found.setdefault((not into, m[1] or ""), {})[m[2]] = r
    streams = {}
    for (out, name), ports in found.items():
        if len(ports) == 3:
            streams.setdefault(out, []).append(Stream(name or ("out" if out else "in"), *(ports[k]["id"] for k in ("valid", "ready", "data")), ports["data"]["width"]))
    into, out = streams.get(False, []), streams.get(True, [])
    if len(out) != 1 or len(into) not in (1, 2):
        raise Unsupported(f"a block needs one or two input streams and one output stream, found {len(into)} and {len(out)}")
    used = {i for s in into+out for i in (s.valid, s.ready, s.data)}
    clock = (info["clock"] or {}).get("name")
    rest = [r for r, side in sides if r["id"] not in used and r["name"] != clock]
    resets = [r for r in rest if r in info["inputs"] and r["width"] == 1 and (r["name"] == reset if reset else re.search(r"rst|reset", r["name"], re.I))]
    if len(resets) != 1:
        raise Unsupported("name the reset with --reset" if not reset else f"no input {reset}")
    # The contract says nothing about further outputs. A further input could change everything.
    others = [r["name"] for r in rest if r in info["inputs"] and r is not resets[0] and not re.fullmatch(r"(?:i_)?a?cl(?:k|ock)(?:_i)?", r["name"])]
    if others:
        raise Unsupported(f"inputs outside the streams: {', '.join(others)}")
    name = resets[0]["name"]
    high = level == "high" if level else not re.search(r"n(?:_?i)?$", name, re.I)
    said = f"Reset: {name}, active {'high' if high else 'low'}{'' if level else ' by its name. The option --reset-level sets it'}"
    return Interface(resets[0]["id"], high, into, out[0], said)


# Rules, exactly as Verilog2Lean/Elastic.lean writes them

implies = lambda a, b: ("bin", 1, "or", ("inv", 1, a), b)
both = lambda a, b: ("bin", 1, "and", a, b)
less = lambda a, b: ("cmp", 1, "ult", a, b)
now = lambda t: shifted(t, 2, 0)
then = lambda t: shifted(t, 2, 1)
bit = lambda i: wire(1, i)
waits = lambda s: both(bit(s.valid), ("inv", 1, bit(s.ready)))
fires = lambda s: both(bit(s.valid), bit(s.ready))


def holds(s):
    d = wire(s.width, s.data)
    return implies(now(waits(s)), both(then(bit(s.valid)), eq(then(d), now(d))))


def patience(rank, x, y):
    return implies(now(waits(x)), both(("cmp", 1, "ule", then(rank), now(rank)),
                                       implies(now(implies(bit(y.valid), bit(y.ready))), less(then(rank), now(rank)))))


def onto(fn, i):
    """The function of a word applied to a wire."""
    if fn[0] == "input":
        return ("input", fn[1], i)
    return tuple(onto(x, i) if type(x) is tuple else x for x in fn)


@dataclass
class View:
    """How to read the words inside from the state."""
    count: tuple
    cells: list
    ring: bool = False
    front: tuple = ("lit", 1, 0)
    wait: tuple = ("lit", 1, 0)
    ranks: list = field(default_factory=list)       # One for each input stream, or None to search.
    said: str = ""


def held_rules(face, ranks):
    """The parts of the rules that need no reading of the words: offers and patience."""
    calm = ("inv", 1, bit(face.reset)) if face.high else bit(face.reset)
    def when(goal):
        for s in reversed(face.inputs):
            goal = implies(holds(s), goal)
        return ("over", implies(both(now(calm), then(calm)), goal))
    return when(holds(face.output)), [r and when(patience(r, s, face.output)) for r, s in zip(ranks, face.inputs)]


def word_rules(face, view, fns):
    calm = ("inv", 1, bit(face.reset)) if face.high else bit(face.reset)
    y = face.output
    out = [("over", implies(now(calm), implies(("inv", 1, eq(now(view.count), const(view.count[1], 0))),
                                              implies(("inv", 1, now(bit(y.valid))), less(then(view.wait), now(view.wait))))))]
    if len(face.inputs) == 2:
        a, b = map(fires, face.inputs)
        out.append(("at", 0, implies(calm, ("inv", 1, both(a, b)))))
        put, data = ("bin", 1, "or", a, b), ("mux", y.width, b, onto(fns[1], face.inputs[1].data), onto(fns[0], face.inputs[0].data))
    else:
        put, data = fires(face.inputs[0]), onto(fns[0], face.inputs[0].data)
    q = dict(live=calm, count=view.count, cells=view.cells, ring=view.ring, front=view.front, put=put, take=fires(y),
             data=data, out=wire(y.width, y.data), delay=0, name="count", position="front")
    return out + [("over", f.term) if f.step else ("at", 0, f.term) for f in laws(q)]


def rules(face, view, fns):
    offer, patient = held_rules(face, view.ranks)
    return [offer, *patient, *word_rules(face, view, fns)]


# Modules that describe a block

def survey(files):
    """All modules in the sources, with their parameters and the text of the defaults."""
    found = {}
    for f in files:
        body = re.sub(r"//[^\n]*|/\*.*?\*/", " ", Path(f).read_text(errors="replace"), flags=re.S)
        for m in re.finditer(r"\bmodule\s+(\w+)\s*(?:#\s*\((.*?)\)\s*)?\(", body, re.S):
            found[m[1]] = {k: v.strip() for k, v in re.findall(r"(\w+)\s*=\s*([^,]*)", m[2] or "")}
    return found


def inlined(circuit):
    """Outputs of a circuit without registers, as terms over its inputs."""
    if circuit.bindings["next"] or circuit.info["choices"]:
        raise Unsupported("a view or function has to be combinational and defined for all inputs")
    known = {i: e.tree for i, e in circuit.bindings["gates"]}
    def open_(t):
        if t[0] == "input":
            return known.get(t[2], t)
        return tuple(open_(x) if type(x) is tuple else x for x in t)
    for i, _ in circuit.bindings["gates"]:
        known[i] = open_(known[i])
    outputs = {i: open_(e.tree) for i, e in circuit.bindings["outputs"]}
    return {r["name"]: outputs[r["id"]] for r in circuit.info["outputs"]}


def rewired(t, table):
    if t[0] == "input":
        return table[t[2]]
    return tuple(rewired(x, table) if type(x) is tuple else x for x in t)


def net(circuit, name):
    """A named register, memory or net of the source as a term."""
    for bank in ("inputs", "registers"):
        for r in circuit.info[bank]:
            if r["name"] == name:
                return wire(r["width"], r["id"])
    row = circuit.module["netnames"].get(name)
    if row is None or any(b in ("x", "z") for b in row["bits"]):
        raise Unsupported(f"the block has no register or net {name}")
    return circuit.read(row["bits"]).tree


class Sources:
    """The files with what they say about each block."""
    def __init__(self, files, defines=(), options=None, functions=(), views=()):
        self.files, self.defines, self.options = [str(f) for f in files], list(defines), options or Options()
        self.modules = survey(self.files)
        self.functions, self.views = dict(functions), dict(views)

    def circuit(self, top, params):
        module, meta = elaborate(self.files, top, params, self.defines, options=self.options)
        return Circuit(module).build(), meta

    def helper(self, top, kind, params):
        name = getattr(self, kind+"s").get(top, f"{top}_{kind}")
        if name not in self.modules:
            if top in getattr(self, kind+"s"):
                raise Unsupported(f"no module {name}")
            return None
        return self.circuit(name, {k: v for k, v in params.items() if k in self.modules[name]})[0]

    def function(self, top, params, width, out):
        """What the block does to each word, as a term over wire 0. The identity if nobody says it."""
        c = self.helper(top, "function", params)
        if c is None:
            if width != out:
                raise Unsupported(f"words of {width} bits enter and words of {out} bits leave: write a module {top}_function")
            return wire(width, 0)
        if len(c.info["inputs"]) != 1 or len(c.info["outputs"]) != 1:
            raise Unsupported("a function of words has one input and one output")
        (x,), (y,) = c.info["inputs"], c.info["outputs"]
        if (x["width"], y["width"]) != (width, out):
            raise Unsupported(f"the function maps {x['width']} bits to {y['width']}, but the block {width} to {out}")
        return rewired(inlined(c)[y["name"]], {x["id"]: wire(width, 0)})

    def view(self, top, params, circuit, face):
        """What the source says about the words inside a block."""
        c = self.helper(top, "view", params)
        if c is None:
            return None
        table = {r["id"]: net(circuit, r["name"]) for r in c.info["inputs"]}
        out = {k: rewired(t, table) for k, t in inlined(c).items()}
        cells = []
        while f"word{len(cells)}" in out:
            cells.append(out[f"word{len(cells)}"])
        names = ["rank"] if len(face.inputs) == 1 else [f"rank_{s.name}" for s in face.inputs]
        extra = set(out) - {f"word{k}" for k in range(len(cells))} - {"count", "steps", *names}
        if extra or cells and "count" not in out:
            raise Unsupported(f"a view has the outputs count, word0, word1 and so on, steps and {', '.join(names)}, not {', '.join(sorted(extra))}")
        if any(t[1] != face.output.width for t in cells):
            raise Unsupported("the words of the view do not have the width of the output")
        return View(out.get("count", const(1, 0)), cells, wait=out.get("steps", const(1, 0)), ranks=[out.get(k) for k in names], said=f"as {top}_view says")


def loose_paths(circuit, face):
    """Refuse combinational paths from the receiver's ready to valid and data of the output.
    Two such blocks in a row could wait for each other within a cycle."""
    behind = {}
    for i, e in circuit.bindings["gates"]:
        behind[i] = any(t[2] == face.output.ready or behind.get(t[2], False) for t in leaves(e.tree))
    for i, e in circuit.bindings["outputs"]:
        if i in (face.output.valid, face.output.data) and any(t[2] == face.output.ready or behind.get(t[2], False) for t in leaves(e.tree)):
            raise Unsupported(f"{'valid' if i == face.output.valid else 'data'} of stream {face.output.name} depends on its ready in the same cycle")


# Search

@dataclass
class Proved:
    circuit: Circuit
    face: Interface
    fns: list
    view: View
    result: Result
    done: dict
    groups: list        # Rules with their proofs.
    clear: tuple


class Search:
    def __init__(self, circuit, face, fns, seconds=120):
        self.c, self.face, self.fns, self.seconds = circuit, face, fns, seconds
        self.prover = Prover(circuit)
        circuit.gate_terms = {i: e.tree for i, e in circuit.bindings["gates"]}      # The search reads them.
        if self.prover.sim.assumed:
            raise Unsupported("the source assumes something about its inputs, which the contract cannot carry")
        self.start = ((face.reset, int(face.high)),)
        self.invariant, self.found = [], None

    def follows(self, facts, seconds=20):
        given = [("at", k, f.term) for k in (0, 1) for f in self.invariant]
        try:
            return certify(self.prover, 2, given, facts, seconds)
        except (Unsupported, Limit):
            return None

    def views(self):
        """Guesses for blocks without a view: no words inside, one word that shows, or a known buffer."""
        y = self.face.output
        yield View(const(1, 0), [], said="no word inside")
        yield View(bit(y.valid), [wire(y.width, y.data)], said="one word, which shows")
        for q, _ in self.found.queues if self.found else ():
            if q["cells"][0][1] == y.width:
                yield View(q["count"], q["cells"], q["ring"], q["front"], said=q["text"].split(" is a queue")[0] + f" with {q['name']} words")
        # One word in a register, with a flag. It may pass through while the register is empty.
        rows = self.c.info["registers"]
        pairs = [(f, r) for f in rows if f["width"] == 1 for r in rows if r["width"] == y.width and r is not f]
        for f, r in pairs[:20]:
            for full in (True, False):
                yield View(bit(f["id"]) if full else ("inv", 1, bit(f["id"])), [wire(y.width, r["id"])], said=f"{r['name']} if {'' if full else 'not '}{f['name']}")

        for depth in (2, 3):
            view = self.emptied(depth)
            if view:
                yield view

    def emptied(self, depth):
        """The words that would show, one after the other, if the receiver took them and none came.
        This reads a small buffer without knowing its registers, unless it has gaps between words."""
        known, y = {i: e.tree for i, e in self.c.bindings["gates"]}, self.face.output
        known.update((i, e.tree) for i, e in self.c.bindings["outputs"])
        def opened(t):
            """Over registers and inputs only."""
            if t[0] == "input":
                if t[2] not in known:
                    return t
                if known[t[2]][0] != "input" or known[t[2]][2] in known:
                    known[t[2]] = opened(known[t[2]])
                return known[t[2]]
            out = tuple(opened(x) if type(x) is tuple else x for x in t)
            if weight(out) > 2000:
                raise Limit()
            return out
        try:
            still = {self.face.reset: const(1, 1-int(self.face.high)), y.ready: const(1, 1)}
            still.update((s.valid, const(1, 0)) for s in self.face.inputs)
            def put(t, table):
                return table.get(t[2], t) if t[0] == "input" else tuple(put(x, table) if type(x) is tuple else x for x in t)
            step = {i: put(opened(e.tree), still) for i, e in self.c.bindings["next"]}
            full, word, count, cells = opened(bit(y.valid)), opened(wire(y.width, y.data)), None, []
            c = depth.bit_length()
            for _ in range(depth):
                count = ("zext", c, full) if count is None else ("bin", c, "add", count, ("zext", c, full))
                cells.append(word)
                full, word = put(full, step), put(word, step)
                if weight(full) + weight(word) > 2000:
                    raise Limit()
        except (Limit, RecursionError):
            return None
        return View(count, cells, said=f"the next {depth} words that show")

    def ranks(self, view):
        yield const(1, 0)
        yield view.count
        for r in self.c.info["registers"]:
            if r["width"] == 1:
                yield bit(r["id"])
                yield ("inv", 1, bit(r["id"]))

    def settle(self, view):
        """The view with a rank for each input, if all rules follow."""
        if self.follows(word_rules(self.face, view, self.fns)) is None or self.follows([held_rules(self.face, [None]*2)[0]]) is None:
            return None
        ranks = list(view.ranks or [None]*len(self.face.inputs))
        for n, given in enumerate(ranks):
            for r in [given] if given else self.ranks(view):
                trial = [r if k == n else None for k in range(len(ranks))]
                if self.follows([held_rules(self.face, trial)[1][n]]) is not None:
                    ranks[n] = r
                    break
            else:
                return None
        return View(view.count, view.cells, view.ring, view.front, view.wait, ranks, view.said)

    def run(self, stated=None):
        for stage in (0, 1):
            if stage:
                if not self.c.info["registers"]:
                    break
                self.found = discover(self.c, [self.start], self.seconds)
                if not self.found or self.found.depth != 1:
                    break
                self.prover, self.invariant = self.found.prover, self.found.invariant
                if self.found.start != self.start:
                    # The facts were proved from the declared initial values. Keep those that a reset gives too.
                    rng, p = random.Random(1), self.prover
                    kept = attempt(p.entered, self.invariant, self.start, None, time.monotonic()+20, rng)
                    self.invariant = kept and attempt(p.reachable, kept, time.monotonic()+20, rng) or []
            for view in [stated] if stated else self.views():
                full = self.settle(view)
                if full:
                    return self.finish(full)
        return None

    def needed(self, goals):
        """The invariants that the rules use, and those that these need in turn."""
        p, facts, keep = self.prover, self.invariant, set()
        def used(k, frames, goals):
            given = [("at", f, x.term) for f in frames for x in facts]
            parts, marks = p.cone([(f[1] if f[0] == "at" else None, f[-1]) for f in given + goals], k), []
            clauses, _ = emit(k, p.jobs(parts) + [("given", f) for f in given] + [("goal", f) for f in goals], marks)
            _, steps = solve(clauses, 60, proof=True)
            here = {h for _, hints in steps for h in hints}
            return {n % len(facts) for n, m in enumerate(marks) if m in here}
        todo = used(2, (0, 1), goals) if facts else set()
        while todo:
            keep |= todo
            todo = used(2, (0,), [("at", 1, facts[n].term) for n in sorted(todo)]) - keep
        return [facts[n] for n in sorted(keep)]

    def finish(self, view):
        p, goals = self.prover, rules(self.face, view, self.fns)
        self.invariant = self.needed(goals)
        result = Result(p, self.start if self.invariant else (), None, self.invariant, [])
        done = finish_invariant(result, 60) if self.invariant else {}
        self.invariant = result.invariant
        groups, todo = [], [goals[k:k+GROUP] for k in range(0, len(goals), GROUP)]
        while todo:
            group = todo.pop(0)
            proof = self.follows(group, 60)
            if proof is None:
                raise Unsupported("a rule lost its proof")
            if proof[3] > WORK and len(group) > 1:
                todo[:0] = [group[:len(group)//2], group[len(group)//2:]]
            else:
                groups.append((group, proof))
        active = bit(self.face.reset) if self.face.high else ("inv", 1, bit(self.face.reset))
        clear = certify(p, 2, [("at", 0, active)], [("at", 1, eq(view.count, const(view.count[1], 0)))], 30)
        return Proved(self.c, self.face, self.fns, view, result, done, groups, clear)


# Lean

def namespaced(circuit, name):
    """The model in a namespace of its own."""
    text = circuit.emit().replace("import Verilog2Lean.Validate\n", "import Verilog2Lean.Attach\nimport Verilog2Lean.Validate\n")
    return text.replace("namespace Generated", f"namespace {name}").replace("end Generated\n", "")


def proof_text(proof):
    return f"⟨{uses(proof[0])},\n  {proof[1]}⟩"


def fact_text(f):
    return f"(.over {term(f[-1])})" if f[0] == "over" else f"(.at {f[1]} {term(f[-1])})"


HEAD = ["set_option maxRecDepth 1000000", "open Verilog2Lean.Induct Verilog2Lean.Refute Verilog2Lean.Compose"]


def widths(face):
    return " ".join(str(s.width) for s in [*face.inputs, face.output])


def block_text(face):
    """Definitions of the pins and of the component."""
    streams = [*face.inputs, face.output]
    names = ["x", "y", "z"][:len(streams)]
    out = [f"def {n} : Ports := {s.lean()}" for n, s in zip(names, streams)]
    kind = "stageBlock" if len(streams) == 2 else "joinBlock"
    left = " ⊗ ".join(f"Stream (BitVec {s.width})" for s in face.inputs)
    return out + [f"def block : Block ({left}) (Stream (BitVec {face.output.width})) := {kind} design {widths(face)} {face.reset} {str(face.high).lower()} {' '.join(names)}"]


def document(found, name):
    """Lean text for the model and its contract."""
    face, view, r = found.face, found.view, found.result
    p = r.prover
    lo = min([*p.gates, *p.outputs])
    text, names, _ = lean(r, found.done)
    out = [namespaced(found.circuit, name), "section", *HEAD, text, *block_text(face)]
    same = [t[0] == "input" for t in found.fns]
    out += [f"/-- The words inside: {view.said}. -/",
            f"def inside : Inside {face.output.width} {view.count[1]} {view.front[1]} {view.wait[1]} where",
            f"  count := {term(view.count)}", f"  cells := {listed(map(term, view.cells))}", f"  ring := {str(view.ring).lower()}",
            f"  front := {term(view.front)}", f"  wait := {term(view.wait)}"]
    marks = [""] if len(face.inputs) == 1 else ["₁", "₂"]
    for m, fn, rank, s in zip(marks, found.fns, view.ranks, face.inputs):
        out += [f"def fn{m} : Expr {face.output.width} := {term(fn)}", f"def rank{m} : Expr {rank[1]} := {term(rank)}",
                f"/-- What the block does to each word of {s.name}. -/",
                f"def f{m} : BitVec {s.width} → BitVec {face.output.width} := fn{m}.fn {s.width}"]
    given = []
    for k, (group, proof) in enumerate(found.groups):
        out += [f"def rules_{k} : List Fact := {listed(map(fact_text, group))}", f"def rules_{k}_proof : Proof := {proof_text(proof)}",
                f"theorem rules_{k}_given : behaviour.gives design rules_{k}_proof rules_{k} = true := by decide +kernel"]
        given.append(f"Claim.follows behaviour_shape behaviour_base behaviour_step rules_{k}_given s u h t late" if r.invariant else
                     f"Claim.frees behaviour_shape rfl rules_{k}_given s u h t")
    whole, proof = f"rules_{len(given)-1}", given[-1]
    for k in range(len(given)-2, -1, -1):
        whole, proof = f"(rules_{k} ++ {whole})", f"(List.forall_mem_append.mpr ⟨{given[k]}, {proof}⟩)"
    ranks = " ".join(str(x[1]) for x in view.ranks) + " " + " ".join("rank"+m for m in marks)
    fns = " ".join("fn"+m for m in marks)
    ports = " ".join(["x", "y", "z"][:len(marks)+1])
    kind = "stage" if len(marks) == 1 else "join"
    into = " ".join(str(s.width) for s in face.inputs)
    statement = f"{kind}Rules inside {into} {fns} {ranks} {face.reset} {str(face.high).lower()} {ports}"
    out += [f"theorem rules_same : {statement} = {whole} := by with_unfolding_all rfl",
            f"def clear_proof : Proof := {proof_text(found.clear)}",
            f"theorem ruled : Ruled design {face.reset} {str(face.high).lower()} inside.count ({statement}) :=",
            f"  ruled_of (k := behaviour) (p := clear_proof) behaviour_shape rfl {'(.inr rfl)' if r.invariant else '(.inl rfl)'} (by decide)",
            f"    (fun s u h t {'late' if r.invariant else '_'} f m => {proof} f (rules_same ▸ m)) (by decide +kernel)",
            f"theorem proper : block.proper {lo} = true := by decide +kernel"]
    cap = len(view.cells)
    result = [f"id" if s else "f"+m for s, m in zip(same, marks)]
    fold = [f"show f{m} = id from fn_id" if s else "" for s, m in zip(same, marks)]
    rewriting = ", ".join(x for x in fold if x)
    call = (f"stage_meets inside fn rank behaviour_shape proper (by decide) (by decide) ruled" if kind == "stage" else
            f"join_meets inside fn₁ fn₂ rank₁ rank₂ behaviour_shape proper (by decide) (by decide) (by decide) ruled")
    caps = str(cap) if kind == "stage" else f"{cap} {cap}"
    general = f"{kind} {caps} " + " ".join("f"+m for m in marks)
    out += [f"/-- The contract, for every infinite run in any surroundings. -/",
            f"theorem contract : block.comp.Meets ({kind} {caps} {' '.join(result)}) := by",
            f"  have h : block.comp.Meets ({general}) := {call}",
            *([f"  rw [{rewriting}] at h"] if rewriting else []), "  exact h",
            "end", f"end {name}", f"#print axioms {name}.contract"]
    return "\n".join(out) + "\n"


def audited(log, expected):
    """Whether the log lists the expected theorems, with the three standard axioms at most."""
    rows = dict(re.findall(r"^'([^'\n]+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", log, re.M))
    wrong = {n: a for n, a in rows.items() if "[" in a and
             {x.strip() for x in a[a.index("[")+1:-1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}}
    return set(expected) <= set(rows) and not wrong


def fresh(path, text):
    """Whether Lean has checked the same text before, against the library as it is now."""
    done, library = path.with_suffix(".olean"), Path(environment()["LEAN_PATH"])
    return path.exists() and done.exists() and path.read_text() == text and \
        done.stat().st_mtime > max(p.stat().st_mtime for p in (library/"Verilog2Lean").glob("*.olean"))


def compile_lean(path, expected, timeout=900):
    """Check a file with Lean and keep its compiled form beside it, so that others can import it."""
    env = environment()
    env["LEAN_PATH"] = os.pathsep.join([str(path.parent.resolve()), env["LEAN_PATH"]])
    started = time.monotonic()
    p = subprocess.run(["lean", "-DwarningAsError=true", "-s", "64000", "-o", str(path.with_suffix(".olean")), str(path)],
                       env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    path.with_suffix(".log").write_text(p.stdout)
    if p.returncode or not audited(p.stdout, expected):
        path.with_suffix(".olean").unlink(missing_ok=True)
        raise Unsupported(f"Lean rejected {path}, see {path.with_suffix('.log')}")
    return time.monotonic() - started


def said(found):
    face, cap = found.face, len(found.view.cells)
    into = " and ".join(s.name for s in face.inputs)
    return f"contract holds: {into} -> {face.output.name}, at most {cap} {'word' if cap == 1 else 'words'} inside ({found.view.said})"


def prove(sources, top, params, name, reset=None, seconds=120, level=None):
    """The contract of a block as (what was proved, Lean text), or None twice, then the search and the metadata."""
    circuit, meta = sources.circuit(top, params)
    face = interface(circuit.info, reset, level)
    loose_paths(circuit, face)
    fns = [sources.function(top, params, s.width, face.output.width) for s in face.inputs]
    search = Search(circuit, face, fns, seconds)
    found = search.run(sources.view(top, params, circuit, face))
    if found is None:
        return None, None, search, meta
    return found, document(found, name), search, meta


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("files", nargs="+")
    p.add_argument("--top", required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("-P", "--param", action="append", default=[])
    p.add_argument("-D", "--define", action="append", default=[])
    p.add_argument("--reset", help="name of the reset input")
    p.add_argument("--reset-level", choices=["high", "low"], help="level at which the reset is active (default: low if its name ends in n, else high)")
    p.add_argument("--function", help="module with the function of each word (default: <top>_function, if there is one)")
    p.add_argument("--view", help="module that reads the words inside (default: <top>_view, if there is one)")
    p.add_argument("--seconds", type=float, default=120)
    args = p.parse_args()
    if args.out.suffix != ".lean" or not re.fullmatch(r"[A-Z]\w*", args.out.stem):
        p.error("the output needs a name such as Fifo.lean")
    try:
        params = {k: int(v, 0) for k, v in (x.split("=", 1) for x in args.param)}
        sources = Sources(args.files, args.define, functions={args.top: args.function} if args.function else (), views={args.top: args.view} if args.view else ())
        found, text, search, meta = prove(sources, args.top, params, args.out.stem, args.reset, args.seconds, args.reset_level)
        if found is None:
            from .breach import report
            raise SystemExit(report(search, meta, args.out))
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
        seconds = compile_lean(args.out, [f"{args.out.stem}.contract"])
        args.out.with_suffix(".json").write_text(json.dumps(dict(meta, status="proved", capacity=len(found.view.cells), view=found.view.said,
                                                                 invariants=[f.text for f in found.result.invariant], lean_seconds=round(seconds, 1)), indent=2)+"\n")
        print(f"{args.top}: {said(found)}\n{found.face.said}")
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as e:
        p.exit(1, f"No contract: {e}\n")


if __name__ == "__main__":
    main()

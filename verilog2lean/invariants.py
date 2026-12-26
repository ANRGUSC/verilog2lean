"""Discover what a circuit does in every cycle, then prove it in Lean.

Two methods work together. induct.py guesses facts of any width from random
samples and proves them by induction with a SAT solver. This module computes,
for a small group of registers, every value reachable from reset, with all
other logic left free where it does not fit. The resulting set is closed under
one clock edge by construction. Lean's kernel rechecks both kinds of proof and
derives theorems for every later cycle.

A separate claim lists every register that the reset sets to a constant.

For an assertion without a proof, falsify.py looks for a run on which it fails.

Lean checks the claims in the order of the file, the invariants first. If it needs too
much time or memory, the claims that it has finished stay, and the file ends there.

RTL assertions exposed by --assertions are guesses for the first method and
goals for the second, under the invariant of the registers that they read."""
import argparse
import json
import os
from pathlib import Path
import pty
import re
import resource
import select
import subprocess
import time

from .expr import Unsupported, numeral
from .clock import clock
from .confirm import replayed
from .falsify import falsify, lean as lean_failure, told
from .frontend import digest
from .induct import Prover, discover, finish, follows, lean, lean_reset
from .known import audit_names
from .library import environment
from .refute import Limit
from .replay import rebuild
from .sweep import Cone, Sweep, needs, settled

BUDGET = 16
STATES = 8
GROUPS = 24


def term(t):
    """Print a tuple term in the syntax of Verilog2Lean.Circuit.Expr."""
    tag, w = t[0], t[1]
    if tag == "input":
        return f"(.input {t[2]} : Expr {w})"
    if tag == "lit":
        return f"(.lit ({numeral(t[2])}#{w}) : Expr {w})"
    if tag == "inv":
        return f"(.inv {term(t[2])})"
    return f"(.{tag} .{t[2]} {term(t[3])} {term(t[4])})"


def conj(op, items, empty):
    """A balanced tree, so that the term stays shallow."""
    if not items:
        return ("lit", 1, empty)
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return ("bin", 1, op, conj(op, items[:mid], empty), conj(op, items[mid:], empty))


def starting(pairs):
    return "[" + ", ".join(f"({i}, {str(bool(v)).lower()})" for i, v in pairs) + "]"


class Explorer:
    def __init__(self, circuit):
        self.c = circuit
        info = circuit.info
        circuit.gate_terms = {i: e.tree for i, e in circuit.bindings["gates"]}
        self.next = {i: e.tree for i, e in circuit.bindings["next"]}
        self.outputs = {i: e.tree for i, e in circuit.bindings["outputs"]}
        self.reg = {r["id"]: r for r in info["registers"]}
        self.inputs = {r["id"]: r for r in info["inputs"]}
        # Every wire that a certificate treats as given lies below the first gate.
        self.lo = min(circuit.gate_terms, default=circuit.serial + 1)
        self.starts = self.resets()

    def resets(self):
        """Input conditions that may force registers into a known state."""
        ports = self.c.module["ports"]
        single = {ports[r["name"]]["bits"][0]: r["id"] for r in self.inputs.values()
                  if r["width"] == 1 and r["name"] in ports}
        found = {}
        for r in self.reg.values():
            cell = self.c.module["cells"].get(r.get("cell"))
            if cell is None:
                continue
            for key in ("ARST", "SRST", "CLR", "SET"):
                if len(cell["connections"].get(key, [])) != 1:
                    continue
                high = int(cell["parameters"][key+"_POLARITY"], 2)
                known = self.c.facts.implied(cell["connections"][key][0], high)
                lits = {single[b]: v for b, v in known.items() if b in single}
                if key == "SRST" and self.c.events:
                    lits[r["event"]] = 1
                if lits:
                    found.setdefault(tuple(sorted(lits.items())), set()).add(r["id"])
        for i, r in self.inputs.items():
            if r["width"] == 1 and re.search(r"rst|reset", r["name"], re.I):
                for v in (0, 1):
                    found.setdefault(((i, v),), set())
        order = sorted(found, key=lambda k: -len(found[k]))
        # All resets together also cover registers with separate resets.
        merged = {}
        for k in order:
            if found[k] and all(merged.get(i, v) == v for i, v in k):
                merged.update(k)
        joint = tuple(sorted(merged.items()))
        if joint and joint not in found:
            order.insert(1, joint)
        return [k for k in order if all(i < self.lo for i, _ in k)][:6]

    def value(self, group, v):
        """The condition that the group holds the packed value v."""
        out = []
        for i in group:
            w = self.reg[i]["width"]
            out.append(("cmp", 1, "eq", ("input", w, i), ("lit", w, v & ((1 << w)-1))))
            v >>= w
        return conj("and", out, 1)

    def predicate(self, group, values):
        width = sum(self.reg[i]["width"] for i in group)
        values = sorted(values)
        if len(group) == 1 and values == list(range(len(values))):
            return ("cmp", 1, "ule", ("input", width, group[0]), ("lit", width, values[-1]))
        if len(values) <= 1 << (width-1):
            return conj("or", [self.value(group, v) for v in values], 0)
        rest = sorted(set(range(1 << width)) - set(values))
        return ("inv", 1, conj("or", [self.value(group, v) for v in rest], 0))

    def describe(self, group, values):
        names = [self.reg[i]["name"] for i in group]
        values, width = sorted(values), sum(self.reg[i]["width"] for i in group)
        if len(group) == 1:
            if values == list(range(len(values))):
                return f"{names[0]} <= {values[-1]}"
            if len(values) == width and all(v and v & (v-1) == 0 for v in values):
                return f"{names[0]} is one-hot"
            if len(values) == width+1 and all(v & (v-1) == 0 for v in values):
                return f"{names[0]} is zero or one-hot"
            if len(values) <= 12:
                return f"{names[0]} in {{{', '.join(map(str, values))}}}"
            return f"{names[0]} never in {{{', '.join(map(str, sorted(set(range(1 << width))-set(values))[:12]))}}}"
        if len(values) <= 8:
            rows = []
            for v in values:
                parts = []
                for i in group:
                    w = self.reg[i]["width"]
                    parts.append(str(v & ((1 << w)-1)))
                    v >>= w
                rows.append("(" + ", ".join(parts) + ")")
            return f"({', '.join(names)}) in {{{', '.join(rows)}}}"
        return f"({', '.join(names)}) stays in {len(values)} of {1 << width} combinations"

    def explore(self, group, goals=()):
        """Reachable values of the group, with the cone that proves it."""
        roots = [self.next[i] for i in group] + [self.outputs[g] for g in goals]
        # The predicate reads each register whole, so all of its bits are free bits.
        roots += [("input", self.reg[i]["width"], i) for i in group]
        cone = Cone(self.c, roots, BUDGET)
        if not cone.ok:
            return None
        s = cone.sweep()
        now = [x for i in group for x in s.table[i]]
        after = [x for i in group for x in s.eval(self.next[i])]
        if None in after:
            return None
        size = 1 << len(now)
        def equal(cols, v):
            out = s.full
            for k, c in enumerate(cols):
                out &= c if v >> k & 1 else s.full ^ c
            return out
        become = [equal(after, v) for v in range(size)]
        best = None
        options = [("start", k) for k in ((), *self.starts)]    # Some facts hold after one sample from any state.
        initial = self.initial(group)
        if initial is not None:
            options.append(("initial", initial))
        for kind, what in options:
            if kind == "start":
                first = cone.sweep(what)
                begin = [x for i in group for x in first.eval(self.next[i])]
                if None in begin:
                    continue
                reached = {v for v in range(size) if equal(begin, v)}
            else:
                reached = {what}
            pending = list(reached)
            while pending and len(reached) < size:
                rows = equal(now, pending.pop())
                for v in range(size):
                    if v not in reached and become[v] & rows:
                        reached.add(v)
                        pending.append(v)
            if len(reached) < size and (best is None or len(reached) < len(best["values"])):
                best = dict(group=group, values=reached, kind=kind, start=what, cone=cone, sweep=s)
        return best

    def holds(self, group, values, kind, start):
        """Recheck a claim on this circuit. None means the cone does not fit."""
        roots = [self.next[i] for i in group] + [("input", self.reg[i]["width"], i) for i in group]
        cone = Cone(self.c, roots, BUDGET)
        if not cone.ok:
            return None
        s = cone.sweep()
        inv = self.predicate(group, values)
        after = Sweep(cone.bits)
        after.table = {i: s.eval(self.next[i]) for i in group}
        now, then = s.eval(inv)[0], after.eval(inv)[0]
        if then is None:
            return None
        if now & (s.full ^ then):
            return False
        if kind == "start":
            first = cone.sweep(start)
            after.table = {i: first.eval(self.next[i]) for i in group}
            entered = after.eval(inv)[0]
            return None if entered is None else entered == s.full
        return True

    def resets_all(self):
        """The registers that one start sample sets to constants, at any width."""
        best = None
        for start in self.starts:
            values, gates = settled(self.c, start, self.next)
            if values and (best is None or len(values) > len(best["values"])):
                best = dict(kind="reset", start=start, values=values, gates=gates)
        return best

    def initial(self, group):
        value = shift = 0
        for i in group:
            init = self.reg[i].get("init")
            if init is None or "x" in init:
                return None
            value |= int(init, 2) << shift
            shift += self.reg[i]["width"]
        return value

    def groups(self):
        """Single registers first, then small sets that influence each other."""
        small = [i for i, r in self.reg.items() if r["width"] <= STATES and r["kind"] != "$previous"]
        yield from ((i,) for i in small)
        reads = {}
        for i in small:
            cone = Cone(self.c, [self.next[i]], 40)
            wires = {w for _, w in cone.free} if cone.ok else set()
            reads[i] = {j for j in wires if j in self.reg and self.reg[j]["width"] <= STATES}
        seen = set()
        for i in small:
            group = [i]
            for j in sorted(reads[i] - {i}, key=lambda j: (i not in reads.get(j, ()), self.reg[j]["width"], j)):
                if sum(self.reg[k]["width"] for k in group) + self.reg[j]["width"] <= STATES:
                    group.append(j)
            key = tuple(sorted(group))
            if len(key) > 1 and key not in seen:
                seen.add(key)
                yield key

    def discover(self, limit=GROUPS, seconds=60):
        """Nontrivial invariants. A joint set must say more than its parts."""
        started, found, single = clock(), [], {}
        for group in self.groups():
            if len(found) >= limit or clock() - started > seconds:
                break
            result = self.explore(group)
            if result is None:
                continue
            if len(group) == 1:
                single[group[0]] = len(result["values"])
            else:
                product = 1
                for i in group:
                    product *= single.get(i, 1 << self.reg[i]["width"])
                if len(result["values"]) >= product:
                    continue
            found.append(result)
        return found

    def goals(self, seconds=60, proved=()):
        """Further assertions, each with registers whose reachable set implies it."""
        started, already, proved, open_goals = clock(), proved, [], []
        rows = {r["name"]: r for r in self.c.info["outputs"]}
        for check in self.c.info["checks"]:
            if check["flavor"] != "assert" or check["output"] in already:
                continue
            row, done = rows[check["output"]], False
            t = self.outputs[row["id"]]
            for group in self.supports(t):
                if done or clock() - started > seconds:
                    break
                result = self.explore(group, (row["id"],)) if group else self.immediate(t)
                if result is None:
                    continue
                s = result["sweep"]
                column = s.eval(t)[0]
                holds = s.eval(self.predicate(group, result["values"]))[0] if group else s.full
                if column is not None and holds & (s.full ^ column) == 0:
                    proved.append(dict(result, goal=row["id"], name=check["output"]))
                    done = True
            if not done:
                open_goals.append(check["output"])
        return proved, open_goals

    def immediate(self, t):
        cone = Cone(self.c, [t], BUDGET)
        return dict(group=(), values={0}, kind="any", start=(), cone=cone, sweep=cone.sweep()) if cone.ok else None

    def supports(self, t):
        yield ()
        wires = {}
        frontier, regs, seen = [t], [], set()
        while frontier and len(regs) < 12:
            wires = {}
            for x in frontier:
                needs(x, set(range(x[1])), wires)
            frontier = []
            for _, i in sorted(wires, key=lambda p: p[1]):
                if i in seen:
                    continue
                seen.add(i)
                if i in self.reg and self.reg[i]["width"] <= STATES:
                    regs.append(i)
                elif i in self.c.gate_terms:
                    frontier.append(self.c.gate_terms[i])
        group = []
        for i in regs:
            if sum(self.reg[k]["width"] for k in group) + self.reg[i]["width"] <= STATES + 2:
                group.append(i)
                yield tuple(sorted(group))

    def reset_said(self, result):
        values = result["values"]
        said = "reset sets " + ", ".join(f"{self.reg[i]['name']} = {v if v < 1 << 64 else hex(v)}" for i, v in sorted(values.items(), key=lambda x: self.reg[x[0]]["name"])[:40])
        return said + (f" and {len(values)-40} more" if len(values) > 40 else "")

    def reset_certificate(self, k, result):
        """One theorem for all registers that the reset sets to constants, without the solver."""
        name, values = f"claim_{k}", result["values"]
        inv = conj("and", [("cmp", 1, "eq", ("input", self.reg[i]["width"], i), ("lit", self.reg[i]["width"], v))
                           for i, v in values.items()], 1)
        said = self.reset_said(result)
        marks = lambda ids: "marks [" + ", ".join(map(str, ids)) + "]"
        lines = [f"/-- {said.replace('-/', '- /')} -/", f"def {name} : Certificate where", "  bits := []", "  wires := []",
                 f"  gates := {marks(result['gates'])}", f"  registers := {marks(values)}", "  outputs := marks []",
                 f"  lo := {self.lo}", f"  inv := {term(inv)}", f"  start := {starting(result['start'])}",
                 "  goal := (.lit (1#1) : Expr 1)",
                 f"theorem {name}_entered : {name}.entered design = true := by decide +kernel",
                 f"theorem {name}_once (s u : Env) (h : {name}.Starts u) : {name}.inv.eval (design.compiledStep s u) = 1 :=",
                 f"  once {name}_entered s u h"]
        names = [f"{name}_entered", f"{name}_once"]
        return "\n".join(lines + [f"#print axioms {n}" for n in names]), names, said

    def certificate(self, k, result):
        """Lean text for one invariant and, if present, one goal."""
        group, cone = result["group"], result["cone"]
        inv = self.predicate(group, result["values"]) if group else ("lit", 1, 1)
        start = result["start"] if result["kind"] == "start" else ()
        bits = list(cone.bits)
        wires = sorted({(w, i) for w, i, _ in bits}, key=lambda p: p[1])
        marks = lambda ids: "marks [" + ", ".join(map(str, ids)) + "]"
        goal = f"(.input {result['goal']} : Expr 1)" if "goal" in result else "(.lit (1#1) : Expr 1)"
        name = f"claim_{k}"
        said = self.describe(group, result["values"]) if group else "no register condition"
        lines = [f"/-- {said.replace('-/', '- /')} -/",
                 f"def {name} : Certificate where",
                 "  bits := [" + ", ".join(f"⟨{w}, {i}, {p}⟩" for w, i, p in bits) + "]",
                 "  wires := [" + ", ".join(f"({w}, {i})" for w, i in wires) + "]",
                 f"  gates := {marks(cone.inside)}",
                 f"  registers := {marks(group)}",
                 f"  outputs := {marks([result['goal']] if 'goal' in result else [])}",
                 f"  lo := {self.lo}", f"  inv := {term(inv)}", f"  start := {starting(start)}", f"  goal := {goal}",
                 f"theorem {name}_kept : {name}.kept design = true := by decide +kernel"]
        names = [f"{name}_kept"]
        ctx = "(s : Env) (u : Nat → Env)"
        if result["kind"] == "start":
            lines += [f"theorem {name}_entered : {name}.entered design = true := by decide +kernel",
                      f"theorem {name}_always {ctx} (h : {name}.Starts (u 0)) (t : Nat) :",
                      f"    {name}.inv.eval (design.compiledStateAt s u (t+1)) = 1 :=",
                      f"  always_after {name}_kept {name}_entered s u h t"]
            names += [f"{name}_entered", f"{name}_always"]
        elif group:
            lines += [f"theorem {name}_always {ctx} (h : {name}.inv.eval s = 1) (t : Nat) :",
                      f"    {name}.inv.eval (design.compiledStateAt s u t) = 1 :=",
                      f"  always_from {name}_kept s u h t"]
            names.append(f"{name}_always")
        if "goal" in result:
            lines.append(f"theorem {name}_shown : {name}.shown design = true := by decide +kernel")
            names += [f"{name}_shown", f"{name}_goal"]
            if result["kind"] == "start":
                lines += [f"theorem {name}_goal {ctx} (h : {name}.Starts (u 0)) (t : Nat) :",
                          f"    {name}.goal.eval (design.compiledObserve (design.compiledStateAt s u (t+1)) (u (t+1))) = 1 :=",
                          f"  goal_after {name}_kept {name}_entered {name}_shown s u h t"]
            else:
                given = "" if not group else f" (h : {name}.inv.eval s = 1)"
                proof = "h" if group else "rfl"
                lines += [f"theorem {name}_goal {ctx}{given} (t : Nat) :",
                          f"    {name}.goal.eval (design.compiledObserve (design.compiledStateAt s u t) (u t)) = 1 :=",
                          f"  goal_from {name}_kept {name}_shown s u {proof} t"]
        lines += [f"#print axioms {n}" for n in names]
        return "\n".join(lines), names, said


class Findings:
    """Everything that is known about a circuit before Lean checks it."""
    def __init__(self, circuit, seconds=90, exact=GROUPS):
        started = clock()
        self.c, self.explorer, self.behaviour, self.proofs = circuit, Explorer(circuit), None, {}
        self.trouble = None
        try:
            asserted = sum(x["flavor"] == "assert" for x in circuit.info["checks"])
            # A large suite of assertions needs long proofs, and is worth the time.
            self.behaviour = discover(circuit, self.explorer.starts, seconds*(.6 if asserted < 20 else 1.5))
            if self.behaviour:
                self.proofs = finish(self.behaviour, seconds*(.3 if asserted < 20 else 1.5))
        except (Limit, Unsupported, RecursionError, MemoryError) as e:
            # The exact method below still works without the solver.
            self.behaviour, self.trouble = None, f"{type(e).__name__}: {e}"[:300]
        left = max(5, seconds - (clock()-started))
        self.reset, self.reset_text = self.explorer.resets_all(), None
        if self.reset:
            prover = self.behaviour.prover if self.behaviour else Prover(circuit)
            small = dict(self.reset, values=prover.settling(self.reset))
            try:
                if small["values"]:
                    self.reset, self.reset_text = small, lean_reset(prover, small, self.explorer.reset_said(small))
            except (Limit, Unsupported, RecursionError, MemoryError):
                pass
        if max((r["width"] for r in circuit.info["registers"]), default=0) > 1 << 14:
            exact = 0       # The exact method carries whole memories along.
        self.exact = [r for r in self.explorer.discover(exact, left*.6) if not self.known(r)]
        asserted = {f.text for f in self.behaviour.invariant} if self.behaviour else set()
        self.goals, self.open = self.explorer.goals(left*.4, asserted)
        self.searcher, self.failures, self.depth = None, [], 0
        if self.open:
            prover = self.behaviour.prover if self.behaviour else Prover(circuit)
            try:
                self.searcher, self.failures, self.depth = falsify(circuit, prover, self.explorer.starts, set(self.open),
                                                                   seconds*min(1.2, .5 + len(self.open)/40))
            except (Limit, Unsupported, RecursionError, MemoryError) as e:
                self.trouble = self.trouble or f"counterexample search: {type(e).__name__}: {e}"[:300]
            failed = {r.name for r, _ in self.failures}
            self.open = [x for x in self.open if x not in failed]

    def known(self, r):
        """Whether the behaviour already implies a reachable set."""
        b = self.behaviour
        if not b or not b.invariant or b.first > 1 or r["kind"] == "start" and tuple(sorted(r["start"])) != tuple(sorted(b.start)):
            return False
        if r["kind"] == "initial" and b.start:
            return False
        try:
            return follows(b.prover, b.invariant, self.explorer.predicate(r["group"], r["values"]))
        except Limit:
            return False

    def keep(self, names, rows):
        """Forget what Lean has not finished. Returns the rows of the claims that stay."""
        names, b = set(names), self.behaviour
        ready = {id(x) for claim, x in self.claims.items() if names.issuperset(self.theorems.get(claim, [claim]))}
        before = self.assertions()
        if b:
            stay, start = [], 0
            for size in b.stages:       # A stage counts as a whole, because its facts carry each other.
                facts = [f for group in b.parts[start:start+size] for f in group]
                start += size
                if not all(id(f) in ready for f in facts):
                    break
                stay += facts
            lost = {id(f) for f in b.invariant} - {id(f) for f in stay}
            ready -= lost
            b.invariant, b.relations = stay, [f for f in b.relations if id(f) in ready]
            b.queues = [q for q in b.queues if id(q) in ready]
            if not b.invariant and not b.links:
                self.behaviour = None
        if id(self.reset) not in ready:
            self.reset = None
        self.exact, self.goals = ([r for r in x if id(r) in ready] for x in (self.exact, self.goals))
        self.failures = [(r, proof if id(r) in ready else None) for r, proof in self.failures]
        self.open += [x for x in before if x not in self.assertions()]
        return [row for row in rows if id(self.claims[row["claim"]]) in ready]

    def __bool__(self):
        return bool(self.behaviour or self.reset or self.exact or self.goals or self.failures)

    def assertions(self):
        """Names of the proved assertions of the source."""
        named = {x["output"] for x in self.c.info["checks"] if x["flavor"] == "assert"}
        mine = [f.text for f in self.behaviour.invariant if f.text in named] if self.behaviour else []
        return mine + [r["name"] for r in self.goals]


def document(found):
    """A Lean file with the model and all claims, the theorem names, and a row for each claim."""
    c, explorer = found.c, found.explorer
    # Lean keeps less in memory if it checks one theorem after the other.
    head = ["import Verilog2Lean.Sweep\nimport Verilog2Lean.Queue\nimport Verilog2Lean.Play\n" + c.emit(), "set_option Elab.async false", "namespace Generated"]
    names, rows, links, b = ["compiled_trace"], [], None, found.behaviour
    found.claims, found.theorems = {}, {}       # What each claim is about, and its theorems if they have other names.
    if b:
        (core, links), mine, rows = lean(b, found.proofs)
        head += ["section", "set_option maxRecDepth 1000000", "open Verilog2Lean.Induct Verilog2Lean.Refute", core, "end"]
        names += mine
        found.claims = {row["claim"]: x for row, x in zip(rows, [*b.invariant, *b.relations, *b.queues], strict=True)}
        named = set(found.assertions())
        for row in rows:
            row["assertion"] = row["fact"] if row["fact"] in named else None
            if row["assertion"]:
                row["kind"] = "assertion"
    def readable(pairs):
        label = {**{i: x["name"] for i, x in explorer.inputs.items()},
                 **{x["id"]: x["name"] for x in c.info["events"]}}
        return " and ".join(f"{label.get(i, i)} = {v}" for i, v in pairs)
    if found.reset and found.reset_text:
        text, mine = found.reset_text
        head += ["section", "set_option maxRecDepth 1000000", "open Verilog2Lean.Induct Verilog2Lean.Refute", text, "end"]
        names += mine
        found.claims[mine[-1]] = found.reset
        rows.append(dict(claim=mine[-1], fact=explorer.reset_said(found.reset), assertion=None, kind="reset",
                         premise=readable(found.reset["start"]) + " at any sample"))
    results = ([found.reset] if found.reset and not found.reset_text else []) + found.exact + found.goals
    if results:
        head += ["section", "open Verilog2Lean.Sweep",
                 "def marks (ids : List Nat) : Trie Unit := ids.foldl (fun t i => t.put i ()) .empty"]
    for k, r in enumerate(results, 1):
        text, mine, said = (explorer.reset_certificate if r["kind"] == "reset" else explorer.certificate)(k, r)
        head.append(text)
        names += mine
        found.claims[f"claim_{k}"], found.theorems[f"claim_{k}"] = r, mine
        rows.append(dict(claim=f"claim_{k}", fact=said, assertion=r.get("name"),
                         premise="any state, from 1 sample later on" if r["kind"] == "start" and not r["start"] else
                         readable(r["start"]) + " at the first sample" if r["kind"] == "start" else
                         readable(r["start"]) + " at any sample" if r["kind"] == "reset" else
                         "the fact holds initially, as the declared initial values do" if r["kind"] == "initial" else "none",
                         kind="reset" if r["kind"] == "reset" else "assertion" if r.get("name") else "invariant"))
    if results:
        head.append("end")
    checked = [(r, proof) for r, proof in found.failures if proof]
    if checked:
        head += ["section", "set_option maxRecDepth 1000000", "open Verilog2Lean.Induct Verilog2Lean.Refute Verilog2Lean.Witness"]
        for k, (r, proof) in enumerate(checked, 1):
            text, mine = lean_failure(found.searcher, r, proof, k)
            head.append(text)
            names += mine
            found.claims[mine[-1]] = r
            rows.append(dict(claim=mine[-1], fact=f"{r.name} fails in sample {r.last} of a run", assertion=r.name, kind="failure",
                             premise="none: the run is in the report"))
        head.append("end")
    if links and b.groups:      # Last, because these can take the longest.
        head += ["section", "set_option maxRecDepth 1000000", "open Verilog2Lean.Induct Verilog2Lean.Refute", links, "end"]
    return "\n".join(head + ["end Generated"]) + "\n", names, rows


AUDIT = re.compile(r"^#print axioms (\w+)$", re.MULTILINE)


def shown(path, env, seconds):
    """The output of Lean, and its exit code or None if the time was up. A terminal gets each message at once."""
    ours, theirs = pty.openpty()
    p = subprocess.Popen(["lean", "-DwarningAsError=true", "-s", "64000", str(path)], env=env, stdin=subprocess.DEVNULL,
                         stdout=theirs, stderr=theirs)
    os.close(theirs)
    out, deadline, late = [], time.monotonic() + seconds, False
    try:
        while not late:
            if select.select([ours], [], [], max(0, min(1, deadline-time.monotonic())))[0]:
                try:
                    data = os.read(ours, 1 << 16)
                except OSError:     # Linux says so when the other end is closed.
                    break
                if not data:
                    break
                out.append(data)
            late = time.monotonic() > deadline
    finally:
        if late:
            p.kill()
        code = p.wait()
        os.close(ours)
    return b"".join(out).decode(errors="replace").replace("\r\n", "\n"), None if late else code


def verify(path, text, expected, env, seconds):
    """Check a document with Lean, and keep what it finishes within its time and memory.

    Returns the names of the checked theorems, further axioms, whether that is all, and Lean's output.
    If something is missing, the file at `path` ends after the last checked theorem. No names
    at all mean that Lean rejected something."""
    path.write_text(text)
    log, code = shown(path, env, seconds)
    names, extra = audit_names(log)
    order = [m[1] for m in AUDIT.finditer(text)]
    if code == 0 and not extra and names == order and sorted(names) == sorted(expected):
        return names, [], True, log
    error = re.search(r": error:.*", log)
    # Only a lack of time, memory or stack ends a file early. After any other error nothing counts.
    if error and re.search(r"memory|resource", error[0]):
        names, extra = audit_names(log[:error.start()])
    elif error or code is not None and code >= 0:
        return [], extra, False, log
    if extra or not names or names != order[:len(names)]:
        return [], extra, False, log
    part, scopes = text[:next(m.end() for m in AUDIT.finditer(text) if m[1] == names[-1])], []
    for line in part.splitlines():
        if line == "section" or line.startswith("namespace "):
            scopes.append(line)
        elif re.fullmatch(r"end( \w+)?", line):
            scopes.pop()
    path.write_text("\n".join([part, *(x.replace("section", "end").replace("namespace", "end") for x in scopes[::-1])]) + "\n")
    return names, [], False, log


def read(c, proof):
    """Names of the inputs that a failure depends on, as far as the proof shows."""
    names = {r["id"]: r["name"] for r in c.info["inputs"]}
    return sorted({names[i] for row in proof[1] for _, i, _ in row if i in names}) if proof else None


def check(model, dest, timeout=900):
    if dest.resolve() == model.resolve() or dest.suffix != ".lean" or model.suffix != ".lean":
        raise Unsupported("choose separate .lean model and proof paths")
    dest.parent.mkdir(parents=True, exist_ok=True)
    report = dest.with_suffix(".json")
    result = dict(status="unresolved")
    report.write_text(json.dumps(result) + "\n")
    started = time.monotonic()
    c, meta = rebuild(model)
    found = Findings(c)
    if not found:
        result.update(status="nothing found", unproved_assertions=found.open)
        report.write_text(json.dumps(result, indent=2) + "\n")
        raise Unsupported("no fact or assertion within the search limits")
    text, expected, rows = document(found)
    searched = time.monotonic() - started
    names, extra, whole, log = verify(dest, text, expected, environment(), timeout)
    dest.with_suffix(".log").write_text(log)
    every = len(rows)
    if names and not whole:
        rows = found.keep(names, rows)
    ok = bool(names) and bool(rows)
    def told_failure(n):
        run, proof = found.failures[n]
        trace = dict(told(found.searcher.sim, run), checked=bool(proof) and ok, reads=read(c, proof))
        bench = dest.with_name(f"{dest.stem}_failure_{n+1}.sv")
        return dict(trace, simulator=replayed(c, meta, trace, bench), test_bench=str(bench))
    result.update(status="checked" if ok else "unresolved", claims=rows, unproved_assertions=found.open,
                  failures=[told_failure(n) for n in range(len(found.failures))],
                  open_assertions_hold_for=found.depth,
                  search_trouble=found.trouble, claims_left_out=every-len(rows),
                  unexpected_axioms=extra, model_sha256=meta["lean_sha256"], proof_sha256=digest(dest.read_bytes()),
                  search_seconds=round(searched, 3), lean_seconds=round(time.monotonic()-started-searched, 3),
                  peak_child_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    report.write_text(json.dumps(result, indent=2) + "\n")
    if not ok:
        raise Unsupported(f"Lean {'rejected the certificates' if ': error' in log else 'finished no claim within its limits'}, see {dest.with_suffix('.log')}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("model", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=900)
    args = parser.parse_args()
    try:
        result = check(args.model, args.out, args.timeout)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        parser.exit(1, f"Invariant search failed: {e}\n")
    premise = None
    for row in sorted((r for r in result["claims"] if r["kind"] != "failure"), key=lambda r: r["kind"] == "reset"):
        if row["premise"] != premise:
            premise = row["premise"]
            print(f"Premise: {premise}")
        print(f"  {row['claim']}: " + (f"assertion {row['assertion']}" if row["assertion"] else row["fact"]))
    if result["claims_left_out"]:
        print(f"Lean reached its limit. {result['claims_left_out']} further facts are not checked and not in the file. --timeout SECONDS gives it more time.")
    for x in result["failures"]:
        note = "Lean checked the run" if x["checked"] else "Lean did not check the run"
        print(f"FALSE: {x['assertion']} ({x['source']}) fails in sample {x['failing_sample']} of a run in the report. "
              f"{note}. Icarus Verilog on the source: {x['simulator']['status']}.")
    for name in result["unproved_assertions"]:
        deep = result["open_assertions_hold_for"]
        print(f"open: {name}" + (f" (no failure within {deep} samples)" if deep else ""))


if __name__ == "__main__":
    main()

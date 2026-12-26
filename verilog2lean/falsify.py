"""Look for runs on which an assertion of the source fails.

A run starts with a reset, and from the declared initial values if there are
any. All assumptions of the source hold in all its samples. Random runs come
first, then a solver looks for runs of growing length. Lean's kernel can check
each run (Verilog2Lean/Play.lean), so neither search needs trust."""
import random

from .clock import clock
from .expr import Unsupported
from .mine import Fact, const, eq, no, wire
from .refute import Limit

DEPTHS = (1, 2, 3, 4, 5, 6, 8, 10, 13, 16, 20, 25, 32)
SIZE = 250000       # Most gates in one solver call.
LONG = 150000       # Most gates, over all samples, that the kernel should evaluate for one run.


class Run:
    """A failing run: the views of all its samples, up to the failure."""
    def __init__(self, goal, name, views):
        self.goal, self.name, self.views = goal, name, views

    @property
    def last(self):
        return len(self.views) - 1


class Falsifier:
    def __init__(self, prover, start, initial):
        self.p, self.sim = prover, prover.sim
        self.start, self.initial = tuple(start), initial or None
        self.first = 1 if start else 0
        # Unlike a proof, a counterexample has to meet every assumption.
        self.assumed = [wire(1, i) for i in sorted(self.sim.assumed)]
        self.base, self.tries, self.watched = [], 0, {}
        self.begin = [wire(1, i) if v else no(wire(1, i)) for i, v in self.start]

    def simulated(self, goals, seconds, seed=5):
        """Failures on random runs, the shortest for each goal."""
        out, deadline, place = {}, clock() + seconds, self.sim.place
        while len(out) < len(goals) and clock() < deadline:
            runs = self.sim.runs(self.start, self.initial, count=8, length=60, seed=seed)
            seed += 1
            if not runs:
                break
            for r in runs:
                for i in goals:
                    limit = len(out[i]) if i in out else len(r)+1
                    for k in range(self.first, min(len(r), limit-1)):
                        if not r[k][place[i]]:
                            out[i] = r[:k+1]
                            break
        return out

    def goal(self, i):
        """An assertion, or another claim by its number."""
        return self.watched[i][0] if i in self.watched else wire(1, i)

    def holds(self, i, view):
        return self.watched[i][1](view) if i in self.watched else view[self.sim.place[i]]

    def visits(self, states, seconds):
        """Runs that end in the given states. Each is a list of (register, width, value)."""
        self.watched = {}
        for n, state in enumerate(states, 1):
            term = None
            for i, w, v in state:
                t = no(eq(wire(w, i), const(w, v)))
                term = t if term is None else ("bin", 1, "or", term, t)
            at = [(self.sim.place[i], v) for i, _, v in state]
            self.watched[-n] = term, lambda view, at=at: any(view[k] != v for k, v in at)
        try:
            return list({id(r): r for r in self.solved(list(self.watched), seconds)[0].values()}.values())
        finally:
            self.watched = {}

    def together(self, goals):
        """Assertions in groups that read much the same logic. One question about all would be too large for some designs."""
        rows = []
        for i in goals:
            parts = self.p.cone([(2, self.goal(i))], 3)
            rows.append((frozenset((k, x) for k, q in enumerate(parts) for x in (*q["gates"], *q["next"])), i))
        rows.sort(key=lambda r: (len(r[0]), r[1]))
        groups = []
        for own, i in rows:
            best = max(groups, key=lambda g: len(g[0] & own), default=None)
            if best is not None and 2*len(best[0] & own) >= max(len(own), len(best[0])):
                best[0] |= own
                best[1].append(i)
            else:
                groups.append([set(own), [i]])
        return [g for _, g in groups]

    def solved(self, goals, seconds):
        """Failures that the solver finds, with the depth that it searched completely for all others."""
        out, deadline, rng, depth = {}, clock() + seconds, random.Random(3), []
        if self.p.cone([(4, self.goal(i)) for i in goals], 5, SIZE//8) is not None:
            groups = [list(goals)]
        else:
            groups = self.together(goals)
        todo = [(0, n, g) for n, g in enumerate(groups)]        # Steps of DEPTHS that are done, and the assertions.
        while todo:
            step, n, left = min(todo)
            todo.remove((step, n, left))
            done = DEPTHS[step-1] if step else 0
            if step == len(DEPTHS) or clock() > deadline:
                depth.append(done)
                continue
            try:
                left = self.depth(left, done, DEPTHS[step], out, min(deadline, clock() + max(2, (deadline-clock())/2)), rng)
                if left:
                    todo.append((step+1, n, left))
            except Limit:
                left = [i for i in left if i not in out]
                if len(left) > 1 and clock() < deadline:
                    n = max([n, *(x[1] for x in todo)])
                    todo += [(step, n+1, left[::2]), (step, n+2, left[1::2])]
                elif left:
                    depth.append(done)
        return out, min(depth, default=0)

    def depth(self, left, done, k, out, deadline, rng):
        """Look for failures of some assertions in the samples from `done` up to k. Returns those without any."""
        frames = list(range(max(self.first, done), k))
        if not frames:
            return left
        goals, extra = [((i, f), f, self.goal(i)) for i in left for f in frames], set()
        near = [(f, t) for f, _, t in self.p.around([(f, t) for _, f, t in goals], k)]
        while left:
            # Assumptions about other parts of the design come in only if a run breaks them.
            chosen = [*near, *sorted(extra)]
            if self.p.cone([(f, t) for _, f, t in goals] + chosen, k, SIZE) is None:
                raise Limit("too large")
            a = goals + [(("assume", f, t[2]), f, t) for f, t in chosen] + [(("begin", n), 0, t) for n, t in enumerate(self.begin)]
            if self.initial:
                parts = self.p.cone([(f, t) for _, f, t in a], k)
                a += [(("begin", w, i), 0, eq(wire(w, i), const(w, self.initial[i]))) for i, w in parts[0]["free"] if i in self.initial]
            clauses, variables, table, lits = self.p.encode(a, k)
            fixed, more = [l for key, l in lits.items() if type(key[0]) is str], set()
            while left:
                if clock() > deadline:
                    raise Limit("no time")
                model = self.p.ask(clauses, variables, fixed, [lits[i, f] ^ 1 for i in left for f in frames], max(1, deadline-clock()))
                if model is None:
                    return left
                views, broken = self.follow(table, model, k, rng)
                found = {}
                for i in left:
                    for f in range(self.first, len(views)):
                        if not self.holds(i, views[f]):
                            found[i] = views[:f+1]
                            break
                out.update(found)
                left = [i for i in left if i not in found]
                if not found:
                    more = {(f, t) for t in broken for f in range(k)} - {*near} - extra
                    if not more:
                        raise Limit("a counterexample of the solver does not replay")
                    break
            extra |= more
        return left

    def follow(self, table, model, k, rng):
        """Run the simulator on the inputs of a solver model, up to a sample that breaks assumptions. Returns those too.
        What the solver leaves open is as in a random run that breaks none."""
        while len(self.base) < k and self.tries < 6:
            runs = self.sim.runs(self.start, self.initial, count=6, length=max(DEPTHS), seed=97+self.tries)
            self.base = max([self.base, *runs], key=len)
            self.tries += 1
        base = [*self.base[:k], *[None]*(k-len(self.base))]
        state, _ = self.p.sample(table, model, k, 0, rng, base[0])
        if self.initial:
            state = tuple(self.initial.get(i, v) for (i, _), v in zip(self.sim.registers, state))
        out = []
        for f in range(k):
            _, u = self.p.sample(table, model, k, f, rng, base[f])
            if f == 0:
                u = tuple(dict(self.start).get(i, v) for (i, _), v in zip(self.sim.inputs, u))
            view, state = self.sim.cycle(state, u)
            broken = [t for t in self.assumed if not view[self.sim.place[t[2]]]]
            if broken:
                return out, broken
            out.append(view)
        return out, []

    def search(self, names, seconds):
        """Failing runs for the assertions given as {number: name}, and the depth without any other."""
        found = self.simulated(list(names), seconds*.25)
        more, depth = self.solved([i for i in names if i not in found], seconds*.75)
        found.update(more)
        return [Run(i, names[i], views) for i, views in sorted(found.items())], depth

    def taking_part(self, run):
        """The gates, registers and outputs that the assertion and the assumptions depend on."""
        p, banks = self.p, dict(gates=set(), next=set(), outputs=set())
        todo = [run.goal, *(t[2] for t in self.assumed), *(i for i, _ in self.start)]
        while todo:
            i = todo.pop()
            for bank, table in (("gates", p.gates), ("next", p.next), ("outputs", p.outputs)):
                if i in table and i not in banks[bank]:
                    banks[bank].add(i)
                    todo += [j for _, j in p.info(i, bank)[0]]
        return [[i for i in getattr(p, bank) if i in banks[bank]] for bank in ("gates", "next", "outputs")]

    def proof(self, run, seconds=30):
        """Rows for the state and the inputs, the terms of the start, and what Lean needs to replay the run."""
        k, goal = run.last+1, wire(1, run.goal)
        always = [(f, t) for f in range(k) for t in self.assumed]
        parts = self.p.cone([(run.last, goal)] + always + [(0, t) for t in self.begin], k)
        inputs, place = {i for i, _ in self.sim.inputs}, self.sim.place
        state = [(w, i, run.views[0][place[i]]) for i, w in parts[0]["free"] if i not in inputs]
        rows = [[(w, i, run.views[f][place[i]]) for i, w in p["free"] if i in inputs] for f, p in enumerate(parts)]
        start = self.begin + [eq(wire(w, i), const(w, self.initial[i])) for w, i, _ in state if self.initial and i in self.initial]
        needed = self.taking_part(run)
        if k*sum(map(len, needed)) > LONG:
            raise Unsupported("the replay of the run is too long")
        return state, rows, start, needed


def named(circuit):
    """Names of the assertions by the number of their output."""
    asserted = {x["output"] for x in circuit.info["checks"] if x["flavor"] == "assert"}
    return {r["id"]: r["name"] for r in circuit.info["outputs"] if r["name"] in asserted}


def told(sim, run):
    """A run in the words of the source: the inputs and registers of each sample."""
    info = sim.c.info
    show = lambda v: v if v < 1 << 53 else hex(v)
    pick = lambda view, banks: {r["name"]: show(view[sim.place[r["id"]]]) for k in banks for r in info[k]}
    return dict(assertion=run.name, failing_sample=run.last,
                source=next((x.get("src") for x in info["checks"] if x["output"] == run.name), None),
                samples=[dict(inputs=pick(v, ("inputs", "events")), registers=pick(v, ("registers",)),
                              **({"unspecified_values": pick(v, ("choices",))} if info["choices"] else {})) for v in run.views])


def lean(falsifier, run, proof, n, name="failure"):
    """Lean text for one counterexample, with the names of its theorems."""
    from .induct import comment, listed, term
    from .expr import numeral
    state, rows, start, needed = proof
    mine, p = f"{name}_{n}", falsifier.p
    lo, top = min([*p.gates, *p.outputs]), min(p.outputs)
    row = lambda x: f"⟨{x[0]}, {x[1]}, {numeral(x[2])}⟩"
    out = [comment(f"{run.name} fails in sample {run.last}"), f"def {mine} : Run where", f"  state := {listed(map(row, state))}",
           f"  inputs := {listed(listed(map(row, r)) for r in rows)}",
           f"def {mine}_always : List (Expr 1) := {listed(map(term, falsifier.assumed))}",
           f"def {mine}_start : List (Expr 1) := {listed(map(term, start))}",
           f"def {mine}_parts : Parts := ⟨{', '.join(map(str, needed))}⟩",
           *([f"theorem {name}_shape : shaped design {lo} {top} = true := by decide +kernel"] if n == 1 else []),
           f"theorem {mine}_replayed : {mine}.replay design {mine}_parts {mine}_always {mine}_start {term(wire(1, run.goal))} = true := by",
           f"  decide +kernel",
           f"theorem {mine}_fails : Fails design {mine}_always {mine}_start {term(wire(1, run.goal))} {run.last} :=",
           f"  Run.replayed {name}_shape {mine}_replayed"]
    names = [f"{name}_shape"]*(n == 1) + [f"{mine}_replayed", f"{mine}_fails"]
    return "\n".join(out + [f"#print axioms {x}" for x in names]) + "\n", names


def falsify(circuit, prover, starts, names, seconds, certify=True):
    """Failing runs for some of the named assertions, as (searcher, runs with proofs, depth)."""
    from .induct import beginnings, initial_values
    # An assertion with a trigger that the model lacks is claimed for all samples, which the source does not say.
    strict = {x["output"] for x in circuit.info["checks"] if x.get("trigger_not_modeled")}
    ids = {i: x for i, x in named(circuit).items() if x in names and x not in strict}
    begin = [b for b in beginnings(circuit, starts, prover.next) if b[0]]
    searcher = Falsifier(prover, begin[0][0] if begin else (), initial_values(circuit))
    if circuit.bindings["next"] and not searcher.start and not searcher.initial:
        # Any state is possible at first. A failure from an odd one says little.
        return searcher, [], 0
    runs, depth = searcher.search(ids, seconds*.6)
    out, stop = [], clock() + seconds*.4
    for r in runs:
        proof = None
        try:
            if certify and clock() < stop:
                proof = searcher.proof(r)
        except (Limit, Unsupported, RecursionError):
            pass
        out.append((r, proof))
    return searcher, out, depth

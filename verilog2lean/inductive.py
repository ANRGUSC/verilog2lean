"""Find the largest set of guesses that every cycle preserves, piece by piece.

All guesses are assumed in one cycle, and the solver looks for a guess that fails in the
next. Such a guess is dropped, and the search repeats until nothing fails. One question
about the whole circuit would be too large for big designs. So facts about related registers
form a group, and a question about a group holds only the logic behind its registers and the
facts about the registers that this logic reads. A group that is too hard loses only its own
facts. The union of two sets that are each preserved is preserved too, so no result is lost."""
from collections import deque
import time

from .mine import ASSERTED
from .refute import Limit

GATES = 9000        # About the most logic behind one group.
SIZE = 64           # Most facts of one group.


class Group:
    """Facts that are checked together, with the facts that they may use."""
    __slots__ = ("facts", "given", "system", "judges", "weight", "seconds")

    def __init__(self, facts, weight):
        self.facts, self.weight = facts, weight
        self.given = self.system = self.judges = None
        self.seconds = 0


class Engine:
    def __init__(self, prover, rng):
        self.p, self.rng = prover, rng
        self.registers = {i for i, _ in prover.sim.registers}
        self.logic, self.states = {}, {}

    # What a fact depends on

    def behind(self, term):
        """The gates behind a term in its own sample, and the registers and inputs that they read."""
        p = self.p
        gates, leaves, todo = set(), set(), [x[2] for x in p.reading(term)]
        while todo:
            i = todo.pop()
            if i in gates or i in leaves:
                continue
            bank = "gates" if i in p.gates else "outputs" if i in p.outputs else None
            if bank is None:
                leaves.add(i)
                continue
            gates.add(i)
            todo += [j for _, j in p.info(i, bank)[0]]
        return gates, leaves

    def before(self, i):
        """The gates and leaves behind the next value of a register."""
        if i not in self.logic:
            self.logic[i] = self.behind(self.p.next[i])
        return self.logic[i]

    def state(self, f):
        """The registers that a fact speaks about, and the gates between."""
        if id(f) not in self.states:
            gates, leaves = self.behind(f.term)
            self.states[id(f)] = (f, frozenset(leaves & self.registers), gates)
        return self.states[id(f)][1:]

    def cost(self, gates):
        p = self.p
        return sum(p.info(i, "gates" if i in p.gates else "outputs")[1] for i in gates)

    def grouped(self, facts):
        """Split facts into groups with shared logic."""
        rows = []
        for f in facts:
            regs, own = self.state(f)
            gates = set(own)
            for i in regs:
                gates |= self.before(i)[0]
            rows.append((min(regs, default=0), len(regs), f, frozenset(gates)))
        rows.sort(key=lambda x: x[:2])
        groups = []
        for _, _, f, gates in rows:
            best, cost = None, self.cost(gates)
            for g in groups[-40:]:
                if len(g[0]) < SIZE:
                    more = self.cost(gates - g[1])
                    if g[2] + more <= max(GATES, g[2]) and more <= cost*.7 + 200 and (best is None or more < best[0]):
                        best = (more, g)
            if best:
                g = best[1]
                g[0].append(f)
                g[1] |= gates
                g[2] += best[0]
            else:
                groups.append([[f], set(gates), cost])
        return [Group(g[0], g[2]) for g in groups]

    def related(self, facts, pool):
        """The facts of the pool about registers that the next values of the facts depend on."""
        near = set()
        for f in facts:
            regs, _ = self.state(f)
            near |= regs
            for i in regs:
                near |= self.before(i)[1] & self.registers
        first = [f for f in pool if self.state(f)[0] & near]
        for f in first:
            if len(near) < 400:
                near |= self.state(f)[0]
        light = lambda f: not self.state(f)[1] or f.rank == ASSERTED or self.cost(self.state(f)[1]) < GATES//4
        return [f for f in pool if self.state(f)[0] <= near and light(f) or not self.state(f)[0]]

    # The step

    def preserved(self, facts, deadline, given=()):
        """The largest part of the facts that a step preserves, as far as time allows.
        Facts in `given` are known to hold in every cycle."""
        live, groups = {id(f): f for f in facts}, self.grouped(facts)
        known = {id(f) for f in given}
        users = {}
        def prepare(g):
            g.given = self.related(g.facts, [*given, *(f for f in facts if id(f) in live)])
            for f in g.given:
                users.setdefault(id(f), set()).add(g)
        dirty = deque(sorted(groups, key=lambda g: g.weight))
        waiting = set(dirty)
        def drop(bad, group):
            for i in bad:
                if live.pop(i, None) is not None:
                    for g in users.get(i, ()):
                        if g is not group and g not in waiting:
                            waiting.add(g)
                            dirty.append(g)
        while dirty:
            g = dirty.popleft()
            waiting.discard(g)
            g.facts = [f for f in g.facts if id(f) in live]
            if not g.facts:
                continue
            left = deadline - time.monotonic()
            if left < -3 or left < 0 and g.system is None:
                drop([id(f) for f in g.facts], g)
                continue
            try:
                if g.given is None:
                    prepare(g)
                self.settle(g, live, known, drop, max(1, min(15, left/2)))
            except Limit:
                asserted = [f for f in g.facts if f.rank == ASSERTED]
                if len(g.facts) == 1 or left < 1:
                    drop([id(f) for f in g.facts], g)
                    continue
                if asserted and len(asserted) < len(g.facts):
                    parts = [asserted, [f for f in g.facts if f.rank != ASSERTED]]
                else:
                    parts = [g.facts[::2], g.facts[1::2]]
                for part in parts:
                    h = Group(part, g.weight)
                    waiting.add(h)
                    dirty.append(h)
                g.facts = []
        return [f for f in facts if id(f) in live]

    def settle(self, g, live, known, drop, seconds):
        """Drop facts of one group until the step preserves the rest."""
        p = self.p
        if g.system is None:
            a = [(("given", id(f)), 0, f.term) for f in g.given] + [(("goal", id(f)), 1, f.term) for f in g.facts]
            a += [(("assume", f, n), f, t) for f in (0, 1) for n, t in enumerate(p.assumed)]
            g.system = p.encode(a, 2)
        clauses, top, table, lits = g.system
        fixed = [l for key, l in lits.items() if key[0] == "assume"]
        while g.facts:
            goals = [f for f in g.facts if id(f) in live]
            units = [lits["given", id(f)] for f in g.given if id(f) in live or id(f) in known]
            began = time.monotonic()
            model = p.ask(clauses, top, fixed + units, [lits["goal", id(f)] ^ 1 for f in goals], seconds)
            g.seconds = time.monotonic() - began
            if model is None:
                break
            bad = {id(f) for f in goals if not p.true(model, lits["goal", id(f)])}
            bad |= self.replay(g, live, known, table, model)
            drop(bad, g)
            g.facts = [f for f in goals if id(f) not in bad]

    def replay(self, g, live, known, table, model):
        """Follow a counterexample and variants of it in the simulator, which often refutes more guesses."""
        p, bad, tried, deadline = self.p, set(), 0, time.monotonic() + max(.02, min(.3, 2*g.seconds))
        if g.judges is None:
            g.judges = p.judge(g.given), p.judge(g.facts)
        before, after = g.judges
        for n, (state, u, w) in enumerate(p.variants(table, model, 2, self.rng, 120)):
            if n % 8 == 7 and time.monotonic() > deadline:
                break
            view, following = p.sim.cycle(state, u)
            if not p.assumptions(view) or any(id(f) in live or id(f) in known for f in before.one(view)):
                continue
            view, _ = p.sim.cycle(following, w)
            if p.assumptions(view):
                bad |= {id(f) for f in after.one(view)}
        return bad & {id(f) for f in g.facts}

    # The beginning

    def entered(self, facts, option, deadline):
        """The facts that hold in the first sample that they are claimed for."""
        p, k, out = self.p, option.first+1, []
        todo = deque(self.grouped(facts))
        while todo:
            g = todo.popleft()
            left = deadline - time.monotonic()
            if left < 0:
                break
            begin = p.opening(option.start, option.initial, g.facts, 1, option.hold)
            a = [(id(f), k-1, f.term) for f in g.facts] + [(("begin", n), f, t) for n, (f, t) in enumerate(begin)]
            a += [(("assume", f, n), f, t) for f in range(k) for n, t in enumerate(p.assumed)]
            try:
                clauses, top, table, lits = p.encode(a, k)
                fixed = [l for key, l in lits.items() if type(key) is tuple]
                goals, judge = g.facts, p.judge(g.facts)
                while goals:
                    model = p.ask(clauses, top, fixed, [lits[id(f)] ^ 1 for f in goals], max(1, min(10, left/2)))
                    if model is None:
                        break
                    bad = {id(f) for f in goals if not p.true(model, lits[id(f)])}
                    bad |= self.enter(judge, table, model, k, option)
                    goals = [f for f in goals if id(f) not in bad]
                out += goals
            except Limit:
                if len(g.facts) > 1:
                    todo += [Group(g.facts[::2], g.weight), Group(g.facts[1::2], g.weight)]
        kept = {id(f) for f in out}
        return [f for f in facts if id(f) in kept]

    def enter(self, judge, table, model, k, option):
        """Follow a counterexample and variants of it from the beginning."""
        p, bad, fixed = self.p, set(), dict(option.start)
        for state, u, w in p.variants(table, model, k, self.rng, 60):
            if option.initial is not None:
                state = tuple(option.initial.get(i, v) for (i, _), v in zip(p.sim.registers, state))
            for f in range(k):
                if f > 1:
                    _, u = p.sample(table, model, k, f, self.rng)
                elif f:
                    u = w
                if f < option.hold:
                    u = tuple(fixed.get(i, v) for (i, _), v in zip(p.sim.inputs, u))
                view, state = p.sim.cycle(state, u)
                if not p.assumptions(view):
                    break
            else:
                bad |= {id(f) for f in judge.one(view)}
        return bad

    # Facts about one or two samples

    def reached(self, f):
        """Wires of a window of two samples behind a fact, and the weight of its logic."""
        parts = self.p.cone([(None if f.step else 0, f.term)], 2)
        wires, state = {}, set()
        for k, part in enumerate(parts):
            for bank in ("gates", "outputs", "next"):
                for i in part[bank]:
                    wires[k, bank, i] = self.p.info(i, bank)[1]
            state |= {(k, i) for i, _ in part["free"] if i in self.registers}
        state |= {(1, i) for i in parts[0]["next"]}
        return wires, state

    def together(self, facts, size=48):
        """Groups of facts with shared logic, the light ones first, each with the registers that it reads."""
        rows = []
        for f in facts:
            wires, state = self.reached(f)
            rows.append((sum(wires.values()) + self.p.heft(f.term), len(rows), f, wires, state))
        rows.sort(key=lambda x: x[:2])
        groups = []
        for cost, _, f, wires, state in rows:
            g = groups[-1] if groups else None
            more = cost if g is None else cost - sum(v for k, v in wires.items() if k in g[1])
            if g is None or len(g[0]) >= size or g[3] and g[3] + more > GATES//2:
                g = [[], {}, set(), 0]
                groups.append(g)
                more = cost
            g[0].append(f)
            g[1].update(wires)
            g[2] |= state
            g[3] += more
        return [(facts, state) for facts, _, state, _ in groups]

    def useful(self, state, invariant):
        """The invariants about registers of a window, as (sample, fact)."""
        return [(k, f) for k in (0, 1) for f in invariant if self.state(f)[0] and all((k, i) in state for i in self.state(f)[0])]

    def follow(self, facts, invariant, deadline):
        """The facts about one or two samples that follow from the invariant, as far as time allows."""
        p, out, todo = self.p, [], deque(self.together(facts))
        while todo:
            goals, state = todo.popleft()
            left = deadline - time.monotonic()
            if left < .3:
                break
            given = self.useful(state, invariant)
            seconds = max(1, min(10, 2*left/(len(todo)+1)))
            try:
                a = [(id(f), None if f.step else 0, f.term) for f in goals] + [(("given", k, id(f)), k, f.term) for k, f in given]
                a += [(("assume", f, n), f, t) for f in (0, 1) for n, t in enumerate(p.assumed)]
                clauses, top, table, lits = p.encode(a, 2)
                fixed = [l for key, l in lits.items() if type(key) is tuple]
                judge, premise = p.judge(goals), p.judge([f for _, f in given])
                live = goals
                while live:
                    model = p.ask(clauses, top, fixed, [lits[id(f)] ^ 1 for f in live], seconds)
                    if model is None:
                        break
                    bad = {id(f) for f in live if not p.true(model, lits[id(f)])} | self.betray(judge, premise, table, model)
                    live = [f for f in live if id(f) not in bad]
                    if time.monotonic() > deadline:
                        raise Limit
                out += live
            except Limit:
                if len(goals) > 1:
                    n = len(goals)//2
                    todo += [(goals[:n], state), (goals[n:], state)]
        kept = {id(f) for f in out}
        return [f for f in facts if id(f) in kept]

    def betray(self, judge, premise, table, model):
        """Facts that fail on variants of a counterexample."""
        p, bad, deadline = self.p, set(), time.monotonic() + .1
        for state, u, w in p.variants(table, model, 2, self.rng, 60):
            view, following = p.sim.cycle(state, u)
            if not p.assumptions(view) or premise.one(view):
                continue
            bad |= {id(f) for f in judge.one(view)}
            later, _ = p.sim.cycle(following, w)
            if p.assumptions(later) and not premise.one(later):
                bad |= {id(f) for f in judge.two(view, later)}
            if time.monotonic() > deadline:
                break
        return bad

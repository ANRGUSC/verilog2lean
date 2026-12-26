"""Find the values that each register can take, by widening.

Random runs miss rare states, and then guess too few values for a register. Here each register
starts with the values of the runs: a short list, or a range. The solver looks for a step from
values within the lists and ranges to one outside. That value joins, and the search goes on
until no step leaves. What remains is a guess like the others: induct.py proves it again."""
from .clock import clock
from .mine import Fact, WIDE, const, eq, number, ule
from .refute import Limit

LIST = 24           # Most values in a list.
STORED = 1500000    # Most clauses to keep for later questions, about 600 megabytes.
GATES = 6000        # About the most logic behind one group of registers.


def fields(prover, i, width):
    """The parts of a register that the design writes or reads on their own, as (lowest bit, width)."""
    if width < 6:
        return []
    cuts, todo = {0, width}, [(prover.next[i], 0)]
    while todo:     # Where the next value is put together from pieces.
        t, low = todo.pop()
        if t[0] == "mux":
            todo += [(t[3], low), (t[4], low)]
        elif t[0] == "cat":
            cuts.add(low + t[3][1])
            todo += [(t[2], low + t[3][1]), (t[3], low)]
        elif t[0] == "input" and t[2] in prover.gates and len(cuts) < 40:
            todo.append((prover.gates[t[2]], low))
    cuts |= prover.cuts.get(i, set())
    cuts = sorted(c for c in cuts if 0 <= c <= width)
    out = [(a, b-a) for a, b in zip(cuts, cuts[1:])]
    return [(a, w) for a, w in out if 1 < w <= WIDE] if 1 < len(out) <= 24 else []


class Values:
    """The values of one register, or of a part of it, so far."""
    def __init__(self, i, low, w, whole, name, column, constants):
        self.i, self.at, self.w, self.name, self.top = i, low, w, name, (1 << w)-1
        self.term = ("input", w, i) if w == whole else ("slice", w, low, ("input", whole, i))
        seen = {self.of(v) for v in column}
        self.moves, self.live = 0, True
        self.list = seen if len(seen) <= (LIST if w <= 5 else 12) else None
        self.low, self.high = min(seen), max(seen)
        self.marks = sorted({x for c in constants for x in (c-1, c, c+1) if 0 <= x <= self.top} | {(1 << k)-1 for k in range(w+1)})
        self.settle()

    def of(self, v):
        """The part of a value of the whole register."""
        return v >> self.at & self.top

    def bits(self, word):
        return word[self.at:self.at+self.w]

    def settle(self):
        if self.list is not None and len(self.list) > min(LIST, self.top):
            self.list = None
        if self.list is None and self.low == 0 and self.high == self.top:
            self.live = False

    def has(self, v):
        return not self.live or (v in self.list if self.list is not None else self.low <= v <= self.high)

    def add(self, v):
        self.moves += 1
        self.low, self.high = min(self.low, v), max(self.high, v)
        if self.list is not None:
            self.list.add(v)
        elif self.moves > 3:        # Go to a likely bound at once.
            if v == self.high:
                self.high = next(x for x in self.marks if x >= v)
            else:
                self.low = next((x for x in reversed(self.marks) if x <= v), 0)
        if self.moves > 40:
            self.live = False
        self.settle()

    def inside(self, word, new):
        """Clauses: the word has one of the values."""
        if self.list is not None:
            out, picks = [], []
            for v in sorted(self.list):
                s = new()
                picks.append(s)
                out += [(s ^ 1, l ^ (~v >> j & 1)) for j, l in enumerate(word)]
            return out + [tuple(picks)]
        out = []
        for j, l in enumerate(word):
            if not self.high >> j & 1:
                out.append((l ^ 1, *(word[k] ^ 1 for k in range(j+1, self.w) if self.high >> k & 1)))
            if self.low >> j & 1:
                out.append((l, *(word[k] for k in range(j+1, self.w) if not self.low >> k & 1)))
        return out

    def outside(self, word, new):
        """Clauses for variables of which one is true only if the word has another value, and these variables."""
        if self.list is not None:
            s = new()
            return [(s ^ 1, *(l ^ (v >> j & 1) for j, l in enumerate(word))) for v in self.list], [s]
        out, picks = [], []
        for j, l in enumerate(word):
            if not self.high >> j & 1:
                s = new()
                picks.append(s)
                out += [(s ^ 1, l), *((s ^ 1, word[k]) for k in range(j+1, self.w) if self.high >> k & 1)]
            if self.low >> j & 1:
                s = new()
                picks.append(s)
                out += [(s ^ 1, l ^ 1), *((s ^ 1, word[k] ^ 1) for k in range(j+1, self.w) if not self.low >> k & 1)]
        return out, picks

    def facts(self):
        x, out = self.term, []
        if not self.live:
            return out
        if self.list is not None and len(self.list) < self.high - self.low + 1:
            t = None
            for v in sorted(self.list):
                t = eq(x, const(self.w, v)) if t is None else ("bin", 1, "or", t, eq(x, const(self.w, v)))
            said = f"{self.name} = {number(self.low)}" if len(self.list) == 1 else f"{self.name} in {{{', '.join(map(number, sorted(self.list)))}}}"
            return [Fact(t, said)]
        if self.low == self.high:
            return [Fact(eq(x, const(self.w, self.low)), f"{self.name} = {number(self.low)}")]
        if self.high < self.top:
            out.append(Fact(ule(x, const(self.w, self.high)), f"{self.name} <= {number(self.high)}"))
        if self.low:
            out.append(Fact(ule(const(self.w, self.low), x), f"{self.name} >= {number(self.low)}"))
        return out


def widen(engine, miner, given, deadline):
    """Facts about single registers that every step preserves, as far as the search can tell."""
    p, place = engine.p, engine.p.sim.place
    values = {}
    for i, w in p.sim.registers:
        if not miner.rows or miner.kind[i] in ("$mem_v2", "$previous") or w > 1024:
            continue
        parts = [(0, w)] if w <= WIDE else []
        for low, n in parts + fields(p, i, w):
            name = miner.name[i] if n == w else f"{miner.name[i]}[{low+n-1}:{low}]"
            values[i, low, n] = Values(i, low, n, w, name, miner.columns[i], p.sim.constants.get(n, ()))
    mine = {}
    for v in values.values():
        mine.setdefault(v.i, []).append(v)
    probe = {i: Fact(eq(("input", dict(p.sim.registers)[i], i), const(dict(p.sim.registers)[i], 0)), "") for i, vs in mine.items() if any(v.live for v in vs)}
    if not probe:
        return []
    owner, readers = {id(f): i for i, f in probe.items()}, {}
    groups = [[owner[id(f)] for f in g.facts] for g in engine.grouped(list(probe.values()), GATES)]
    support = [set(g).union(*(engine.before(i)[1] & mine.keys() for i in g)) for g in groups]
    for n, s in enumerate(support):
        for i in s:
            readers.setdefault(i, set()).add(n)
    systems, todo = {}, sorted(range(len(groups)), key=lambda n: len(support[n]))
    while todo and clock() < deadline:
        n = todo.pop(0)
        own = [v for i in groups[n] for v in mine[i] if v.live]
        if not own:
            continue
        try:
            if n not in systems:
                known = engine.related([probe[i] for i in groups[n]], given)
                a = [((f, i), f, probe[i].term) for i in groups[n] for f in (0, 1)] + [((0, i, "read"), 0, probe[i].term) for i in support[n] if i in probe]
                a += [(("given", m), 0, f.term) for m, f in enumerate(known)]
                a += [(("assume", f, m), f, t) for f, m, t in p.around([(f, t) for _, f, t in a], 2)]
                clauses, top, table, lits = p.encode(a, 2)
                if len(clauses) + sum(len(s[0]) for s in systems.values()) > STORED:
                    systems.clear()
                systems[n] = clauses, top, table, [l for key, l in lits.items() if key[0] in ("given", "assume")]
            clauses, top, table, fixed = systems[n]
            extra, picks, count = [(l,) for l in fixed], [], [top]
            def new():
                count[0] += 1
                return 2*(count[0]-1)
            for i in support[n]:
                for v in mine[i] if 2*i in table else ():
                    if v.live:
                        extra += v.inside(v.bits(table[2*i]), new)
            for v in own:
                more, some = v.outside(v.bits(table[2*v.i+1]), new)
                extra += more
                picks += some
            model = p.solve(clauses, max(1, min(10, deadline-clock())), count[0], [*extra, tuple(picks)])
        except Limit:       # Too hard. Nothing is claimed about these.
            changed = give_up(own)
        else:
            if model is None:
                continue
            changed = set()
            for k, (state, u, _) in enumerate(p.variants(table, model, 2, engine.rng, 60)):
                view, after = p.sim.cycle(state, u)
                if k and not (p.assumptions(view) and all(v.has(v.of(view[place[v.i]])) for v in values.values())):
                    continue
                late = dict(zip((i for i, _ in p.sim.registers), after))
                for v in own if not k else values.values():
                    if not v.has(v.of(late[v.i])):
                        v.add(v.of(late[v.i]))
                        changed.add(v.i)
            changed = changed or give_up(own)
        again = set().union(*(readers.get(i, ()) for i in changed), {n})
        todo += [m for m in again if m not in todo]
    return [] if todo else [f for v in values.values() for f in v.facts()]


def give_up(values):
    for v in values:
        v.live = False
    return {v.i for v in values}

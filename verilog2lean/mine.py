"""Suggest facts about a circuit from random samples.

Three kinds: invariants of the registers, facts that link the outputs of a
sample to its registers and inputs, and transitions from one sample to the
next. All of them are guesses for the prover in induct.py."""
from collections import Counter

STATES = 4          # Registers up to this width get a condition for each value.
WIDE = 128          # Wider registers take no part in comparisons.


def eq(a, b):
    return ("cmp", 1, "eq", a, b)


def no(p):
    return p[2] if p[0] == "inv" else ("inv", 1, p)


def ule(a, b):
    return ("cmp", 1, "ule", a, b)


def wire(w, i):
    return ("input", w, i)


def const(w, v):
    return ("lit", w, v)


def implies(guards, p):
    for g in guards:
        p = ("bin", 1, "or", no(g), p)
    return p


def shifted(t, k, f):
    """The same term about sample f of a window of k samples."""
    if t[0] == "input":
        return ("input", t[1], k*t[2]+f)
    if t[0] == "lit":
        return t
    return tuple(shifted(x, k, f) if type(x) is tuple else x for x in t)


class Fact:
    """A one-bit term with a readable form. A step fact uses wire 2*i+f for wire i of sample f."""
    __slots__ = ("term", "text", "step", "rank")

    def __init__(self, term, text, step=False, rank=5):
        self.term, self.text, self.step = term, text, step
        self.rank = rank    # Low ranks go first when facts are redundant.


class Atom:
    """A condition with the set of samples where it holds, as a bit mask."""
    __slots__ = ("term", "text", "mask", "about")

    def __init__(self, term, text, mask, about):
        self.term, self.text, self.mask, self.about = term, text, mask, about


def number(v):
    return str(v) if v < 1 << 20 else hex(v)


def bits(flags):
    data = "".join("1" if x else "0" for x in reversed(flags))
    return int(data, 2) if data else 0


class Miner:
    def __init__(self, circuit, sim, runs, first, start=()):
        """`first` is the first sample of each run that facts may talk about.
        `start` has the reset inputs, which are inactive in most behaviour of interest."""
        self.c, self.sim, info = circuit, sim, circuit.info
        self.name = {r["id"]: r["name"] for k in ("inputs", "registers", "choices", "events", "outputs") for r in info[k]}
        self.kind = {r["id"]: r["kind"] for r in info["registers"]}
        self.checks = {x["output"]: x["flavor"] for x in info["checks"]}
        rows = [v for r in runs for v in r[first:]]
        self.rows, self.n = rows, len(rows)
        self.columns = dict(zip((i for i, _ in sim.wires), zip(*rows))) if rows else {}
        self.width = dict(sim.wires)
        # Pairs of consecutive samples by the position of the first.
        ends, at = [], 0
        for r in runs:
            at += max(0, len(r)-first)
            ends.append(at-1)
        ends = set(ends)
        self.pairs = [k for k in range(self.n) if k not in ends]
        self.registers = [i for i, w in sim.registers if w <= WIDE and self.kind[i] != "$previous"]
        ports = {r["id"] for r in info["inputs"]}
        self.resets = [(i, v) for i, v in start if i in ports]
        self.inputs = [i for i, w in sim.inputs if i in ports and w <= WIDE]
        # An output that just shows a register adds nothing to the facts about the register.
        shows = {i: e.tree for i, e in circuit.bindings["outputs"]}
        self.outputs = [i for i, w in sim.outputs if self.name[i] not in self.checks and w <= WIDE
                        and not (shows[i][0] == "input" and shows[i][2] in self.kind)]

    def w(self, i):
        return wire(self.width[i], i)

    # Conditions

    def atoms(self, wires, values=8):
        """Conditions on single wires that hold in some samples and fail in others."""
        out = []
        for i in wires:
            w, col = self.width[i], self.columns[i]
            if w == 1:
                m = bits(col)
                if 0 < m.bit_count() < self.n:
                    out.append(Atom(self.w(i), f"{self.name[i]}", m, (i, 1)))
                continue
            seen = Counter(col)
            if len(seen) < 2:
                continue
            if w <= STATES and len(seen) <= values:
                pick = sorted(seen)
            else:
                known = self.sim.constants.get(w, ()) if w > 2 else ()
                pick = [v for v, n in seen.most_common(12)
                        if (v in known or v in (0, (1 << w)-1)) and self.n*.02 < n < self.n*.98][:3]
            for v in pick:
                out.append(Atom(eq(self.w(i), const(w, v)), f"{self.name[i]} = {number(v)}",
                                bits([x == v for x in col]), (i, v)))
        return out

    def equalities(self, wires, limit=40):
        """Conditions that two registers of equal width are equal."""
        groups, out = {}, []
        for i in wires:
            if self.width[i] > 1 and len(set(self.columns[i])) > 1:
                groups.setdefault(self.width[i], []).append(i)
        for group in groups.values():
            for k, i in enumerate(group[:12]):
                for j in group[k+1:12]:
                    m = bits([x == y for x, y in zip(self.columns[i], self.columns[j])])
                    if self.n*.03 < m.bit_count() < self.n*.97:
                        out.append(Atom(eq(self.w(i), self.w(j)), f"{self.name[i]} = {self.name[j]}", m, (i, j)))
        return out[:limit]

    # Invariants

    def ranges(self, i):
        w, col, name, out = self.width[i], self.columns[i], self.name[i], []
        seen, x, top = set(col), self.w(i), (1 << self.width[i])-1
        if len(seen) == 1:
            v = col[0]
            return [Fact(eq(x, const(w, v)), f"{name} = {number(v)}")]
        if w == 1:
            return []
        if w <= STATES + 1 and len(seen) <= 1 << w >> 1 or len(seen) <= 6 and self.n > 200 and \
                all(v in self.sim.constants.get(w, ()) or v == 0 or v & (v-1) == 0 for v in seen):
            terms = [eq(x, const(w, v)) for v in sorted(seen)]
            t = terms[0]
            for u in terms[1:]:
                t = ("bin", 1, "or", t, u)
            out.append(Fact(t, f"{name} in {{{', '.join(map(number, sorted(seen)))}}}"))
        elif w <= STATES + 1:
            out += [Fact(no(eq(x, const(w, v))), f"{name} != {v}", rank=1) for v in range(1 << w) if v not in seen]
        high, low = max(seen), min(seen)
        known = sorted(self.sim.constants.get(w, ()))
        near = sorted({high} | {k for c in known for k in (c-1, c, c+1) if high <= k < top})[:5]
        if high < top:
            out += [Fact(ule(x, const(w, v)), f"{name} <= {number(v)}", rank=4 if v == high else 2) for v in near if v < top]
        if low > 0:
            below = sorted({low} | {k for c in known for k in (c-1, c, c+1) if 0 < k <= low})[-3:]
            out += [Fact(ule(const(w, v), x), f"{name} >= {number(v)}", rank=4 if v == low else 2) for v in below]
        if w > 2 and len(seen) > 2 and all(v & (v-1) == 0 for v in seen):
            one = ("bin", w, "and", x, ("bin", w, "sub", x, const(w, 1)))
            kind = "zero or one-hot" if 0 in seen else "at most one-hot"
            out.append(Fact(eq(one, const(w, 0)), f"{name} is {kind}"))
        ones, some = top, 0
        for v in seen:
            ones &= v
            some |= v
        fixed = ones | top & ~some
        if fixed and w > 2 and high > fixed & ~ones:
            out.append(Fact(eq(("bin", w, "and", x, const(w, fixed)), const(w, ones)),
                            f"{name} & {fixed:#x} = {ones:#x}"))
        return out

    def relations(self):
        """Equality, order, constant distance and sums among registers."""
        out, groups, low = [], {}, {}
        moving = [i for i in self.registers if len(set(self.columns[i])) > 1]
        for i in moving:
            groups.setdefault(self.width[i], []).append(i)
        def lows(w):
            if w not in low:
                table = low[w] = {}
                for v in range(w, min(w+4, WIDE)+1):
                    for i in groups.get(v, ()):
                        table.setdefault(tuple(x & (1 << w)-1 for x in self.columns[i]), i)
            return low[w]
        def cut(i, w):
            return self.w(i) if self.width[i] == w else ("slice", w, 0, self.w(i))
        def cutname(i, w):
            return self.name[i] if self.width[i] == w else f"{self.name[i]}[{w-1}:0]"
        for w, group in groups.items():
            mask = (1 << w)-1
            if w < 2:
                continue
            for k, i in enumerate(group[:36]):
                a = self.columns[i]
                gray = tuple(x ^ x >> 1 for x in a)
                for j in group[:36]:
                    if j != i and self.columns[j] == gray:
                        out.append(Fact(eq(self.w(j), ("bin", w, "xor", self.w(i), ("bin", w, "lshr", self.w(i), const(w, 1)))),
                                        f"{self.name[j]} = {self.name[i]} ^ ({self.name[i]} >> 1)"))
                    if j <= i:
                        continue
                    b = self.columns[j]
                    if a == b:
                        out.append(Fact(eq(self.w(i), self.w(j)), f"{self.name[i]} = {self.name[j]}"))
                        continue
                    for p, q, x, y in ((i, j, a, b), (j, i, b, a)):
                        gap = tuple(u-v & mask for u, v in zip(x, y))
                        top = max(gap)
                        minus = ("bin", w, "sub", self.w(p), self.w(q))
                        said = f"{self.name[p]} - {self.name[q]}"
                        if min(gap) == top:
                            if p == i:
                                out.append(Fact(eq(minus, const(w, top)), f"{said} = {number(top)}"))
                            continue
                        m = lows(w).get(gap)
                        if m is not None and m not in (p, q):
                            out.append(Fact(eq(cut(m, w), minus), f"{cutname(m, w)} = {said}"))
                        if top <= mask >> 1 or top == (mask >> 1) + 1:
                            near = sorted({top} | {c for c in self.sim.constants.get(w, ()) if top <= c <= (mask >> 1)+1})[:3]
                            out += [Fact(ule(minus, const(w, v)), f"{said} <= {number(v)}", rank=4 if v == top else 2) for v in near]
                        if all(u <= v for u, v in zip(x, y)):
                            out.append(Fact(ule(self.w(p), self.w(q)), f"{self.name[p]} <= {self.name[q]}"))
                    both = tuple(u+v & mask for u, v in zip(a, b))
                    plus = ("bin", w, "add", self.w(i), self.w(j))
                    if min(both) == max(both):
                        out.append(Fact(eq(plus, const(w, both[0])), f"{self.name[i]} + {self.name[j]} = {number(both[0])}"))
                    else:
                        m = lows(w).get(both)
                        if m is not None and m not in (i, j):
                            out.append(Fact(eq(cut(m, w), plus), f"{cutname(m, w)} = {self.name[i]} + {self.name[j]}"))
        return out

    def logic(self, atoms, limit, focus=None):
        """Equivalences and implications between conditions, the least expected first."""
        out, full, classes = [], (1 << self.n)-1, {}
        for a in atoms:
            other = classes.get(a.mask)
            if other is not None:
                if other.about[0] != a.about[0]:
                    out.append(Fact(eq(a.term, other.term), f"{a.text} <-> {other.text}"))
                continue
            other = classes.get(full ^ a.mask)
            if other is not None:
                if other.about[0] != a.about[0]:
                    out.append(Fact(eq(a.term, no(other.term)), f"{a.text} <-> not {other.text}"))
                continue
            classes[a.mask] = a
        distinct, found = list(classes.values()), []
        for k, a in enumerate(distinct):
            for b in distinct[k+1:]:
                if a.about[0] == b.about[0]:
                    continue
                for x, y, p, q, form in (
                        (a.mask, full ^ b.mask, a, b, "{0} -> {1}"), (b.mask, full ^ a.mask, b, a, "{0} -> {1}"),
                        (a.mask, b.mask, a, b, "not both {0} and {1}"), (full ^ a.mask, full ^ b.mask, a, b, "{0} or {1}")):
                    if x & y == 0:
                        score = x.bit_count() * y.bit_count()
                        if score * 50 > self.n * self.n:
                            left = p.term if form != "{0} or {1}" else no(p.term)
                            right = q.term if form != "not both {0} and {1}" else no(q.term)
                            found.append((score, len(found), Fact(implies([left], right), form.format(p.text, q.text), rank=3)))
        found.sort(key=lambda x: (-x[0], x[1]))
        return out, [f for _, _, f in found[:limit]]

    def invariants(self, limit=240):
        if not self.rows:
            return []
        out = []
        for i in self.registers:
            out += self.ranges(i)
        out += self.relations()
        atoms = self.atoms(self.registers)[:160]
        same, maybe = self.logic(atoms + self.equalities(self.registers), limit)
        return out + same + maybe

    def assertions(self):
        """The assertions of the source."""
        return [Fact(self.w(i), self.name[i]) for i, _ in self.sim.outputs
                if self.checks.get(self.name[i]) == "assert"]

    # Behaviour

    def guards(self, goal, literals, room):
        """Few conditions, each of at most two literals, that together cover the goal set."""
        if goal == room:
            return [()]
        out, left = [], goal
        good = [(g & room, a, v) for g, a, v in literals if g & room]
        single = [x for x in good if x[0] & ~goal == 0]
        rest = [x for x in good if x[0] & ~goal and x[0] & goal]
        double = None
        while len(out) < 4 and left.bit_count() * 25 > goal.bit_count():
            best = max(single, key=lambda x: (x[0] & left).bit_count(), default=None)
            gain = (best[0] & left).bit_count() if best else 0
            if gain * 3 < left.bit_count():
                if double is None:
                    double = []
                    for k, (g, a, v) in enumerate(rest):
                        for h, b, u in rest[k+1:]:
                            m = g & h
                            if m & ~goal == 0 and m.bit_count() > 5 and a.about[0] != b.about[0]:
                                double.append((m, (a, v), (b, u)))
                more = max(double, key=lambda x: (x[0] & left).bit_count(), default=None)
                if more and (more[0] & left).bit_count() > gain:
                    out.append(more[1:])
                    left &= ~more[0]
                    continue
            if gain < 3:
                break
            out.append(((best[1], best[2]),))
            left &= ~best[0]
        return out

    def transitions(self, each=6, limit=220):
        """What the registers and outputs do from one sample to the next."""
        if len(self.pairs) < 20:
            return []
        now = self.pairs
        calm = [k for k in now if all(self.columns[i][k] != v for i, v in self.resets)]
        quiet = []
        if self.resets and len(calm) >= 20:
            now = calm
            quiet = [no(shifted(self.w(i), 2, 0)) if v else shifted(self.w(i), 2, 0) for i, v in self.resets]
        n = len(now)
        room = (1 << n)-1
        def pick(mask):
            return bits([mask >> k & 1 for k in now])
        state = [i for i in self.registers if self.width[i] <= STATES or len(set(self.columns[i])) > 1]
        skip = {i for i, _ in self.resets}
        ones = [i for i in [*self.inputs, *self.outputs, *self.registers] if self.width[i] == 1 and i not in skip]
        atoms = self.atoms(ones[:48]) + self.atoms([i for i in state if self.width[i] > 1][:24])
        literals, seen = [], set()
        for a in atoms[:80]:
            m = pick(a.mask)
            for v, g in ((1, m), (0, room ^ m)):
                if g and g not in seen:
                    seen.add(g)
                    literals.append((g, a, v))
        groups = {}
        for i in [*self.inputs, *self.registers, *self.outputs]:
            groups.setdefault(self.width[i], []).append(i)
        out = []
        for i in [*self.registers, *self.outputs]:
            if len(out) >= limit:
                break
            w, col, name = self.width[i], self.columns[i], self.name[i]
            old, new = [col[k] for k in now], [col[k+1] for k in now]
            if len(set(col)) < 2:
                continue
            mask, x, y = (1 << w)-1, shifted(self.w(i), 2, 0), shifted(self.w(i), 2, 1)
            register = i in self.kind
            forms = [(eq(y, x), f"{name}' = {name}", bits([a == b for a, b in zip(old, new)]))]
            if register:
                if w > 1:
                    forms.append((eq(y, ("bin", w, "add", x, const(w, 1))), f"{name}' = {name} + 1",
                                  bits([a+1 & mask == b for a, b in zip(old, new)])))
                    forms.append((eq(y, ("bin", w, "sub", x, const(w, 1))), f"{name}' = {name} - 1",
                                  bits([a-1 & mask == b for a, b in zip(old, new)])))
                values = Counter(new)
                for v, _ in values.most_common(8 if w <= STATES else 2):
                    if w <= STATES or v in (0, mask) or v in self.sim.constants.get(w, ()):
                        forms.append((eq(y, const(w, v)), f"{name}' = {number(v)}", bits([b == v for b in new])))
                for j in groups[w][:24]:
                    if j == i or len(set(self.columns[j])) < 2:
                        continue
                    other = [self.columns[j][k] for k in now]
                    z = shifted(self.w(j), 2, 0)
                    forms.append((eq(y, z), f"{name}' = {self.name[j]}", bits([a == b for a, b in zip(other, new)])))
                    if w > 1:
                        forms.append((eq(y, ("bin", w, "add", x, z)), f"{name}' = {name} + {self.name[j]}",
                                      bits([a+c & mask == b for a, b, c in zip(old, new, other)])))
                if w > 1:
                    for j in [None, *groups.get(1, ())[:10]]:
                        b = [self.columns[j][k] for k in now] if j is not None else [0]*n
                        z = shifted(self.w(j), 2, 0) if j is not None else const(1, 0)
                        said = self.name[j] if j is not None else "0"
                        forms.append((eq(y, ("cat", w, ("slice", w-1, 0, x), z)), f"{name}' = {{{name}[{w-2}:0], {said}}}",
                                      bits([a << 1 & mask | c == d for a, c, d in zip(old, b, new)])))
                        forms.append((eq(y, ("cat", w, z, ("slice", w-1, 1, x))), f"{name}' = {{{said}, {name}[{w-1}:1]}}",
                                      bits([a >> 1 | c << w-1 == d for a, c, d in zip(old, b, new)])))
            mine, covered = [], 0
            # A form that no other form explains comes first.
            forms = [f for f in forms if f[2].bit_count() > 5]
            forms.sort(key=lambda f: ("{" in f[1], -f[2].bit_count()))
            for term, text, goal in forms:
                if len(mine) >= each or covered == room:
                    break
                if (goal & ~covered).bit_count() * 50 < n:
                    continue
                for guard in self.guards(goal, literals, room):
                    m = room
                    said, terms = [], []
                    for a, v in guard:
                        part = pick(a.mask)
                        m &= part if v else room ^ part
                        said.append(a.text if v else f"{a.text} = 0" if self.width[a.about[0]] == 1 else f"not {a.text}")
                        terms.append(shifted(a.term if v else no(a.term), 2, 0))
                    if m & ~covered == 0:
                        continue
                    covered |= m
                    mine.append(Fact(implies(quiet + terms, term), (" and ".join(said) + " -> " if said else "") + text, True))
            out += mine[:each]
        return out[:limit]

    def visible(self, limit=120):
        """How the outputs of a sample depend on registers and inputs."""
        if not self.rows:
            return []
        out = []
        for i in self.outputs:
            if len(set(self.columns[i])) == 1 or self.width[i] > 1:
                out += self.ranges(i)[:3]
        sources = [*self.registers, *self.inputs]
        full = (1 << self.n)-1
        atoms = self.atoms([i for i in sources if self.width[i] == 1][:60]) + \
            self.atoms([i for i in self.registers if self.width[i] > 1][:40]) + self.equalities(self.registers)
        literals, seen = [], set()
        for a in atoms:
            for v, g in ((1, a.mask), (0, full ^ a.mask)):
                if g not in seen:
                    seen.add(g)
                    literals.append((g, a, v))
        by_mask = {}
        for g, a, v in literals:
            by_mask.setdefault(g, (a, v))
        def say(a, v):
            return a.text if v else f"not {a.text}"
        for i in self.outputs:
            w, col = self.width[i], self.columns[i]
            if len(set(col)) < 2 or len(out) >= limit:
                continue
            if w == 1:
                m = bits(col)
                hit = by_mask.get(m)
                if hit:
                    a, v = hit
                    out.append(Fact(eq(self.w(i), a.term if v else no(a.term)), f"{self.name[i]} <-> {say(a, v)}"))
                    continue
                done = False
                for goal, flip in ((m, 0), (full ^ m, 1)):
                    above = [(g, a, v) for g, a, v in literals if goal & ~g == 0 and a.about[0] != i][:60]
                    for k, (g, a, v) in enumerate(above):
                        for h, b, u in above[k+1:]:
                            if g & h == goal and not done:
                                both = ("bin", 1, "and", a.term if v else no(a.term), b.term if u else no(b.term))
                                out.append(Fact(eq(self.w(i), no(both) if flip else both),
                                                f"{self.name[i]} <-> {'not (' if flip else ''}{say(a, v)} and {say(b, u)}{')' if flip else ''}"))
                                done = True
                if not done:
                    for guard in self.guards(m, literals, full)[:2]:
                        out.append(Fact(implies([a.term if v else no(a.term) for a, v in guard], self.w(i)),
                                        " and ".join(say(a, v) for a, v in guard) + f" -> {self.name[i]}"))
                    for guard in self.guards(full ^ m, literals, full)[:2]:
                        out.append(Fact(implies([a.term if v else no(a.term) for a, v in guard], no(self.w(i))),
                                        " and ".join(say(a, v) for a, v in guard) + f" -> not {self.name[i]}"))
                continue
            covered = 0
            for j in sources:
                if self.width[j] != w or covered.bit_count() * 20 > 19*self.n:
                    continue
                goal = bits([a == b for a, b in zip(col, self.columns[j])])
                if (goal & ~covered).bit_count() * 20 < self.n:
                    continue
                for guard in self.guards(goal, literals, full)[:3]:
                    said = " and ".join(say(a, v) for a, v in guard)
                    m = full
                    for a, v in guard:
                        m &= a.mask if v else full ^ a.mask
                    if m & ~covered == 0:
                        continue
                    covered |= m
                    out.append(Fact(implies([a.term if v else no(a.term) for a, v in guard], eq(self.w(i), self.w(j))),
                                    (said + " -> " if said else "") + f"{self.name[i]} = {self.name[j]}"))
        return out[:limit]

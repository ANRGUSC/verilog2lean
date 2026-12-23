"""Suggest facts about a circuit from random samples.

Three kinds: invariants of the registers, facts that link the outputs of a
sample to its registers and inputs, and transitions from one sample to the
next. All of them are guesses for the prover in induct.py."""
from collections import Counter
import math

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
        self.name = {r["id"]: self.readable(r["name"], r.get("cell")) for k in
                     ("inputs", "registers", "choices", "events", "outputs") for r in info[k]}
        self.name.update(sim.named)
        self.kind = {r["id"]: r["kind"] for r in info["registers"]}
        self.checks = {x["output"]: x["flavor"] for x in info["checks"]}
        rows = [v for r in runs for v in r[first:]]
        self.rows, self.n = rows, len(rows)
        self.columns = dict(zip((i for i, _ in sim.wires), zip(*rows))) if rows else {}
        self.width = dict(sim.wires)
        self.named = [i for i in sim.named if rows and len(set(self.columns[i])) > 1]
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

    def readable(self, name, cell):
        """A slice of a source name for a register that has no whole name."""
        if name[0] != "$" or cell is None or cell not in self.c.module["cells"]:
            return name
        q = self.c.module["cells"][cell]["connections"].get("Q")
        for net, w in self.c.module["netnames"].items():
            if q and not w["hide_name"] and q[0] in w["bits"]:
                k = w["bits"].index(q[0])
                if w["bits"][k:k+len(q)] == q:
                    return f"{net}[{k}]" if len(q) == 1 else f"{net}[{k+len(q)-1}:{k}]"
        return name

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
        if len(seen) == max(seen) + 1:
            pass    # All values up to a bound.
        elif w <= STATES + 1 and len(seen) <= 1 << w >> 1 or len(seen) <= 6 and self.n > 200 and \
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

    @staticmethod
    def guards(goal, literals, room, most=4, size=4):
        """Conjunctions of few conditions that hold only inside the goal set and cover much of it."""
        if goal == room:
            return [()]
        out, left, bad = [], goal, room & ~goal
        while len(out) < most and left.bit_count() * 40 > goal.bit_count() and left.bit_count() > 3:
            best = None
            k = left.bit_length()
            for start in (left.bit_length()-1, (left & (1 << k*2//3)-1).bit_length()-1, (left & (1 << k//3)-1).bit_length()-1):
                if start < 0:
                    continue
                true = [x for x in literals if x[0] >> start & 1]
                m, rule = room, []
                while m & bad and len(rule) < size:
                    now, wrong = (m & left).bit_count(), (m & bad).bit_count()
                    top, choice = 0, None
                    before = math.log2(now/(now+wrong))
                    for x in true:
                        p = m & x[0]
                        g = (p & left).bit_count()
                        h = (p & bad).bit_count()
                        gain = g*(math.log2(g/(g+h)) - before)
                        if gain > top:
                            top, choice = gain, x
                    if choice is None:
                        break
                    rule.append(choice)
                    m &= choice[0]
                if m & bad:
                    continue
                for x in list(rule):
                    rest = [y for y in rule if y is not x]
                    n = room
                    for y in rest:
                        n &= y[0]
                    if n & bad == 0:
                        rule, m = rest, n
                gain = (m & left).bit_count()
                if best is None or gain > best[0]:
                    best = (gain, m, rule)
            if best is None or best[0] < 3:
                break
            out.append(tuple((a, v) for _, a, v in best[2]))
            left &= ~best[1]
        return out

    def forms(self, w, target, sources, at, said):
        """Ways to compute a word from others: (term, text, samples). `at` gives the samples
        and `said` the name of the target. Sources are (term, text, values)."""
        out, mask, n = [], (1 << w)-1, len(target)
        for t, name, col in sources:
            out.append((t, name, bits([a == b for a, b in zip(col, target)])))
            if w == 1:
                continue
            for term, text, f in (
                    (("bin", w, "add", t, const(w, 1)), f"{name} + 1", lambda a: a+1 & mask),
                    (("bin", w, "sub", t, const(w, 1)), f"{name} - 1", lambda a: a-1 & mask),
                    (("inv", w, t), f"~{name}", lambda a: a ^ mask)):
                out.append((term, text, bits([f(a) == b for a, b in zip(col, target)])))
        if w == 1:
            return [f for f in out if f[2]]
        spots = [n*k//12 for k in range(12)] if n > 12 else range(n)
        some = [target[k] for k in spots]
        for i, (t, name, a) in enumerate(sources):
            x = [a[k] for k in spots]
            for j, (u, other, b) in enumerate(sources):
                y = [b[k] for k in spots]
                for op, sign, f in (("add", "+", lambda p, q: p+q & mask), ("sub", "-", lambda p, q: p-q & mask),
                                    ("and", "&", lambda p, q: p & q), ("or", "|", lambda p, q: p | q),
                                    ("xor", "^", lambda p, q: p ^ q)):
                    if i == j or op != "sub" and i > j:
                        continue
                    hits = sum(f(p, q) == r and r != p and r != q for p, q, r in zip(x, y, some))
                    if hits >= 2:
                        out.append((("bin", w, op, t, u), f"{name} {sign} {other}",
                                    bits([f(p, q) == r for p, q, r in zip(a, b, target)])))
        return out

    def literals(self, atoms, pick, room):
        out, seen = [], set()
        for a in atoms:
            m = pick(a.mask) & room
            for v, g in ((1, m), (0, room ^ m)):
                if g and g != room and g not in seen:
                    seen.add(g)
                    out.append((g, a, v))
        return out

    @staticmethod
    def say(guard):
        return " and ".join(a.text if v else f"not {a.text}" if " " in a.text else f"{a.text} = 0" for a, v in guard)

    def explain(self, forms, literals, room, target, each, quiet=(), step=False):
        """Guarded facts "conditions -> target = form" that together cover most samples."""
        n, mine, covered = room.bit_count(), [], 0
        forms = [f for f in forms if (f[2] & room).bit_count() > 4]
        # Plain values first, then the forms that fit most samples.
        forms.sort(key=lambda f: ("{" in f[1], -(f[2] & room).bit_count(), len(f[1])))
        for term, text, goal in forms:
            goal &= room
            if len(mine) >= each or (room & ~covered).bit_count() * 50 < n:
                break
            if (goal & ~covered).bit_count() * 50 < n:
                continue
            for guard in self.guards(goal, literals, room):
                m = room
                for a, v in guard:
                    m &= next(g for g, b, u in literals if b is a and u == v)
                if m & ~covered == 0:
                    continue
                covered |= m
                terms = [a.term if v else no(a.term) for a, v in guard]
                if step:
                    terms = [shifted(t, 2, 0) for t in terms]
                said = self.say(guard)
                mine.append(Fact(implies([*quiet, *terms], eq(target[0], term)),
                                 (said + " -> " if said else "") + f"{target[1]} = {text}", step))
        return mine[:each]

    def conditions(self):
        """Conditions on inputs, registers, named wires and outputs."""
        skip = {i for i, _ in self.resets}
        wires = [i for i in [*self.inputs, *self.named, *self.registers, *self.outputs] if i not in skip]
        ones = [i for i in wires if self.width[i] == 1]
        wide = [i for i in self.registers if self.width[i] > 1]
        some = [i for i in wires if 1 < self.width[i] <= STATES and i not in self.kind]
        return self.atoms(ones[:70]) + self.atoms(wide[:40]) + self.atoms(some[:12]) + \
            self.equalities([*self.registers, *self.inputs], 16)

    def memories(self):
        """Memories as (wire, words, word width) that are small enough to compare."""
        return [(r["id"], r["words"], r["word_width"]) for r in self.c.info["registers"]
                if r["kind"] == "$mem_v2" and r["width"] <= 1024 and r["words"] & (r["words"]-1) == 0]

    def word_at(self, i, words, w, address):
        """One word of a memory, as a term."""
        total, n = self.width[i], self.width[address]
        a = self.w(address)
        index = ("zext", total, a) if n < total else a
        return ("slice", w, 0, ("bin", total, "lshr", self.w(i), ("bin", total, "mul", index, const(total, w))
                                if w & (w-1) else ("bin", total, "shl", index, const(total, w.bit_length()-1))))

    def reading(self, w, now):
        """Sources that read a memory at an address."""
        out = []
        for i, words, width in self.memories():
            if width != w or width & (width-1):
                continue
            col = self.columns[i]
            for j in [*self.registers, *self.inputs, *self.named]:
                if 1 << self.width[j] == words:
                    b = self.columns[j]
                    out.append((self.word_at(i, words, w, j), f"{self.name[i]}[{self.name[j]}]",
                                [col[k] >> b[k]*w & (1 << w)-1 for k in now]))
        return out

    def transitions(self, each=8, limit=260):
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
            data = bin(mask)[:1:-1].ljust(self.n, "0")
            return int("".join(data[k] for k in reversed(now)), 2)
        literals = self.literals(self.conditions(), pick, room)
        out = []
        for i in [*self.registers, *(m[0] for m in self.memories() if m[0] not in self.registers), *self.outputs]:
            if len(out) >= limit:
                break
            w, col, name = self.width[i], self.columns[i], self.name[i]
            if len(set(col)) < 2:
                continue
            mask, x, y = (1 << w)-1, shifted(self.w(i), 2, 0), shifted(self.w(i), 2, 1)
            old, new = [col[k] for k in now], [col[k+1] for k in now]
            if i not in self.kind:
                forms = [(x, name, bits([a == b for a, b in zip(old, new)]))]
                out += self.explain(forms, literals, room, (y, name+"'"), 3, quiet, True)
                continue
            if self.kind[i] == "$mem_v2":
                forms = [(x, name, bits([a == b for a, b in zip(old, new)]))]
                out += self.explain(forms, literals, room, (y, name+"'"), 3, quiet, True)
                out += self.writing(i, now, literals, room, quiet)
                continue
            sources = [(x, name, old)]
            for j in [*self.inputs, *self.named, *self.registers, *self.outputs]:
                if j != i and self.width[j] == w and len(set(self.columns[j])) > 1 and len(sources) < 22:
                    sources.append((shifted(self.w(j), 2, 0), self.name[j], [self.columns[j][k] for k in now]))
            forms = self.forms(w, new, sources, now, name)
            forms += [(shifted(t, 2, 0), text, bits([a == b for a, b in zip(v, new)])) for t, text, v in self.reading(w, now)]
            for v, _ in Counter(new).most_common(10 if w <= STATES else 3):
                if w <= STATES or v in (0, mask) or v in self.sim.constants.get(w, ()):
                    forms.append((const(w, v), number(v), bits([b == v for b in new])))
            if w > 1:
                ones = [j for j in [*self.inputs, *self.registers, *self.named] if self.width[j] == 1][:12]
                for j in [None, *ones]:
                    b = [self.columns[j][k] for k in now] if j is not None else [0]*n
                    z = shifted(self.w(j), 2, 0) if j is not None else const(1, 0)
                    said = self.name[j] if j is not None else "0"
                    forms.append((("cat", w, ("slice", w-1, 0, x), z), f"{{{name}[{w-2}:0], {said}}}",
                                  bits([a << 1 & mask | c == d for a, c, d in zip(old, b, new)])))
                    forms.append((("cat", w, z, ("slice", w-1, 1, x)), f"{{{said}, {name}[{w-1}:1]}}",
                                  bits([a >> 1 | c << w-1 == d for a, c, d in zip(old, b, new)])))
            out += self.explain(forms, literals, room, (y, name+"'"), each, quiet, True)
        return out[:limit]

    def writing(self, i, now, literals, room, quiet):
        """Which word of a memory changes, and to what."""
        words, w = next((a, b) for k, a, b in self.memories() if k == i)
        if w & (w-1):
            return []
        col, out = self.columns[i], []
        for j in [*self.registers, *self.inputs, *self.named]:
            if 1 << self.width[j] != words:
                continue
            address = self.columns[j]
            new = [col[k+1] >> address[k]*w & (1 << w)-1 for k in now]
            target = self.word_at(i, words, w, j)
            # The memory is read in the next sample at the address of this one.
            target = self.mixed(target, i)
            forms = []
            for d in [*self.inputs, *self.named, *self.registers]:
                if self.width[d] == w and d != j:
                    forms.append((shifted(self.w(d), 2, 0), self.name[d],
                                  bits([self.columns[d][k] == b for k, b in zip(now, new)])))
            out += self.explain(forms, literals, room, (target, f"{self.name[i]}'[{self.name[j]}]"), 3, quiet, True)
        return out[:6]

    @staticmethod
    def mixed(t, memory):
        if t[0] == "input":
            return ("input", t[1], 2*t[2] + (t[2] == memory))
        if t[0] == "lit":
            return t
        return tuple(Miner.mixed(x, memory) if type(x) is tuple else x for x in t)

    def visible(self, limit=160):
        """How the outputs and named wires of a sample depend on registers and inputs."""
        if not self.rows:
            return []
        out, full = [], (1 << self.n)-1
        for i in self.outputs:
            if len(set(self.columns[i])) == 1 or self.width[i] > 1:
                out += self.ranges(i)[:3]
        sources = [*self.registers, *self.inputs]
        atoms = [a for a in self.conditions() if a.about[0] in self.kind or a.about[0] in self.inputs]
        atoms += self.atoms([i for i, _ in self.resets]) + self.orders(sources)
        literals = self.literals(atoms, lambda m: m, full)
        by_mask = {}
        for g, a, v in literals:
            by_mask.setdefault(g, (a, v))
        for i in [*self.outputs, *self.named]:
            w, col = self.width[i], self.columns[i]
            if len(set(col)) < 2 or len(out) >= limit:
                continue
            if w == 1:
                m = bits(col)
                hit = by_mask.get(m)
                if hit:
                    a, v = hit
                    out.append(Fact(eq(self.w(i), a.term if v else no(a.term)), f"{self.name[i]} <-> {self.say([hit])}"))
                    continue
                for goal, value in ((m, 1), (full ^ m, 0)):
                    rules = self.guards(goal, literals, full)
                    cover = 0
                    for guard in rules:
                        part = full
                        for a, v in guard:
                            part &= a.mask if v else full ^ a.mask
                        cover |= part
                    terms = [[a.term if v else no(a.term) for a, v in guard] for guard in rules]
                    if rules and cover == goal and len(rules) <= 2:
                        t = None
                        for parts in terms:
                            p = parts[0]
                            for q in parts[1:]:
                                p = ("bin", 1, "and", p, q)
                            t = p if t is None else ("bin", 1, "or", t, p)
                        said = " or ".join(self.say(guard) if len(rules) == 1 else f"({self.say(guard)})" for guard in rules)
                        out.append(Fact(eq(self.w(i), t if value else no(t)),
                                        f"{self.name[i]} <-> {said if value else 'not (' + said + ')'}"))
                        break
                    for guard, parts in zip(rules, terms):
                        out.append(Fact(implies(parts, self.w(i) if value else no(self.w(i))),
                                        f"{self.say(guard)} -> {self.name[i]} = {value}"))
                continue
            these = [(self.w(j), self.name[j], self.columns[j]) for j in sources
                     if self.width[j] == w and len(set(self.columns[j])) > 1][:20]
            forms = self.forms(w, col, these, None, self.name[i])
            forms += [(t, text, bits([a == b for a, b in zip(v, col)])) for t, text, v in self.reading(w, range(self.n))]
            for v, _ in Counter(col).most_common(6):
                if w <= STATES or v == 0 or v in self.sim.constants.get(w, ()):
                    forms.append((const(w, v), number(v), bits([b == v for b in col])))
            out += self.explain(forms, literals, full, (self.w(i), self.name[i]), 6)
        return out[:limit]

    def orders(self, wires, limit=24):
        """Comparisons between words, and with constants of the source."""
        groups, out = {}, []
        for i in wires:
            if self.width[i] > 2 and len(set(self.columns[i])) > 2:
                groups.setdefault(self.width[i], []).append(i)
        for w, group in groups.items():
            for k, i in enumerate(group[:8]):
                a = self.columns[i]
                for j in group[k+1:8]:
                    b = self.columns[j]
                    for p, q, x, y in ((i, j, a, b), (j, i, b, a)):
                        m = bits([u < v for u, v in zip(x, y)])
                        if self.n*.05 < m.bit_count() < self.n*.95:
                            out.append(Atom(("cmp", 1, "ult", self.w(p), self.w(q)), f"{self.name[p]} < {self.name[q]}", m, (p, q)))
                for c in sorted(self.sim.constants.get(w, ()))[:6]:
                    m = bits([u < c for u in a])
                    if self.n*.05 < m.bit_count() < self.n*.95:
                        out.append(Atom(("cmp", 1, "ult", self.w(i), const(w, c)), f"{self.name[i]} < {number(c)}", m, (i, c)))
        return out[:limit]

"""Suggest facts about a circuit from random samples.

Three kinds: invariants of the registers, facts that link the outputs of a
sample to its registers and inputs, and transitions from one sample to the
next. All of them are guesses for the prover in induct.py."""
from collections import Counter
import functools
import random
import math
import re
import time

ASSERTED = 9        # Rank of an assertion of the source, which always stays.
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


_digits = bytes.maketrans(b"\0\1", b"01")


def bits(flags):
    """The positions of true values as the bits of a number."""
    data = bytes(map(bool, flags)).translate(_digits)
    return int(data[::-1], 2) if data else 0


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
        self.gates = {i: e.tree for i, e in circuit.bindings["gates"]}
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
        self.events = {r["id"] for r in info["events"]}
        self.event = {r["id"]: r["event"] for r in info["registers"] if r.get("event")}
        # An output that just shows a register adds nothing to the facts about the register.
        shows = self.shows = {i: e.tree for i, e in circuit.bindings["outputs"]}
        self.cuts = {}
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

    @functools.cached_property
    def paths(self):
        from .paths import Paths
        return Paths(self)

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

    def pieces(self, wires, limit=100):
        """Conditions on short parts of wide registers, such as the bits of an address that choose a slave."""
        out = []
        for i in wires:
            cuts = sorted({0, self.width[i], *self.cuts.get(i, ())})
            if self.width[i] <= STATES or len(cuts) > 12:
                continue
            for low, high in zip(cuts, cuts[1:]):
                n = high - low
                if n > STATES or len(out) >= limit:
                    continue
                col = [v >> low & (1 << n)-1 for v in self.columns[i]]
                name, part = f"{self.name[i]}[{high-1}:{low}]" if n > 1 else f"{self.name[i]}[{low}]", ("slice", n, low, self.w(i))
                for v in sorted(set(col)):
                    m = bits([x == v for x in col])
                    if 0 < m.bit_count() < self.n:
                        out.append(Atom(eq(part, const(n, v)) if n > 1 else part if v else no(part), f"{name} = {v}", m, (i, (low, v))))
        return out[:limit]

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
                all(v in self.sim.constants.get(w, ()) or v == 0 or v & (v-1) == 0 for v in seen) or \
                w > STATES + 1 and len(seen) <= 32 and min(Counter(col).values()) > 4:     # A small table, seen often enough.
            terms = [eq(x, const(w, v)) for v in sorted(seen)]
            t = terms[0]
            for u in terms[1:]:
                t = ("bin", 1, "or", t, u)
            out.append(Fact(t, f"{name} in {{{', '.join(map(number, sorted(seen)))}}}"))
        elif w <= STATES + 1:
            out += [Fact(no(eq(x, const(w, v))), f"{name} != {v}", rank=1) for v in range(1 << w) if v not in seen]
        high, low = max(seen), min(seen)
        known = sorted(self.sim.constants.get(w, ()))
        # A counter may stop at a constant that no sample reached.
        near = sorted({high} | {k for c in known for k in (c-1, c, c+1) if high <= k < top})
        near = near[:5] + [k for k in near[5:] if k in known or k+1 in known][:60]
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

    def counts(self, atoms, counters=12, parts=120, each=3):
        """Registers that count: the sum of up to four conditions or small registers, and a constant.

        A checker counts the open requests of a bus, and the design has them in valid bits and states."""
        if self.n < 20:
            return []
        out, small = [], lambda i: max(self.columns[i]) < 64
        # Flags and states come before the values of data.
        atoms = sorted(atoms, key=lambda a: self.width[a.about[0]])
        moving = [i for i in self.registers if self.width[i] > 1 and len(set(self.columns[i])) > 1 and small(i)]
        # A column becomes its product with fixed random weights, so that sums of columns are sums of numbers.
        rng, prime = random.Random(7), (1 << 89) - 1
        weights = [rng.randrange(prime) for _ in range(self.n)]
        pack = lambda col: sum(v*x for v, x in zip(col, weights) if v) % prime
        ones, spread = pack([1]*self.n), lambda mask: sum(x for k, x in enumerate(weights) if mask >> k & 1) % prime
        items, seen = [], set()
        for t, text, about, col, first in [(self.w(i), self.name[i], i, pack(self.columns[i]), self.columns[i][0]) for i in moving] + \
                [(a.term, a.text, a.about[0], spread(a.mask), a.mask & 1) for a in atoms]:
            key = (col - first*ones) % prime
            if key not in seen and -key % prime not in seen:
                seen |= {key}
                items.append((t, text, about, key, first))
        items = items[:parts]
        seen = {x[3] for x in items}
        # Two flags together count too, as in "the last word of an answer waits".
        flags = [a for a in atoms if self.width[a.about[0]] == 1 and a.about[0] in self.kind][:12]
        for k, a in enumerate(flags):
            for b in flags[k+1:]:
                m = a.mask & b.mask
                key = (spread(m) - (m & 1)*ones) % prime
                if m and key not in seen and -key % prime not in seen:
                    seen |= {key}
                    items.append((("bin", 1, "and", a.term, b.term), f"{a.text} and {b.text}", a.about[0], key, m & 1))
        table = {}
        for k, x in enumerate(items):
            for s in (1, -1):
                table.setdefault(s*x[3] % prime, ((s, k),))
        pairs = {}
        for k, x in enumerate(items):
            for m, y in enumerate(items[k+1:], k+1):
                for s, r in ((1, 1), (1, -1), (-1, 1)):
                    pairs.setdefault((s*x[3] + r*y[3]) % prime, []).append(((s, k), (r, m)))
        # A counter moves by small steps, except in a reset. Two bits of data often look the same, so they come last.
        steady = [i for i in moving if all(abs(self.columns[i][k+1] - self.columns[i][k]) < 3 or self.columns[i][k+1] == 0 for k in self.pairs)]
        for i in sorted(steady, key=lambda i: (self.width[i] == 2, self.width[i]))[:counters]:
            goal, w, found = pack(self.columns[i]), self.width[i], []
            goal -= self.columns[i][0]*ones
            fits = lambda way: len({k for _, k in way}) == len(way) and all(items[k][2] != i for _, k in way)
            for one in [()] + [x for x in table.values()] + [x[0] for x in pairs.values()]:
                rest = (goal - sum(s*items[k][3] for s, k in one)) % prime
                for more in [*filter(None, [table.get(rest)]), *pairs.get(rest, ())[:4]]:
                    way = tuple(sorted(one + more, key=lambda x: x[1]))
                    if fits(way) and way not in found:
                        found.append(way)
                if len(found) > 40:
                    break
            if not found:       # Counters on both sides of a design differ by what the design holds.
                for m, (_, _, about, key, _) in enumerate(items):
                    if about in steady and about != i and self.width[about] == w:
                        for one, *_ in pairs.values():
                            more = pairs.get((goal - key - sum(s*items[k][3] for s, k in one)) % prime)
                            if not more:
                                continue
                            way = tuple(sorted(((1, m), *one, *more[0]), key=lambda x: x[1]))
                            if fits(way) and way not in found:
                                found.append(way)
                                if len(found) > 5:
                                    break
            found.sort(key=lambda way: (len(way), sum(s < 0 for s, _ in way)))
            for way in found[:each]:
                if len(way) == 1 and items[way[0][1]][0][0] == "input" and self.width[items[way[0][1]][2]] == w:
                    continue    # Two equal registers are a relation already.
                base = (self.columns[i][0] - sum(s*items[k][4] for s, k in way)) % (1 << w)
                t, said = None if base == 0 and way[0][0] > 0 else const(w, base), []
                for s, k in way:
                    x, text = items[k][:2]
                    x = x if x[1] == w else ("zext", w, x) if x[1] < w else ("slice", w, 0, x)
                    t = x if t is None else ("bin", w, "add" if s > 0 else "sub", t, x)
                    said.append(("+ " if s > 0 else "- ") + (f"({text})" if " " in text else text))
                left = " ".join(([number(base)] if 0 < base <= 1 << w-1 else []) + said + ([f"- {(1 << w)-base}"] if base > 1 << w-1 else []))
                out.append(Fact(eq(self.w(i), t), f"{self.name[i]} = {left[2:] if left.startswith('+ ') else left}"))
        return out

    def mirrors(self, atoms, limit=2000, most=60):
        """Registers that equal another register, or the word of a memory at a pointer, under one or two conditions.
        A bus shows the word of the chosen master, and the output of a queue shows its first word."""
        full, words, out = (1 << self.n)-1, {}, []
        moving = [i for i in self.registers if len(set(self.columns[i])) > 1]
        shown = set()       # Of registers that are always equal, one is enough.
        for i in moving:
            if (self.width[i], self.columns[i]) not in shown:
                shown.add((self.width[i], self.columns[i]))
                words.setdefault(self.width[i], []).append((self.w(i), self.name[i], self.columns[i], i))
        widths, reads = set(words), []
        for i, size, w in self.memories():
            for p in moving:
                n = self.width[p]
                if size > 64 or 1 << n not in (size, 2*size) or p == i:
                    continue
                at = self.w(p) if 1 << n == size else ("slice", n-1, 0, self.w(p))
                col = [v >> (b % size)*w & (1 << w)-1 for v, b in zip(self.columns[i], self.columns[p])]
                text, word = f"{self.name[i]}[{self.name[p]}{'' if 1 << n == size else f'[{n-2}:0]'}]", self.word_at(i, size, w, at)
                for part in widths:
                    for low in {0, w-part} if part <= w else ():
                        reads.append((word if part == w else ("slice", part, low, word), text if part == w else f"{text}[{low+part-1}:{low}]",
                                      col if part == w else [v >> low & (1 << part)-1 for v in col], i))
        literals, once = [], set()
        for a in sorted(atoms, key=lambda a: self.width[a.about[0]]):
            if a.mask in once or full ^ a.mask in once:
                continue
            once.add(a.mask)
            about = {a.about[0]} | ({a.about[1]} if a.term[0] == "cmp" and a.term[4][0] == "input" else set())
            if len(literals) < most and (self.width[a.about[0]] <= STATES or len(about) > 1):
                literals.append((a.mask, a.term, a.text, about))
                if self.width[a.about[0]] == 1 or len(about) > 1 or a.about[1] == 0:
                    literals.append((full ^ a.mask, no(a.term), f"not {a.text}" if " " in a.text else f"{a.text} = 0", about))
        rows = [(x, y) for group in words.values() for k, x in enumerate(group[:36]) for y in group[k+1:36]]
        rows += [(x, y) for y in reads[:200] for x in words.get(y[0][1], ())[:12]]
        for x, y in rows:
            same = bits([u == v for u, v in zip(x[2], y[2])])
            if same == full and y[3] in self.registers or same.bit_count() < max(4, self.n*.005):
                continue
            fact = eq(x[0], y[0])
            if same == full:
                out.append((0, -self.n, Fact(fact, f"{x[1]} = {y[1]}")))
                continue
            # Two words often happen to be equal when both are 0 or all ones.
            top = (1 << x[0][1])-1
            real = same if top < 16 else same & bits([0 < v < top for v in x[2]])
            if not real:
                continue
            alone = [l for l in literals if not l[0] & ~same and l[0].bit_count() >= 3 and l[0] & real]
            found = [(l[0].bit_count(), (l,)) for l in alone]
            rest = [l for l in literals if l not in alone and (l[0] & same).bit_count() >= 3 and not {x[3], y[3]} & l[3]]
            for k, l in enumerate(rest):
                for m in rest[k+1:]:
                    both = l[0] & m[0]
                    if not both & ~same and both & real and both.bit_count() >= 3 and not l[3] & m[3]:
                        found.append((both.bit_count(), (l, m)))
            found.sort(key=lambda f: -f[0])
            for k, (size, guard) in enumerate(found[:24]):
                out.append((k//6 + (top == 1), -size, Fact(implies([l[1] for l in guard], fact), " and ".join(l[2] for l in guard) + f" -> {x[1]} = {y[1]}", rank=3)))
        out.sort(key=lambda f: f[:2])       # Some for each pair of words first.
        return [f for _, _, f in out[:limit]]

    def logic(self, atoms, limit, focus=None, rare=50):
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
        small = lambda a: self.width[a.about[0]] < STATES
        for k, a in enumerate(distinct):
            for b in distinct[k+1:]:
                if a.about[0] == b.about[0]:
                    continue
                for x, y, p, q, form in (
                        (a.mask, full ^ b.mask, a, b, "{0} -> {1}"), (b.mask, full ^ a.mask, b, a, "{0} -> {1}"),
                        (a.mask, b.mask, a, b, "not both {0} and {1}"), (full ^ a.mask, full ^ b.mask, a, b, "{0} or {1}")):
                    if x & y == 0:
                        score = x.bit_count() * y.bit_count()
                        # The runs look for all pairs of values of small registers, so a missing pair means more there.
                        if score * (rare if small(a) and small(b) else 50) > self.n * self.n:
                            left = p.term if form != "{0} or {1}" else no(p.term)
                            right = q.term if form != "not both {0} and {1}" else no(q.term)
                            found.append((score * 50 > self.n * self.n, score, len(found), Fact(implies([left], right), form.format(p.text, q.text), rank=3)))
        found.sort(key=lambda x: (-x[1], x[2]))
        return out, [x[3] for x in found if x[0]][:limit] + [x[3] for x in found if not x[0]][:limit]

    def between(self, flags, parts, limit=200):
        """What single flags say about parts of words."""
        out = []
        for a in flags:
            for b in parts:
                for x, v in ((a.mask, 1), ((1 << self.n)-1 ^ a.mask, 0)):
                    if x.bit_count() >= 6 and not x & ~b.mask and b.mask.bit_count() < self.n*.9:
                        said = a.text if v else f"{a.text} = 0"
                        out.append((x.bit_count(), Fact(implies([a.term if v else no(a.term)], b.term), f"{said} -> {b.text}", rank=3)))
        out.sort(key=lambda f: -f[0])
        return [f for _, f in out[:limit]]

    def triples(self, atoms, limit=300, most=56, least=6):
        """Implications between three conditions, where no two of them exclude each other.
        States, pointers and valid bits of a design often fix each other in this way."""
        n, full, seen = self.n, (1 << self.n)-1, set()
        atoms = sorted(atoms, key=lambda a: (self.width[a.about[0]] > STATES, self.width[a.about[0]]))
        rows = []
        for a in atoms:
            if a.mask in seen or full ^ a.mask in seen:
                continue
            seen.add(a.mask)
            if len(rows) < 2*most:
                rows += [(a.mask, a, True), (full ^ a.mask, a, False)]
        about = [set(a.about[:2]) if a.term[0] == "cmp" and a.term[4][0] == "input" else {a.about[0]} for _, a, _ in rows]
        size, found = [m.bit_count() for m, _, _ in rows], []
        count = len(rows)
        meet = [[x[0] & y[0] for y in rows] for x in rows]
        for i in range(count):
            for j in range(i+1, count):
                both = meet[i][j]
                if not both or about[i] & about[j] or size[i]*size[j] < least*n:
                    continue
                worth = size[i]*size[j]
                for k in range(j+1, count):
                    if both & rows[k][0] == 0 and meet[i][k] and meet[j][k] and worth*size[k] > least*n*n and \
                            not (about[k] & about[i] or about[k] & about[j]):
                        found.append((worth*size[k], i, j, k))
        found.sort(key=lambda x: -x[0])
        said = lambda a, v: a.text if v else f"not {a.text}" if " " in a.text else f"{a.text} = 0"
        out = []
        for _, *three in found[:limit]:
            # The condition that reads best as a conclusion goes last.
            (_, a, v), (_, b, w), (_, c, x) = sorted((rows[k] for k in three), key=lambda r: (" " not in r[1].text, r[2]))
            out.append(Fact(implies([a.term if v else no(a.term), b.term if w else no(b.term)], no(c.term) if x else c.term),
                            f"{said(a, v)} and {said(b, w)} -> {said(c, not x)}", rank=2))
        return out

    def invariants(self, limit=240):
        if not self.rows:
            return []
        out = []
        for i in self.registers:
            out += self.ranges(i)
        out += self.relations()
        atoms = self.atoms(self.registers)[:160]
        out += self.counts(atoms)
        atoms += self.equalities(self.registers)
        self.basis, self.limit = atoms, limit
        same, maybe = self.logic(atoms, limit)
        return out + same + maybe + self.triples(atoms)

    def further(self):
        """Many more guesses, for a design in which the first ones leave something open."""
        atoms = self.basis
        flags = [a for a in atoms if self.width[a.about[0]] == 1]
        few = [a for a in atoms if self.width[a.about[0]] < STATES and a.about[1] is not None]
        return self.logic(atoms, self.limit, rare=20000)[1] + self.between(flags, self.pieces(self.registers)) + \
            self.triples(few, 1500, least=.05) + self.mirrors(atoms)

    def conditions_for(self, prover, goals, limit=220):
        """Conditions on the registers behind some goals, the nearest first, and the set of all samples."""
        near, k = [], 3
        for depth in range(1, k+1):
            parts = prover.cone([(depth-1, f.term) for f in goals], depth)
            near += [i for i, _ in parts[0]["free"] if i in self.kind and i in self.columns and i not in near]
        near = [i for i in near if self.width[i] <= WIDE and len(set(self.columns[i])) > 1]
        out, seen = [], set()
        single = []
        for i in near:
            if 1 < self.width[i] <= 8 and len(set(self.columns[i])) > 8:
                for j in range(self.width[i]):
                    m = bits([v >> j & 1 for v in self.columns[i]])
                    single.append(Atom(("slice", 1, j, self.w(i)), f"{self.name[i]}[{j}]", m, (i, -1-j)))
        for a in self.atoms(near, 16) + self.equalities(near) + single:
            if 0 < a.mask.bit_count() < self.n and a.mask not in seen:
                seen.add(a.mask)
                out.append(a)
        return out[:limit], (1 << self.n)-1

    def assertions(self):
        """The assertions of the source."""
        out, trees = [], {i: e.tree for i, e in self.c.bindings["outputs"]}
        gates = {r["id"] for r in self.c.info["events"]}
        for i, _ in self.sim.outputs:
            if self.checks.get(self.name[i]) == "assert":
                out.append(Fact(self.w(i), self.name[i], rank=ASSERTED))
                t = trees[i]
                if t[:3] == ("bin", 1, "or") and t[3][0] == "inv" and t[3][2][0] == "input" and t[3][2][2] in gates:
                    # The stronger statement for all samples is often easier to preserve.
                    out.append(Fact(t[4], f"{self.name[i]} also between clock edges", rank=4))
        return out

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

    def explain(self, forms, literals, room, target, each, quiet=(), step=False, before="", route=None):
        """Guarded facts "conditions -> target = form" that together cover most samples.
        `before` states the conditions in `quiet`."""
        n, mine, covered = room.bit_count(), [], 0
        def state(guard, term, text):
            terms = [a.term if v else no(a.term) for a, v in guard]
            if step:
                terms = [shifted(t, 2, 0) for t in terms]
            said = " and ".join(x for x in (before, self.say(guard)) if x)
            return Fact(implies([*quiet, *terms], eq(target[0], term)), (said + " -> " if said else "") + f"{target[1]} = {text}", step)
        forms = [f for f in forms if (f[2] & room).bit_count() > 4]
        # Collect rules for the forms that explain most changes, then take the best rules.
        same = next((f[2] for f in forms if f[1] + "'" == target[1]), 0)
        forms.sort(key=lambda f: (f[2] != same, -(f[2] & room & ~same).bit_count() * (.5 if "{" in f[1] else 1), len(f[1])))
        part = {(id(a), v): g for g, a, v in literals}
        rules = []
        for term, text, goal in forms[:16]:
            for guard in self.guards(goal & room, literals, room):
                m = room
                for a, v in guard:
                    m &= part[id(a), v]
                # Unusual forms, and conditions on the old value itself, need more support.
                worth = (.55 if "{" in text else .7 if "~" in text else .9 if text[0].isdigit() else 1) * (1-.2*len(guard))
                if any(a.about[0] == target[2] for a, _ in guard):
                    worth *= .6
                rules.append((m, guard, term, text, worth))
        while rules and len(mine) < each and (room & ~covered).bit_count() * 50 >= n:
            best = max(rules, key=lambda r: (r[0] & ~covered).bit_count() * r[4])
            if (best[0] & ~covered).bit_count() * 60 < n:
                break
            rules.remove(best)
            covered |= best[0]
            mine.append(state(best[1], best[2], best[3]))
        mine = mine[:each]
        if route and (room & ~covered).bit_count() * 50 > n:
            for guard, term, text, _ in self.routing(*route, literals, room, covered):
                mine.append(state(guard, term, text))
        return mine

    def conditions(self):
        """Conditions on inputs, registers, named wires and outputs."""
        skip = {i for i, _ in self.resets}
        wires = [i for i in [*self.inputs, *self.named, *self.registers, *self.outputs] if i not in skip]
        ones = [i for i in wires if self.width[i] == 1]
        wide = [i for i in self.registers if self.width[i] > 1]
        some = [i for i in wires if 1 < self.width[i] <= STATES and i not in self.kind]
        ones = [*self.events, *ones]
        return self.atoms(ones[:70]) + self.fields(wires) + self.atoms(wide[:40]) + self.atoms(some[:12]) + \
            self.equalities([*self.registers, *self.inputs], 16)

    def fields(self, wires, limit=48):
        """Conditions that a part of a word has a value that the design compares it with."""
        out = []
        for i in wires:
            for low, n, v in self.sim.patterns.get(i, ())[:24]:
                w, col = self.width[i], self.columns[i]
                if n == w and w <= STATES:
                    continue
                m = bits([x >> low & (1 << n)-1 == v for x in col])
                if self.n*.005 < m.bit_count() < self.n*.99:
                    whole = n == w
                    t = self.w(i) if whole else ("slice", n, low, self.w(i))
                    name = self.name[i] if whole else f"{self.name[i]}[{low+n-1}:{low}]" if n > 1 else f"{self.name[i]}[{low}]"
                    out.append(Atom(eq(t, const(n, v)), f"{name} = {number(v)}", m, (i, low, v)))
        return out[:limit]

    def routing(self, target, sources, literals, room, covered, limit=6):
        """Bitwise wiring: every bit of the target copies some source bit while a condition holds.
        Gives (condition, term, text, samples). Sources are (term, text, values, width)."""
        w, n = target[0], len(target[1])
        want = [bits([v >> k & 1 for v in target[1]]) for k in range(w)]
        have = []
        for t, name, col, v in sources:
            for k in range(v):
                have.append((bits([x >> k & 1 for x in col]), t, name, k, v))
            if v == 1:
                have.append((have[-1][0] ^ (1 << n)-1, no(t), f"~{name}", 0, 1))
        out, full = [], (1 << n)-1
        open_ = lambda x: (x[0] & room & ~covered).bit_count()
        singles = sorted((x for x in literals if open_(x) >= max(8, n // 60)), key=lambda x: -open_(x))
        cases = [x for x in singles if x[1].term[0] == "cmp" and x[2]][:14]
        regions = [(full, ())] + [(g, ((a, v),)) for g, a, v in singles[:40]]
        regions += [(g & h, ((a, v), (b, u))) for g, a, v in cases for h, b, u in singles[:24] if b.about[0] != a.about[0]]
        for g, guard in regions:
            region = g & room
            if len(out) >= limit or (region & ~covered).bit_count() < max(8, n // 60):
                continue
            wires, previous, random_ = [], None, 0
            for k in range(w):
                m = want[k] & region
                if m == 0 or m == region:
                    choice = (None, None, int(m != 0), 1)
                    # A constant continues a source slice only if the source says the same.
                    if previous and previous[0] is not None and previous[2]+1 < previous[3]:
                        nxt = have[previous[4]+1]
                        if nxt[0] & region == m:
                            choice = (nxt[1], nxt[2], nxt[3], nxt[4], previous[4]+1)
                else:
                    random_ += 1
                    choice = None
                    if previous and previous[0] is not None and previous[2]+1 < previous[3] and \
                            have[previous[4]+1][0] & region == m:
                        nxt = have[previous[4]+1]
                        choice = (nxt[1], nxt[2], nxt[3], nxt[4], previous[4]+1)
                    else:
                        for p, (b, t, name, j, width) in enumerate(have):
                            if b & region == m:
                                choice = (t, name, j, width, p)
                                break
                    if choice is None:
                        break
                wires.append(choice)
                previous = choice if choice[0] is not None else None
            if len(wires) < w or random_ < min(2, w):
                continue
            parts, k = [], 0
            while k < w:
                t, name, j = wires[k][:3]
                e = k+1
                if t is None:
                    value = j
                    while e < w and wires[e][0] is None:
                        value |= wires[e][2] << e-k
                        e += 1
                    parts.append((const(e-k, value), f"{e-k}'d{value}"))
                else:
                    while e < w and wires[e][0] is t and wires[e][2] == j+e-k:
                        e += 1
                    whole = wires[k][3] == e-k
                    parts.append((t if whole else ("slice", e-k, j, t),
                                  name if whole else f"{name}[{j+e-k-1}:{j}]" if e-k > 1 else f"{name}[{j}]"))
                k = e
            if len(parts) > 8:
                continue
            term = parts[0][0]
            for t, _ in parts[1:]:
                term = ("cat", term[1]+t[1], t, term)
            text = parts[0][1] if len(parts) == 1 else "{" + ", ".join(x for _, x in reversed(parts)) + "}"
            out.append((guard, term, text, region))
            covered |= region
        return out

    def memories(self):
        """Memories as (wire, words, word width) that are small enough to compare."""
        return [(r["id"], r["words"], r["word_width"]) for r in self.c.info["registers"]
                if r["kind"] == "$mem_v2" and r["width"] <= 1024 and r["words"] & (r["words"]-1) == 0]

    def word_at(self, i, words, w, address):
        """One word of a memory, as a term."""
        total = self.width[i]
        a = self.w(address) if type(address) is int else address
        n = a[1]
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
        calm = [k for k in self.pairs if all(self.columns[i][k] != v for i, v in self.resets)]
        base, before = [], ""
        if self.resets and len(calm) >= 20:
            base = [no(shifted(self.w(i), 2, 0)) if v else shifted(self.w(i), 2, 0) for i, v in self.resets]
            before = " and ".join(f"{self.name[i]} = {1-v}" for i, v in self.resets)
        else:
            calm = self.pairs
        settings, skip = {}, {i for i, _ in self.resets}
        def setting(event):
            """Samples of interest for registers of one clock, and the conditions of all samples."""
            if event not in settings:
                now, quiet, said = calm, list(base), before
                if event is not None:
                    now = [k for k in calm if self.columns[event][k]]
                    quiet.append(shifted(self.w(event), 2, 0))
                    said = " and ".join(x for x in (before, self.name[event]) if x)
                room = (1 << len(now))-1
                def pick(mask):
                    data = bin(mask)[:1:-1].ljust(self.n, "0")
                    return int("".join(data[k] for k in reversed(now)) or "0", 2)
                settings[event] = (now, quiet, said, room, self.literals(self.conditions(), pick, room) if now else [])
            return settings[event]
        out, ruled, following = [], set(), {i: e.tree for i, e in self.c.bindings["next"]}
        for i in self.kind:
            if self.kind[i] not in ("$mem_v2", "$previous") and self.width[i] <= 1024:
                rules, whole = self.paths.rules(shifted(self.w(i), 2, 1), self.name[i]+"'", following[i], True)
                out += rules
                if whole and len(rules) < 9:
                    ruled.add(i)
        limit += len(out)
        for i in [*self.registers, *(m[0] for m in self.memories() if m[0] not in self.registers), *self.outputs]:
            if len(out) >= limit:
                break
            w, col, name = self.width[i], self.columns[i], self.name[i]
            if len(set(col)) < 2 or i in ruled:
                continue
            now, quiet, before_, room, literals = setting(self.event.get(i))
            if len(now) < 20:
                continue
            n = len(now)
            mask, x, y = (1 << w)-1, shifted(self.w(i), 2, 0), shifted(self.w(i), 2, 1)
            old, new = [col[k] for k in now], [col[k+1] for k in now]
            if i in self.event:
                # Without any clock event the register keeps its value.
                still = [*base, *(no(shifted(self.w(e), 2, 0)) for e in sorted(self.events))]
                out.append(Fact(implies(still, eq(y, x)), " and ".join(x for x in (before, "no clock edge") if x)
                                + f" -> {name}' = {name}", True))
            if i not in self.kind:
                forms = [(x, name, bits([a == b for a, b in zip(old, new)]))]
                out += self.explain(forms, literals, room, (y, name+"'", i), 3, quiet, True, before_)
                continue
            if self.kind[i] == "$mem_v2":
                forms = [(x, name, bits([a == b for a, b in zip(old, new)]))]
                out += self.explain(forms, literals, room, (y, name+"'", i), 3, quiet, True, before_)
                out += self.writing(i, now, literals, room, quiet, before_)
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
                ones = [j for j in [*self.inputs, *self.registers, *self.named] if self.width[j] == 1 and
                        j not in skip and len(set(self.columns[j])) > 1][:12]
                for j in [None, *ones]:
                    b = [self.columns[j][k] for k in now] if j is not None else [0]*n
                    z = shifted(self.w(j), 2, 0) if j is not None else const(1, 0)
                    said = self.name[j] if j is not None else "0"
                    forms.append((("cat", w, ("slice", w-1, 0, x), z), f"{{{name}[{w-2}:0], {said}}}",
                                  bits([a << 1 & mask | c == d for a, c, d in zip(old, b, new)])))
                    forms.append((("cat", w, z, ("slice", w-1, 1, x)), f"{{{said}, {name}[{w-1}:1]}}",
                                  bits([a >> 1 | c << w-1 == d for a, c, d in zip(old, b, new)])))
            route = None
            if 1 < w <= 72:
                wires = [(shifted(self.w(j), 2, 0), self.name[j], [self.columns[j][k] for k in now], self.width[j])
                         for j in [i, *self.inputs, *self.registers, *self.named, *self.outputs] if len(set(self.columns[j])) > 1]
                route = ((w, new), wires[:60])
            out += self.explain(forms, literals, room, (y, name+"'", i), each, quiet, True, before_, route)
        return out[:limit]

    def writing(self, i, now, literals, room, quiet, before):
        """Which word of a memory changes, and to what."""
        words, w = next(((a, b) for k, a, b in self.memories() if k == i), (0, 0))
        if not words or w & (w-1):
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
            out += self.explain(forms, literals, room, (target, f"{self.name[i]}'[{self.name[j]}]", i), 3, quiet, True, before)
        return out[:6]

    @staticmethod
    def mixed(t, memory):
        if t[0] == "input":
            return ("input", t[1], 2*t[2] + (t[2] == memory))
        if t[0] == "lit":
            return t
        return tuple(Miner.mixed(x, memory) if type(x) is tuple else x for x in t)

    # Queues

    def spelled(self, t, limit=400):
        """A term over wires that have a name, or None if it gets long."""
        room = [limit]
        def go(t):
            room[0] -= 1
            if room[0] < 0:
                raise OverflowError
            if t[0] == "input":
                return t if t[2] in self.width else go(self.gates[t[2]])
            if t[0] == "lit":
                return t
            return tuple(go(x) if type(x) is tuple else x for x in t)
        try:
            return go(t)
        except OverflowError:
            return None

    def flag(self, ones, now, want):
        """A wire, or two of them, with the given values."""
        want, full = bits(want), (1 << len(now))-1
        have = [(j, bits([self.columns[j][k] for k in now])) for j in ones]
        for j, m in have:
            if m == want:
                return self.w(j), self.name[j]
        for j, m in have:
            if m == full ^ want:
                return no(self.w(j)), f"not {self.name[j]}"
        literals = [(self.w(j), self.name[j], m) for j, m in have] + [(no(self.w(j)), f"not {self.name[j]}", full ^ m) for j, m in have]
        literals = [x for x in literals if x[2] & want == want][:60]
        for k, a in enumerate(literals):
            for b in literals[k+1:]:
                if a[2] & b[2] == want:
                    return ("bin", 1, "and", a[0], b[0]), f"{a[1]} and {b[1]}"
        return None

    def carries(self, w, now, want, out=False):
        """A word made of wires that has the given values at the given samples, as (term, text)."""
        order = [*self.outputs, *self.named, *self.registers] if out else [*self.inputs, *self.named, *self.registers]
        for j in order:
            if self.width[j] == w and all(self.columns[j][k] == v for k, v in zip(now, want)):
                return self.w(j), self.name[j]
        places = {}
        for j in order:
            col = [self.columns[j][k] for k in now]
            for b in range(self.width[j]):
                places.setdefault(bits([v >> b & 1 for v in col]), []).append((j, b))
        need, parts, at = [bits([v >> b & 1 for v in want]) for b in range(w)], [], 0
        while at < w and len(parts) < 9:
            best = (0, None)
            for j, b in places.get(need[at], ())[:200]:
                n = 1
                while at+n < w and b+n < self.width[j] and (j, b+n) in places.get(need[at+n], ()):
                    n += 1
                best = max(best, (n, (j, b)), key=lambda x: x[0])
            if not best[0]:
                n = 0
                while at+n < w and need[at+n] == need[at] and need[at] in (0, (1 << len(now))-1):
                    n += 1
                if not n:
                    return None
                v = (1 << n)-1 if need[at] else 0
                parts.append((const(n, v), f"{n}'h{v:x}"))
                at += n
                continue
            n, (j, b) = best
            whole = n == self.width[j]
            parts.append((self.w(j) if whole else ("slice", n, b, self.w(j)),
                          self.name[j] if whole else f"{self.name[j]}[{b+n-1}:{b}]" if n > 1 else f"{self.name[j]}[{b}]"))
            at += n
        if at < w:
            return None
        t = parts[0][0]
        for x, _ in parts[1:]:
            t = ("cat", x[1]+t[1], x, t)
        return t, "{" + ", ".join(text for _, text in reversed(parts)) + "}"

    def visible(self, limit=160):
        """How the outputs and named wires of a sample depend on registers and inputs."""
        if not self.rows:
            return []
        out, full = [], (1 << self.n)-1
        for i in self.outputs:
            if len(set(self.columns[i])) == 1 or self.width[i] > 1:
                out += self.ranges(i)[:3]
        ruled = set()
        for i in [*self.outputs, *self.named]:
            tree = self.shows.get(i) or self.gates.get(i)
            if tree is not None:
                rules, whole = self.paths.rules(self.w(i), self.name[i], tree, False)
                out += rules
                if whole and len(rules) < 5:
                    ruled.add(i)
        limit += len(out)
        sources = [*self.registers, *self.inputs]
        atoms = [a for a in self.conditions() if a.about[0] in self.kind or a.about[0] in self.inputs]
        atoms += self.atoms([i for i, _ in self.resets]) + self.orders(sources)
        literals = self.literals(atoms, lambda m: m, full)
        by_mask = {}
        for g, a, v in literals:
            by_mask.setdefault(g, (a, v))
        for i in [*self.outputs, *self.named]:
            w, col = self.width[i], self.columns[i]
            if len(set(col)) < 2 or len(out) >= limit or i in ruled:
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
            route = None
            if w <= 72:
                wires = [(self.w(j), self.name[j], self.columns[j], self.width[j]) for j in sources if len(set(self.columns[j])) > 1]
                route = ((w, col), wires[:60])
            out += self.explain(forms, literals, full, (self.w(i), self.name[i], i), 6, route=route)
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

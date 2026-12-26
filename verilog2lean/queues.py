"""Look for queues in random runs.

A queue is a way to read a list of words from the state, such that each cycle at
most one word enters at the back and at most one leaves at the front. The search
tries readings of the buffers of a circuit and keeps one that fits all samples:

* a ring, where the first word lies at a position that moves by one, or
* a line, where the state itself holds the words in order, with or without a
  shift at each push or pop, or an output register in front of a ring.

`laws` gives the conditions of Verilog2Lean/Queue.lean for a reading. The solver
and Lean decide whether they hold."""
from itertools import chain
import re

from .clock import clock
from .mine import Fact, bits, const, eq, no, shifted

LINE = 16       # Most words of a line, where every word depends on every other.


def laws(q):
    """The facts that make a queue, exactly as Queue.laws in Lean writes them."""
    c, a, cells = q["count"][1], q["front"][1], q["cells"]
    n, m, w = len(cells), c+a+2, q["out"][1]
    f = lambda k, t: shifted(t, 2, k)
    wide = lambda t: ("zext", m, t)
    imp = lambda x, y: ("bin", 1, "or", ("inv", 1, x), y)
    same = lambda x, y: ("cmp", 1, "eq", x, y)
    plus = lambda x, y: ("bin", m, "add", x, y)
    number = lambda v: ("lit", m, v)
    cell = lambda i: cells[i] if i < n else ("lit", w, 0)
    live, count, front, put, take, data = q["live"], q["count"], q["front"], q["put"], q["take"], q["data"]
    empty = same(f(0, count), ("lit", c, 0))
    shown = f(q["delay"], q["out"])
    out = [Fact(("cmp", 1, "ule", wide(count), number(n)), f"{q['name']} <= {n}"),
           Fact(imp(f(0, live), same(plus(wide(f(1, count)), wide(f(0, take))), plus(wide(f(0, count)), wide(f(0, put))))),
                "the count is right", True),
           Fact(("bin", 1, "or", f(0, live), same(f(1, count), ("lit", c, 0))), "a stopped queue is empty", True),
           Fact(imp(f(0, live), imp(f(0, take), imp(empty, same(shown, f(0, data))))), "a word may pass through", True)]
    if not q["ring"]:
        out.append(Fact(imp(f(0, live), imp(f(0, take), imp(("inv", 1, empty), same(shown, f(0, cell(0)))))), "the first word leaves", True))
        for j in range(n):
            out.append(Fact(imp(f(0, live), imp(("cmp", 1, "ult", number(j), wide(f(1, count))), same(f(1, cell(j)), (
                "mux", w, same(wide(f(0, count)), ("mux", m, f(0, take), number(j+1), number(j))), f(0, data),
                ("mux", w, f(0, take), f(0, cell(j+1)), f(0, cell(j))))))), f"word {j} is right", True))
        return out
    out += [Fact(("cmp", 1, "ult", wide(front), number(n)), f"{q['position']} < {n}"),
            Fact(imp(f(0, live), ("bin", 1, "or",
                 same(wide(f(1, front)), plus(wide(f(0, front)), wide(f(0, take)))),
                 same(plus(wide(f(1, front)), number(n)), plus(wide(f(0, front)), wide(f(0, take)))))), "the front moves", True)]
    end = plus(wide(f(0, front)), wide(f(0, count)))
    for i, x in enumerate(cells):
        out.append(Fact(imp(f(0, live), same(f(1, x), ("mux", w, ("bin", 1, "and", f(0, put), ("bin", 1, "or",
            same(end, number(i)), same(end, number(i+n)))), f(0, data), f(0, x)))), f"cell {i} keeps its word", True))
    for i, x in enumerate(cells):
        out.append(Fact(imp(f(0, live), imp(f(0, take), imp(("inv", 1, empty), imp(same(wide(f(0, front)), number(i)),
            same(shown, f(0, x)))))), f"cell {i} shows when it leaves", True))
    return out


class Reading:
    """Values that a term has in the samples."""
    def __init__(self, term, values, name, extra=(), low=None):
        self.term, self.values, self.name, self.extra, self.low = term, values, name, list(extra), low


class Finder:
    def __init__(self, miner, seconds=6, limit=4):
        self.m, self.limit, self.stop = miner, limit, clock() + seconds
        self.w, self.name, self.columns, self.width = miner.w, miner.name, miner.columns, miner.width
        self.ones = [j for j in dict.fromkeys([*miner.inputs, *miner.named, *miner.registers, *miner.outputs])
                     if self.width[j] == 1 and j not in {j for j, _ in miner.resets}]
        self.following = {i: miner.spelled(e.tree) for i, e in miner.c.bindings["next"] if self.width[i] <= 16}

    def late(self):
        return clock() > self.stop

    def find(self):
        out, seen = [], set()
        if len(self.m.pairs) < 40:
            return out
        lives = self.lives()
        def look(buffers):
            for name, words, w, cells, columns, _ in buffers:
                if len(out) >= self.limit or self.late():
                    return
                if name in seen or w == 1 and out:
                    continue    # Single bits often follow the real queue.
                still, moves = self.motion(columns, lives)
                q = still and self.ring(name, words, w, cells, columns, still) or moves and self.line(name, words, w, cells, columns, moves)
                if q:
                    out.append(q)
                    seen.add(name)
        buffers = sorted(self.buffers(), key=lambda x: x[2] == 1)
        look(b for b in buffers if b[5])
        if not out:
            q = self.loose(lives)
            out += [q] if q else []
        if not out:
            look(b for b in buffers if not b[5])
        return out

    def motion(self, columns, lives):
        """The conditions under which at most one cell changes at a time, as in a ring, and those
        under which all cells but one keep a word or take that of a neighbor, as in a line."""
        n, rows = len(columns), list(zip(*columns))
        ring, line = {}, {}
        for k in self.m.pairs:
            a, b = rows[k], rows[k+1]
            if a == b:
                continue
            ring[k] = sum(x != y for x, y in zip(a, b)) < 2
            line[k] = ring[k] or sum(b[j] != a[j] and (j == 0 or b[j] != a[j-1]) and (j+1 == n or b[j] != a[j+1]) for j in range(n)) < 2
        good = lambda table: [x for x in lives if all(table.get(k, True) for k in x[2])]
        return (good(ring), good(line)) if ring else ([], [])

    # What to look at

    def lives(self):
        """Conditions under which a queue may run: no reset, and perhaps some other input inactive."""
        m = self.m
        calm = [k for k in m.pairs if all(self.columns[j][k] != v for j, v in m.resets)]
        base = [no(self.w(j)) if v else self.w(j) for j, v in m.resets]
        spoken = [f"{self.name[j]} = {1-v}" for j, v in m.resets]
        out, clock = [(base, spoken, calm)], sorted(m.events)
        if len(clock) < 2:
            # Another input may empty the queue too, at a clock edge.
            def stops(j, v):
                t = self.w(j) if v else no(self.w(j))
                return no(("bin", 1, "and", self.w(clock[0]), t) if clock else t), f"{self.name[j]} = {1-v}"
            inputs = [x for x in m.inputs if x in self.ones]
            named = [x for x in inputs if re.search(r"flush|clear|clr|reset|rst|init", self.name[x], re.I)]
            single = [((j, v),) for v in (1, 0) for j in [*named, *(x for x in inputs[:12] if x not in named)]]
            for group in single + [((a, 1), (b, 1)) for n, a in enumerate(named[:5]) for b in named[n+1:5]]:
                keep = [k for k in calm if clock and not self.columns[clock[0]][k] or all(self.columns[j][k] != v for j, v in group)]
                more = [stops(j, v) for j, v in group]
                out.append((base + [t for t, _ in more], spoken + [x for _, x in more], keep))
        rows = []
        for running, said, now in out:
            if len(now) >= 40:
                still = set(now)
                rows.append((running, said, now, [k for k in m.pairs if k not in still]))
        return rows

    def buffers(self):
        """Possible buffers, as (name, words, word width, cells, their values, sure): memories,
        numbered registers of equal width, and, less sure, wide registers cut into equal parts."""
        rows, groups = {r["id"]: r for r in self.m.c.info["registers"]}, {}
        def cut(i, words, w, sure=False):
            col, mask = self.columns[i], (1 << w)-1
            return (self.name[i], words, w, [("slice", w, k*w, self.w(i)) for k in range(words)],
                    [[v >> k*w & mask for v in col] for k in range(words)], sure)
        for i, r in rows.items():
            if r["kind"] == "$mem_v2" and 1 < r["words"] <= 128 and r["width"] <= 4096:
                yield cut(i, r["words"], r["word_width"], True)
            elif r["kind"] not in ("$mem_v2", "$previous"):
                m = re.fullmatch(r"(.*?)\[?(\d+)(?::(\d+))?\]?(\D*)", self.name[i])
                if m:
                    low = int(m[3]) if m[3] else int(m[2])
                    groups.setdefault((m[1], m[4], r["width"], bool(m[3])), {})[low // (r["width"] if m[3] else 1)] = i
        for (name, end, w, _), group in groups.items():
            if 2 <= len(group) <= 64 and sorted(group) == list(range(len(group))) and w*len(group) <= 4096:
                ids = [group[k] for k in range(len(group))]
                yield name.rstrip("[_.")+end, len(ids), w, [self.w(i) for i in ids], [self.columns[i] for i in ids], True
        sizes = {1 << self.width[j] >> d for j in self.m.registers if self.width[j] < 8 for d in (0, 1)}
        for i, r in rows.items():
            if r["kind"] not in ("$mem_v2", "$previous") and r["width"] <= 4096:
                for words in sorted(x for x in sizes if 2 <= x <= 64 and r["width"] % x == 0):
                    yield cut(i, words, r["width"]//words)

    def positions(self, words):
        """Readings of registers as a position in a ring."""
        a, out = max(1, (words-1).bit_length()), []
        for j in self.m.registers:
            n, col = self.width[j], self.columns[j]
            if a <= n <= 16:
                low = self.w(j) if n == a else ("slice", a, 0, self.w(j))
                values = [v & (1 << a)-1 for v in col]
                if max(values) < words and len(set(values)) > 1:
                    out.append(Reading(low, values, self.name[j], low=j))
            if n == words > 2 and len(set(col)) > 1 and all(v and not v & v-1 for v in col):
                t = None
                for b in range(a):
                    bit = None
                    for k in range(words):
                        if k >> b & 1:
                            here = ("slice", 1, k, self.w(j))
                            bit = here if bit is None else ("bin", 1, "or", bit, here)
                    t = bit if t is None else ("cat", b+1, bit, t)
                hot = Fact(eq(self.w(j), ("bin", n, "shl", const(n, 1), ("zext", n, t) if n >= a else t)), f"{self.name[j]} has one 1")
                out.append(Reading(t, [v.bit_length()-1 for v in col], self.name[j], [hot], low=j))
        return out

    def counts(self, words):
        """Readings of the state as a number of words."""
        a, out, m = max(1, (words-1).bit_length()), [], self.m
        for j in dict.fromkeys([*m.registers, *m.named, *m.outputs]):
            n, col = self.width[j], self.columns[j]
            if n <= a+3 and 1 < max(col) <= words:
                out.append(Reading(self.w(j), col, self.name[j]))
            if a < n <= a+3 and max(col) == words and min(col) < words-1:
                out.append(Reading(("bin", n, "sub", const(n, words), self.w(j)), [words-v for v in col], f"{words} - {self.name[j]}"))
        return out

    def distances(self, words, r, positions):
        """The distance from the front to another position, as a number of words."""
        a, m = max(1, (words-1).bit_length()), self.m
        for p in positions:
            if p.low == r.low:
                continue
            n = self.width[p.low]
            if n == self.width[r.low] and p.term[0] != "cat" and r.term[0] != "cat" and n > a:
                values = [x - y & (1 << n)-1 for x, y in zip(self.columns[p.low], self.columns[r.low])]
                if max(values) <= words:
                    yield Reading(("bin", n, "sub", self.w(p.low), self.w(r.low)), values, f"{p.name} - {r.name}")
            values = [(x-y) % words for x, y in zip(p.values, r.values)]
            if 1 << a == words:
                t = ("bin", a, "sub", p.term, r.term)
            else:
                t = ("mux", a, ("cmp", 1, "ult", p.term, r.term), ("bin", a, "sub", ("bin", a, "add", p.term, const(a, words % (1 << a))), r.term),
                     ("bin", a, "sub", p.term, r.term))
            same = [k for k, v in enumerate(values) if not v]
            yield Reading(t, values, f"{p.name} - {r.name}")
            # At equal positions, some flag tells an empty queue from a full one.
            for j in self.ones:
                if j in m.inputs:
                    continue
                here = {self.columns[j][k] for k in same}
                for full in (1, 0) if len(here) > 1 else ():
                    flag = self.w(j) if full else no(self.w(j))
                    size = ("mux", a+1, ("bin", 1, "and", eq(t, const(a, 0)), flag), const(a+1, words), ("zext", a+1, t))
                    yield Reading(size, [words if not v and self.columns[j][k] == full else v for k, v in enumerate(values)],
                                  f"{p.name} - {r.name} (or {words} if {'' if full else 'not '}{self.name[j]})")

    # A ring

    def ring(self, name, words, w, cells, columns, lives):
        positions, counts = self.positions(words), self.counts(words)
        a = max(1, (words-1).bit_length())
        fronts = [(p, cells, columns) for p in positions]
        if 1 << a == words:
            # A position that counts down is one that counts up in the reversed buffer.
            fronts += [(Reading(("inv", a, p.term), [words-1-v for v in p.values], p.name, p.extra, p.low), cells[::-1], columns[::-1]) for p in positions]
            # Some designs only keep the end and the number of words.
            for p in positions:
                for n in counts:
                    if n.term[1] >= a and n.term[0] == "input":
                        low = n.term if n.term[1] == a else ("slice", a, 0, n.term)
                        fronts.append((Reading(("bin", a, "sub", p.term, low), [(x-y) % words for x, y in zip(p.values, n.values)],
                                               f"{p.name} - {n.name}", p.extra), cells, columns))
        for running, said, now, dead in lives:
            for r, cells_, columns_ in fronts:
                if self.late():
                    return None
                pos = r.values
                if not all((pos[k+1] - pos[k]) % words < 2 for k in now):
                    continue
                gone = [int(pos[k+1] != pos[k]) for k in now]
                if not any(gone):
                    continue
                flipped = r.term[0] == "inv"
                others = [Reading(("inv", a, p.term), [words-1-v for v in p.values], p.name, p.extra, p.low) for p in positions] if flipped else positions
                # One reading at a time, since all of them can fill gigabytes.
                for n in chain(counts, self.distances(words, r, others) if r.low is not None else ()):
                    size = n.values
                    if any(not 0 <= size[k+1] + g - size[k] <= 1 for k, g in zip(now[:40], gone)):
                        continue        # Most candidates fail early.
                    came = [size[k+1] + g - size[k] for k, g in zip(now, gone)]
                    if not set(came) <= {0, 1} or not any(came) or max(size) < 2 or any(size[k+1] for k in dead):
                        continue
                    word = lambda k, j: columns_[(pos[k]+j) % words][k]
                    if not all(word(k+1, j) == word(k, j+g) for k, g in zip(now, gone) for j in range(min(size[k+1], size[k]-g))):
                        continue
                    q = self.finish(name, w, now, came, gone, n, word, running, said, r, cells_, True)
                    if q is None:
                        continue
                    q["extra"] = self.around(words, a, r, n, others, q)
                    stage = self.stage(name, words, w, q, r, n, word, lives)
                    return stage or q
        return None

    def around(self, words, a, r, n, positions, q):
        """Facts about the other registers of a ring, which its laws need as invariants."""
        out, m = [*r.extra], max(n.term[1], a) + 2
        wide = lambda t: ("zext", m, t)
        end = [(x+y) % words for x, y in zip(r.values, n.values)]
        total = ("bin", m, "add", wide(r.term), wide(n.term))
        for p in positions:
            if p.low != r.low and p.values == end:
                out += [Fact(("bin", 1, "or", eq(wide(p.term), total), eq(("bin", m, "add", wide(p.term), const(m, words)), total)),
                             f"{p.name} = ({r.name} + {n.name}) mod {words}"), *p.extra]
        def inside(k):
            back = ("bin", m, "sub", const(m, k), wide(r.term))
            return ("cmp", 1, "ult", ("mux", m, ("cmp", 1, "ult", const(m, k), wide(r.term)), ("bin", m, "add", back, const(m, words)), back), wide(n.term))
        full = lambda k: [int((k-x) % words < y) for x, y in zip(r.values, n.values)]
        for j in self.m.registers:
            if self.width[j] == words and [v & 1 for v in self.columns[j]] == full(0) and all(
                    [v >> k & 1 for v in self.columns[j]] == full(k) for k in range(1, words)):
                out += [Fact(eq(("slice", 1, k, self.w(j)), inside(k)), f"{self.name[j]}[{k}] <-> word in cell {k}") for k in range(words)]
        return out + self.flags(words, n)

    def flags(self, words, n):
        """How other registers relate to the number of words."""
        out, m = [], n.term[1] + 2
        wide = ("zext", m, n.term)
        for j in self.m.registers:
            if 1 < self.width[j] <= 16 and self.w(j) != n.term and list(self.columns[j]) == list(n.values):
                k = max(m, self.width[j])
                out.append(Fact(eq(("zext", k, self.w(j)), ("zext", k, n.term)), f"{self.name[j]} = {n.name}"))
        for j in self.m.registers:
            if self.width[j] != 1 or len(out) > 8:
                continue
            col = self.columns[j]
            for v, said in ((words, "full"), (0, "empty"), (words-1, "almost full")):
                for sign in (1, 0):
                    if all((x == v) == (c == sign) for x, c in zip(n.values, col)):
                        out.append(Fact(eq(self.w(j) if sign else no(self.w(j)), eq(wide, const(m, v))), f"{self.name[j]} = {sign} <-> {n.name} = {v}"))
            total = [x+c for x, c in zip(n.values, col)]
            if max(total) == words and max(n.values[k] for k in range(len(col)) if col[k]) == words-1 if any(col) else False:
                out.append(Fact(("cmp", 1, "ule", ("bin", m, "add", wide, ("zext", m, self.w(j))), const(m, words)), f"{n.name} + {self.name[j]} <= {words}"))
        return out

    # Words in a line

    def line(self, name, words, w, cells, columns, lives):
        if words > LINE or words*w > 1024:
            return None
        counts = self.counts(words) + self.sums(words)
        c = words.bit_length()
        for b in {0, w-1} if w > 2 else ():
            # A bit of each cell may say that the cell holds a word.
            t = ("zext", c, ("slice", 1, b, cells[0]))
            for x in cells[1:]:
                t = ("bin", c, "add", t, ("zext", c, ("slice", 1, b, x)))
            counts.append(Reading(t, [sum(v) for v in zip(*([x >> b & 1 for x in col] for col in columns))], f"the valid cells of {name}"))
        for n in counts:
            size = n.values
            straight = lambda k: [columns[j][k] for j in range(size[k])]
            pushed = lambda k: [columns[size[k]-1-j][k] for j in range(size[k])]
            for inside, build in ((straight, lambda: cells), (pushed, lambda: self.newest_first(n, cells))):
                q = self.fits(name, w, n, inside, build, lives)
                if q:
                    q["extra"] = self.flags(words, n)
                    return q
                if self.late():
                    return None
        return None

    def newest_first(self, n, cells):
        """Word j of a buffer that shifts at each push lies at the number of words minus j+1."""
        c, out = n.term[1], []
        for j in range(len(cells)):
            t = cells[0]
            for size in range(j+2, len(cells)+1):
                t = ("mux", t[1], eq(n.term, const(c, size & (1 << c)-1)), cells[size-1-j], t)
            out.append(t)
        return out

    def sums(self, words):
        """Numbers of words as sums of single bits."""
        if words > 8:
            return []
        bit = [j for j in self.m.registers if self.width[j] == 1]
        sets, c = [], words.bit_length()
        for j in self.m.registers:
            if self.width[j] == words:
                sets.append((self.name[j], [("slice", 1, k, self.w(j)) for k in range(words)], [v.bit_count() for v in self.columns[j]]))
        if words == 2:
            # Either bit may say that a word is there, or that none is.
            both = [(self.w(j) if v else no(self.w(j)), self.name[j] if v else f"(not {self.name[j]})", [int(x == v) for x in self.columns[j]])
                    for j in bit[:16] for v in (1, 0)]
            for x, a in enumerate(both):
                for b in both[x+1:]:
                    sets.append((f"{a[1]} + {b[1]}", [a[0], b[0]], [x+y for x, y in zip(a[2], b[2])]))
        out = []
        for name, terms, values in sets:
            t = ("zext", c, terms[0])
            for x in terms[1:]:
                t = ("bin", c, "add", t, ("zext", c, x))
            out.append(Reading(t, values, name))
        return out

    def loose(self, lives):
        """Two registers in front of each other, as in a skid buffer."""
        wide = {}
        for j in self.m.registers:
            if self.width[j] > 1:
                wide.setdefault(self.width[j], []).append(j)
        sums = [n for n in self.sums(2) + self.counts(2) if self.steps(n, lives)]
        for w, ids in sorted(wide.items(), reverse=True):
            for a in ids[:10]:
                for b in ids[:10]:
                    if a == b:
                        continue
                    for n in sums:
                        if self.late():
                            return None
                        q = self.fits(f"{self.name[a]}, {self.name[b]}", w, n, lambda k: [self.columns[x][k] for x in (a, b)][:n.values[k]],
                                      lambda: [self.w(a), self.w(b)], lives)
                        if q:
                            q["extra"] = self.order_of(n) + self.flags(2, n)
                            return q
        return None

    def steps(self, n, lives):
        """Whether the number changes by at most one, and falls to 0 when the queue stops."""
        v = n.values
        return len(set(v)) == 3 and any(all(abs(v[k+1]-v[k]) < 2 for k in now) and not any(v[k+1] for k in dead) for _, _, now, dead in lives)

    def order_of(self, n):
        """Of two valid bits, the second is set only with the first."""
        if n.term[0] != "bin":
            return []
        a, b = n.term[3][2], n.term[4][2]
        if a[1] != 1 or b[1] != 1:
            return []
        out = []
        for x, y in ((a, b), (b, a)):
            if all(not v or u for u, v in zip(self.values(x), self.values(y))):
                out.append(Fact(("bin", 1, "or", x, no(y)), "the second word needs a first"))
        return out

    def values(self, bit):
        if bit[0] == "inv":
            return [1-v for v in self.values(bit[2])]
        if bit[0] == "slice":
            return [v >> bit[2] & 1 for v in self.columns[bit[3][2]]]
        return self.columns[bit[2]]

    def stage(self, name, words, w, q, r, n, word, lives):
        """The ring together with a register that the word passes on its way out."""
        if q["delay"] != 1 or q["out"][0] != "input" or q["out"][2] not in self.width or words > 8:
            return None
        o, a = q["out"][2], r.term[1]
        def cell(j):
            """Word j of the ring as a choice over the front."""
            def pick(level, at):
                if level < 0:
                    return q["cells"][(at+j) % words] if at < words else ("lit", w, 0)
                bit = ("slice", 1, level, r.term) if a > 1 else r.term
                return ("mux", w, bit, pick(level-1, at | 1 << level), pick(level-1, at))
            return pick(a-1, 0)
        c = (words+1).bit_length()
        for v in self.ones:
            if v in self.m.inputs or self.late():
                continue
            on = self.columns[v]
            total = Reading(("bin", c, "add", ("zext", c, n.term), ("zext", c, self.w(v))) if n.term[1] <= c else
                            ("bin", c, "add", ("slice", c, 0, n.term), ("zext", c, self.w(v))),
                            [x+y for x, y in zip(n.values, on)], f"{n.name} + {self.name[v]}")
            inside = lambda k: ([self.columns[o][k]] if on[k] else []) + [word(k, j) for j in range(n.values[k])]
            build = lambda: [("mux", w, self.w(v), self.w(o) if j == 0 else cell(j-1), cell(j) if j < words else ("lit", w, 0)) for j in range(words+1)]
            whole = self.fits(f"{name} with {self.name[o]}", w, total, inside, build, lives)
            if whole:
                c1 = n.term[1] + 2
                whole["extra"] = q["extra"] + [Fact(("cmp", 1, "ule", ("zext", c1, n.term), const(c1, words)), f"{n.name} <= {words}"),
                                               Fact(("cmp", 1, "ult", ("zext", a+1, r.term), const(a+1, words)), f"{r.name} < {words}")]
                whole["inner"] = q
                return whole
        return None

    def fits(self, name, w, n, inside, build, lives):
        """Whether lists of words change like a queue."""
        size = n.values
        if max(size) < 2:
            return None
        for running, said, now, dead in lives:
            if any(size[k+1] for k in dead):
                continue
            came, gone, good = [], [], True
            for k in now:
                d = size[k+1] - size[k]
                if abs(d) > 1:
                    good = False
                    break
                x, y = inside(k), inside(k+1)
                stays, moves = y[:len(x)] == x[:len(y)], y[:len(x)-1] == x[1:]
                if d == 1 and stays:
                    move = (1, 0)
                elif d == -1 and moves:
                    move = (0, 1)
                elif d == 0 and stays != moves and x:
                    move = (0, 0) if stays else (1, 1)
                elif d == 0 and (stays or moves):
                    move = (None, None)
                else:
                    good = False
                    break
                came.append(move[0])
                gone.append(move[1])
            if not good or 1 not in came or 1 not in gone:
                continue
            word = lambda k, j: inside(k)[j]
            q = self.finish(name, w, now, came, gone, n, word, running, said, None, None, False)
            if q:
                q["cells"] = build()
                return q
        return None

    # The wires around a queue

    def finish(self, name, w, now, came, gone, n, word, running, said, r, cells, ring, exact=False):
        """Find the wires that announce, bring and show the words."""
        size, m = n.values, self.m
        # Only a clock edge moves words, so it is a part of both conditions.
        events = {m.event.get(j) for j in m.registers} - {None}
        event = min(events) if events else None
        at = [i for i, k in enumerate(now) if came[i] is not None and (event is None or self.columns[event][k])]
        if len(events) > 1 or len(at) < 30 or any((came[i] or gone[i]) for i in set(range(len(now))) - set(at) if came[i] is not None):
            return None
        put, take = [None if exact else self.flag([now[i] for i in at], [f[i] for i in at]) for f in (came, gone)]
        if ring:
            # If no wire says it, the next state tells exactly what happens.
            if take is None and r.low is not None and self.following.get(r.low):
                take = no(eq(self.following[r.low], self.w(r.low))), f"{r.name} moves"
            t, c = n.term, n.term[1]
            if put is None and take and t[0] == "input" and c+2 <= 16 and self.following.get(t[2]):
                more = ("bin", c+2, "add", ("zext", c+2, self.following[t[2]]), ("zext", c+2, take[0]))
                put = no(eq(more, ("zext", c+2, t))), f"{n.name} says so"
            elif put is None and t[0] == "bin" and t[3][0] == "input" and self.following.get(t[3][2]):
                put = no(eq(self.following[t[3][2]], t[3])), f"{self.name[t[3][2]]} moves"
        if put is None or take is None:
            return None
        if event is not None:
            put, take = [(("bin", 1, "and", self.w(event), t), text) for t, text in (put, take)]
            said = [*said, "counting clock edges"]
        enters = [(now[i], word(now[i]+1, size[now[i]+1]-1)) for i in at if came[i] and size[now[i]+1]]
        data = m.carries(w, [k for k, _ in enters], [v for _, v in enters]) if enters else None
        if data is None:
            return None
        leaves = [now[i] for i in at if gone[i] and size[now[i]]]
        front = [word(k, 0) for k in leaves]
        shown = [(m.carries(w, [k+d for k in leaves], front, True), d) for d in (0, 1)]
        shown = next(((x, d) for x, d in shown if x is not None), None)
        if shown is None:
            return None
        live = None
        for t in running:
            live = t if live is None else ("bin", 1, "and", live, t)
        text = (f"{name} is a queue: {data[1]} enters if {put[1]}, {shown[0][1]}{chr(39) if shown[1] else ''} leaves if {take[1]}, "
                f"in order, with {n.name} words inside" + (f" (while {' and '.join(said)})" if said else ""))
        again = (lambda: self.again(name, w, now, came, gone, n, word, running, said if event is None else said[:-1], r, cells)) if ring and not exact else None
        return dict(ring=ring, live=live or const(1, 1), count=n.term, name=n.name, cells=cells, front=r.term if ring else const(1, 0),
                    position=r.name if ring else "", put=put[0], take=take[0], data=data[0], out=shown[0][0], delay=shown[1], text=text,
                    extra=[], again=again)

    def flag(self, now, want):
        """A bit, or two of them, that announce a move."""
        found = self.m.flag(self.ones, now, want)
        if found:
            return found
        want, full = bits(want), (1 << len(now))-1
        rows = [(self.w(j), self.name[j], bits([self.columns[j][k] for k in now])) for j in self.ones]
        for j in [*self.m.named, *self.m.registers, *self.m.outputs]:
            if 1 < self.width[j] <= 32:
                rows += [(("slice", 1, b, self.w(j)), f"{self.name[j]}[{b}]", bits([self.columns[j][k] >> b & 1 for k in now]))
                         for b in {0, self.width[j]-1}]
        rows = [x for t, s, m in rows for x in ((t, s, m), (no(t), f"not {s}", full ^ m)) if x[2] & want == want][:80]
        for k, a in enumerate(rows):
            for b in rows[k:]:
                if a[2] & b[2] == want:
                    return (("bin", 1, "and", a[0], b[0]), f"{a[1]} and {b[1]}") if a is not b else (a[0], a[1])
        return None

    def again(self, *found):
        q = self.finish(*found, True, exact=True)
        if q:
            q["again"] = None
        return q

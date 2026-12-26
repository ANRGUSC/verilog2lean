"""Read short rules off the netlist: under which conditions a wire gets which value.

A register of an RTL design is a tree of choices, and each way through the tree is a rule such
as "rst = 0 and put -> wptr' = wptr + 1". This module follows the ways and writes each as a fact
over wires that have a name. A rule that needs too many conditions or too long a value is left
out. Random samples (mine.py) suggest shorter facts, but miss ways that they rarely take."""
from .mine import Fact, const, eq, implies, no, number, shifted

RULES = 48          # Most rules for one wire.
CONDITIONS = 7      # Most wires in the conditions of one rule.
WAYS = 8            # Most ways in which one bit gets a value.
LEAVES = 9          # Most wires in one value.
TEXT = 260          # Longest rule.


class Long(Exception):
    """More rules or conditions than anyone would read."""


def cut(t, low, w):
    """Some bits of a term, moved towards its wires."""
    if low == 0 and w == t[1]:
        return t
    tag = t[0]
    if tag == "lit":
        return const(w, t[2] >> low & (1 << w)-1)
    if tag == "slice":
        return cut(t[3], low+t[2], w)
    if tag == "cat":
        n = t[3][1]
        if low >= n:
            return cut(t[2], low-n, w)
        if low+w <= n:
            return cut(t[3], low, w)
        return join(cut(t[2], 0, low+w-n), cut(t[3], low, n-low))
    if tag in ("zext", "sext"):
        n = t[2][1]
        if low+w <= n:
            return cut(t[2], low, w)
        if tag == "zext":
            return const(w, 0) if low >= n else ("zext", w, cut(t[2], low, n-low))
        return ("slice", w, low, t)
    if tag == "inv":
        return ("inv", w, cut(t[2], low, w))
    if tag == "mux":
        return ("mux", w, t[2], cut(t[3], low, w), cut(t[4], low, w))
    if tag == "bin" and t[2] in ("and", "or", "xor"):
        return ("bin", w, t[2], cut(t[3], low, w), cut(t[4], low, w))
    if tag == "bin" and t[2] in ("add", "sub", "mul") and not low:
        return ("bin", w, t[2], cut(t[3], 0, w), cut(t[4], 0, w))
    return ("slice", w, low, t)


def join(high, low):
    """Two words side by side, as one part of a source word where they are neighbors."""
    if high[0] == low[0] == "lit":
        return const(high[1]+low[1], high[2] << low[1] | low[2])
    if high[0] == "slice":
        if low[0] == "slice" and high[3] == low[3] and high[2] == low[2]+low[1]:
            return cut(low[3], low[2], high[1]+low[1])
        if low == high[3] and high[2] == low[1]:
            return cut(low, 0, high[1]+low[1])
    return ("cat", high[1]+low[1], high, low)


def parts(t):
    """The parts of a word made of others, lowest first."""
    return parts(t[3]) + parts(t[2]) if t[0] == "cat" else [t]


def leaves(t):
    if t[0] == "input":
        return 1
    return sum(leaves(x) for x in t if type(x) is tuple)


class Paths:
    def __init__(self, miner):
        self.m, self.gates = miner, miner.gates
        self.name, self.width = miner.name, miner.width
        self.resets = {i for i, _ in miner.resets}

    # Terms over named wires

    def open(self, t):
        """The term with an unnamed gate at its top replaced by what it computes."""
        while True:
            if t[0] == "input" and t[2] not in self.name and t[2] in self.gates:
                t = self.gates[t[2]]
            elif t[0] == "slice" and t[3][0] == "input" and t[3][2] not in self.name and t[3][2] in self.gates:
                t = cut(self.gates[t[3][2]], t[2], t[1])
            elif t[0] == "slice":
                u = cut(t[3], t[2], t[1])
                if u == t:
                    return t
                t = u
            else:
                return t

    def spelled(self, t, room=None):
        """The term over named wires, or Long."""
        room = room or [60]
        room[0] -= 1
        if room[0] < 0:
            raise Long
        t = self.open(t)
        if t[0] in ("input", "lit"):
            if t[0] == "input" and t[2] not in self.name:
                raise Long
            return t
        t = tuple(self.spelled(x, room) if type(x) is tuple else x for x in t)
        if t[0] == "cat":
            return join(t[2], t[3])
        if t[0] == "inv" and t[2][0] == "inv":
            return t[2][2]
        if t[0] == "zext" and t[2][0] == "lit":
            return const(t[1], t[2][2])
        if t[0] == "slice":
            return cut(t[3], t[2], t[1])
        return t

    def say(self, t, inner=False):
        """The term in words."""
        tag, w = t[0], t[1]
        whole = lambda text: f"({text})" if inner else text
        if tag == "input":
            return self.name[t[2]]
        if tag == "lit":
            return number(t[2])
        if tag == "slice":
            u = t[3]
            read = self.memory(t)
            if read:
                return read
            bits = f"[{t[2]+w-1}:{t[2]}]" if w > 1 else f"[{t[2]}]"
            return self.say(u, True) + bits
        if tag == "cat":
            return "{" + ", ".join(f"{x[1]}'d{x[2]}" if x[0] == "lit" else self.say(x) for x in reversed(parts(t))) + "}"
        if tag == "zext":
            return self.say(t[2], inner)
        if tag == "sext":
            return f"signed({self.say(t[2])})"
        if tag == "inv":
            if w == 1 and t[2][0] == "cmp" and t[2][2] == "eq":
                return whole(f"{self.say(t[2][3], True)} != {self.say(t[2][4], True)}")
            return whole(f"not {self.say(t[2], True)}") if w == 1 else f"~{self.say(t[2], True)}"
        if tag == "mux":
            return f"({self.say(t[2])} ? {self.say(t[3])} : {self.say(t[4])})"
        a, b = self.say(t[3], True), self.say(t[4], True)
        if tag == "cmp":
            return whole(f"{a} {dict(eq='=', ult='<', ule='<=', slt='<', sle='<=')[t[2]]} {b}" + (" (signed)" if t[2][0] == "s" else ""))
        if t[2] in ("add", "sub") and t[4][0] == "lit" and w > 1 and t[4][2] >> w-1:
            return whole(f"{a} {'-' if t[2] == 'add' else '+'} {number((1 << w) - t[4][2])}")
        signs = {"and": "and" if w == 1 else "&", "or": "or" if w == 1 else "|", "xor": "^", "add": "+", "sub": "-", "mul": "*",
                 "shl": "<<", "lshr": ">>", "ashr": ">>>", "udiv": "/", "urem": "%", "sdiv": "/ (signed)", "srem": "% (signed)"}
        return whole(f"{a} {signs[t[2]]} {b}")

    def memory(self, t):
        """The text of a read of one word of a memory."""
        u = t[3]
        if t[2] or u[0] != "bin" or u[2] != "lshr" or u[3][0] != "input" or self.m.kind.get(u[3][2]) != "$mem_v2":
            return None
        v = u[4]
        while v[0] == "zext":
            v = v[2]
        if v[0] != "bin" or v[2] != "mul" or v[4] != const(v[1], t[1]):
            return None
        return f"{self.name[u[3][2]]}[{self.say(v[3])}]"

    # Conditions

    def literal(self, t, v):
        """One condition as (key, value, text, term). A comparison with a constant has the key (word, constant)."""
        t = self.spelled(t)
        if t[0] == "lit":
            return None if t[2] == v else False
        if t[0] == "inv":
            t, v = t[2], 1-v
        if leaves(t) > 6:
            raise Long
        text = self.say(t)
        key = (t[3], t[4][2]) if t[0] == "cmp" and t[2] == "eq" and t[4][0] == "lit" else (t, None)
        if v:
            said = text
        elif " " not in text:
            said = f"{text} = 0"
        elif t[0] == "cmp" and t[2] == "eq":
            said = f"not {text}"
        else:
            said = f"not ({text})"
        return key, v, said if v or said.startswith("not (") or " " not in text or t[0] == "cmp" else said, t if v else no(t)

    def ways(self, t, v, depth=0):
        """Lists of conditions, one of which holds whenever the bit t has the value v."""
        if depth > 40:
            raise Long
        t = self.open(t)
        tag = t[0]
        both = lambda x, y: self.product(x, y)
        def either(x, y):
            if len(x) + len(y) > WAYS:
                raise Long
            return x + [z for z in y if z not in x]
        if tag == "lit":
            return [[]] if t[2] == v else []
        if tag == "inv":
            return self.ways(t[2], 1-v, depth+1)
        try:
            if tag == "bin" and t[2] in ("and", "or"):
                join_ = both if (t[2] == "and") == bool(v) else either
                return join_(self.ways(t[3], v, depth+1), self.ways(t[4], v, depth+1))
            if tag == "mux":
                return either(both(self.ways(t[2], 1, depth+1), self.ways(t[3], v, depth+1)),
                              both(self.ways(t[2], 0, depth+1), self.ways(t[4], v, depth+1)))
            if tag == "cmp" and t[2] == "eq":
                a, b = self.open(t[3]), self.open(t[4])
                if a[0] == "lit":
                    a, b = b, a
                if b[0] == "lit":
                    return self.equal(a, b[2], v, depth)
        except Long:
            pass
        x = self.literal(t, v)
        return [[]] if x is None else [] if x is False else [[x]]

    def equal(self, a, c, v, depth):
        """Ways in which a word has a constant value, or another value for v = 0."""
        a = self.open(a)
        w = a[1]
        if w == 1:
            return self.ways(a, v if c else 1-v, depth+1)
        if a[0] == "lit":
            return [[]] if (a[2] == c) == bool(v) else []
        if a[0] == "zext":
            if c >> a[2][1]:
                return [] if v else [[]]
            return self.equal(a[2], c, v, depth+1)
        if a[0] == "inv":
            return self.equal(a[2], c ^ (1 << w)-1, v, depth+1)
        if a[0] == "cat" and len(parts(a)) < 17:
            out, low = [[]] if v else [], 0
            for x in parts(a):
                more = self.equal(x, c >> low & (1 << x[1])-1, v, depth+1)
                out = self.product(out, more) if v else out + more
                low += x[1]
            if len(out) > WAYS:
                raise Long
            return out
        if a[0] == "mux":
            out = self.product(self.ways(a[2], 1, depth+1), self.equal(a[3], c, v, depth+1)) + \
                self.product(self.ways(a[2], 0, depth+1), self.equal(a[4], c, v, depth+1))
            if len(out) > WAYS:
                raise Long
            return out
        x = self.literal(eq(a, const(w, c)), v)
        return [[]] if x is None else [] if x is False else [[x]]

    def product(self, xs, ys):
        out = []
        for x in xs:
            for y in ys:
                z = self.meet(x, y)
                if z is not None:
                    out.append(z)
        if len(out) > 2*WAYS:
            raise Long
        return out

    @staticmethod
    def meet(x, y):
        """All conditions of two lists, without repetition, or None if they exclude each other."""
        out = list(x)
        for new in y:
            (word, c), v = new[0], new[1]
            drop, skip = [], False
            for old in out:
                (other, d), u = old[0], old[1]
                if other != word:
                    continue
                if c == d:
                    if u != v:
                        return None
                    skip = True
                elif u and v:
                    return None
                elif u:
                    skip = True         # Another value is known already.
                elif v:
                    drop.append(old)
            if not skip:
                out = [z for z in out if z not in drop] + [new]
        return out

    def conditions(self, guard):
        """The conditions in words. Several values that a word does not have are listed together."""
        others, out = {}, []
        for (word, c), v, text, _ in guard:
            if c is not None and not v:
                others.setdefault(word, []).append(c)
        for (word, c), v, text, _ in guard:
            if c is None or v or len(others[word]) == 1:
                out.append(text)
            elif others[word][0] == c:
                out.append(f"{self.say(word, True)} not in {{{', '.join(map(number, sorted(others[word])))}}}")
        return " and ".join(out)

    # Values

    @staticmethod
    def copies(t):
        """The bit that a word repeats, or None."""
        bits = parts(t)
        if len(bits) > 1 and bits[0][1] == 1 and bits[0][0] != "lit" and all(b == bits[0] for b in bits):
            return bits[0]
        return t[2] if t[0] == "sext" and t[2][1] == 1 else None

    def follow(self, t, guard, out, room):
        """Collect rows (conditions, value). Returns whether no way was left out."""
        room[0] -= 1
        if room[0] < 0 or len(out) >= RULES:
            raise Long
        t = self.open(t)
        choice = None
        if t[0] == "mux":
            choice = t[2:]
        elif t[0] == "bin" and t[2] in ("and", "or") and t[1] > 1:
            a, b = self.open(t[3]), self.open(t[4])
            for x, y in ((a, b), (b, a)):
                s = self.copies(y)
                if s is not None:
                    choice = (s, x, const(t[1], 0)) if t[2] == "and" else (s, const(t[1], (1 << t[1])-1), x)
        elif t[0] == "cat":
            rows = [self.open(x) for x in parts(t)]
            s = next((x[2] for x in rows if x[0] == "mux"), None)
            if s is not None:
                sides = []
                for k in (3, 4):
                    side = None
                    for x in rows:
                        y = x[k] if x[0] == "mux" and x[2] == s else x
                        side = y if side is None else join(y, side)
                    sides.append(side)
                choice = (s, *sides)
        if choice is None:
            try:
                value = self.spelled(t)
                if leaves(value) > LEAVES:
                    raise Long
            except Long:
                return False
            out.append((guard, value))
            return True
        s, *sides = choice
        whole = True
        for v, side in ((1, sides[0]), (0, sides[1])):
            try:
                ways = self.ways(s, v)
            except Long:
                whole = False
                continue
            for way in ways:
                more = self.meet(guard, way)
                if more is None:
                    continue
                if len({x[0][0] for x in more}) > CONDITIONS:
                    whole = False
                    continue
                whole &= self.follow(side, more, out, room)
        return whole

    def rules(self, target, name, t, step):
        """Facts for the value t of a target, and whether they cover all cases."""
        rows = []
        try:
            whole = self.follow(t, [], rows, [200])
        except Long:
            whole = False
        out, seen = [], set()
        # The same value under several conditions, in one bit, reads best as one statement.
        for guard, value in rows:
            terms = [x[3] for x in guard]
            if step:
                terms, value_ = [shifted(x, 2, 0) for x in terms], shifted(value, 2, 0)
            else:
                value_ = value
            if value_ == target:
                continue
            said = self.conditions(guard)
            text = (said + " -> " if said else "") + f"{name} {'=' if value[0] in ('input', 'lit', 'slice') or value[1] > 1 else '<->'} {self.say(value)}"
            if len(text) > TEXT or text in seen:
                whole &= text in seen
                continue
            seen.add(text)
            out.append(Fact(implies(terms, eq(target, value_)), text, step))
        return out, whole

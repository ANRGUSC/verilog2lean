"""Evaluate circuit terms on all assignments of a few free bits at once.

This mirrors Verilog2Lean/Sweep.lean column by column, so a check that passes
here is expected to pass in the kernel. Nothing here is trusted."""


def pattern(k, n):
    """Column of free bit k among n: bit r of the result is bit k of r."""
    block = ((1 << (1 << k)) - 1) << (1 << k)
    for j in range(k+1, n):
        block |= block << (1 << j)
    return block


class Sweep:
    """Columns are integers. None marks a bit without a known column."""
    def __init__(self, free):
        self.n = len(free)
        self.full = (1 << (1 << self.n)) - 1
        self.free = free
        self.column = {bit: pattern(k, self.n) for k, bit in enumerate(free)}
        self.table = {}

    def seed(self, width, wire):
        self.table[wire] = [self.column.get((width, wire, k)) for k in range(width)]

    def neg(self, a):
        return None if a is None else self.full ^ a

    @staticmethod
    def both(a, b):
        if a is None or b is None:
            return 0 if a == 0 or b == 0 else None
        return a & b

    def either(self, a, b):
        return self.neg(self.both(self.neg(a), self.neg(b)))

    @staticmethod
    def differ(a, b):
        return None if a is None or b is None else a ^ b

    def pick(self, s, t, e):
        if s is None:
            return None
        if s == self.full:
            return t
        if s == 0:
            return e
        return None if t is None or e is None else (s & t) | ((self.full ^ s) & e)

    def carries(self, a, b, first, w):
        out = [self.full if first else 0]
        for k in range(w):
            c = out[-1]
            out.append(self.either(self.both(a[k], b[k]), self.both(c, self.either(a[k], b[k]))))
        return out

    def below(self, a, b, w):
        return self.neg(self.carries(a, [self.neg(x) for x in b], True, w)[w])

    def eval(self, t):
        tag, w = t[0], t[1]
        if tag == "input":
            return self.table.get(t[2], [None]*w)
        if tag == "lit":
            return [self.full if t[2] >> k & 1 else 0 for k in range(w)]
        if tag == "inv":
            return [self.neg(x) for x in self.eval(t[2])]
        if tag == "mux":
            s, a, b = self.eval(t[2])[0], self.eval(t[3]), self.eval(t[4])
            return [self.pick(s, x, y) for x, y in zip(a, b)]
        if tag == "cat":
            return self.eval(t[3]) + self.eval(t[2])
        if tag == "slice":
            return self.eval(t[3])[t[2]:t[2]+w]
        if tag == "zext":
            a = self.eval(t[2])
            return (a + [0]*w)[:w]
        if tag == "sext":
            a = self.eval(t[2])
            return (a + [a[-1]]*w)[:w]
        op, a, b = t[2], self.eval(t[3]), self.eval(t[4])
        if tag == "cmp":
            n = len(a)
            if op == "eq":
                out = self.full
                for x, y in zip(a, b):
                    out = self.both(self.neg(self.differ(x, y)), out)
                return [out]
            if op in ("ule", "sle"):
                a, b = b, a
            low = self.below(a, b, n)
            if op[0] == "s":
                low = self.differ(self.differ(a[-1], b[-1]), low)
            return [self.neg(low) if op in ("ule", "sle") else low]
        if op == "and":
            return [self.both(x, y) for x, y in zip(a, b)]
        if op == "or":
            return [self.either(x, y) for x, y in zip(a, b)]
        if op == "xor":
            return [self.differ(x, y) for x, y in zip(a, b)]
        if op in ("add", "sub"):
            if op == "sub":
                b = [self.neg(x) for x in b]
            c = self.carries(a, b, op == "sub", w)
            return [self.differ(x, self.differ(y, z)) for x, y, z in zip(a, b, c)]
        if op in ("shl", "lshr") and t[4][0] == "lit":
            n = min(t[4][2], w)
            return ([0]*n + a)[:w] if op == "shl" else a[n:] + [0]*n
        return [None]*w


def needs(t, bits, out):
    """Wire bits that can affect the given result bits. False if unsupported."""
    tag, w = t[0], t[1]
    if not bits or tag == "lit":
        return True
    if tag == "input":
        out.setdefault((w, t[2]), set()).update(bits)
        return True
    if tag == "inv":
        return needs(t[2], bits, out)
    if tag == "mux":
        return needs(t[2], {0}, out) and needs(t[3], bits, out) and needs(t[4], bits, out)
    if tag == "cat":
        low = t[3][1]
        return (needs(t[3], {b for b in bits if b < low}, out)
                and needs(t[2], {b-low for b in bits if b >= low}, out))
    if tag == "slice":
        return needs(t[3], {b+t[2] for b in bits}, out)
    if tag in ("zext", "sext"):
        m = t[2][1]
        inner = {b for b in bits if b < m} | ({m-1} if tag == "sext" and max(bits) >= m else set())
        return needs(t[2], inner, out)
    op = t[2]
    if tag == "cmp":
        every = set(range(t[3][1]))
        return needs(t[3], every, out) and needs(t[4], every, out)
    if op in ("and", "or", "xor"):
        return needs(t[3], bits, out) and needs(t[4], bits, out)
    if op in ("add", "sub"):
        lower = set(range(max(bits)+1))
        return needs(t[3], lower, out) and needs(t[4], lower, out)
    if op in ("shl", "lshr") and t[4][0] == "lit":
        n = t[4][2]
        moved = {b-n for b in bits if b >= n} if op == "shl" else {b+n for b in bits if b+n < w}
        return needs(t[3], moved, out)
    return False


class Cone:
    """The part of a circuit behind some terms, cut to a budget of free bits."""
    def __init__(self, circuit, roots, budget, keep=()):
        self.gates = circuit.gate_terms
        self.keep = set(keep)
        for growth in (10**6, 12, 6, 3, 1, 0):
            if self.cut(roots, growth, budget):
                self.ok = True
                return
        self.ok = False

    def cut(self, roots, growth, budget):
        need = {}
        for root in roots:
            if not needs(root, set(range(root[1])), need):
                return False
        inside, free = [], {}
        import heapq
        heap = [-wire for _, wire in need]
        heapq.heapify(heap)
        done = set()
        while heap:
            wire = -heapq.heappop(heap)
            if wire in done:
                continue
            done.add(wire)
            width = next(w for w, i in need if i == wire)
            bits = need[width, wire]
            more = {}
            term = self.gates.get(wire)
            if term is not None and needs(term, bits, more):
                fresh = sum(len(b - need.get(k, set())) for k, b in more.items())
                if fresh - len(bits) <= growth:
                    inside.append(wire)
                    for k, b in more.items():
                        if k not in need:
                            heapq.heappush(heap, -k[1])
                        need.setdefault(k, set()).update(b)
                    continue
            free[width, wire] = bits
            if sum(map(len, free.values())) > budget:
                return False
        self.inside = sorted(inside)
        self.free = free
        # Free bits with more dependents first keep nothing special. Order by wire.
        self.bits = [(w, i, k) for (w, i), ks in sorted(free.items(), key=lambda x: x[0][1]) for k in sorted(ks)]
        return True

    def sweep(self, fixed=()):
        s = Sweep(self.bits)
        for w, i in self.free:
            s.seed(w, i)
        for i, v in fixed:
            s.table[i] = [s.full if v else 0]
        for wire in self.inside:
            s.table[wire] = s.eval(self.gates[wire])
        return s


def settled(circuit, fixed, targets, known={}):
    """Constants that fixed inputs force, whatever every other wire holds. `known` has the values
    that some registers have already.

    Returns the targets with fully known next values, and the gates that show
    it. Target terms are given by register id."""
    s = Sweep([])
    for i, v in fixed:
        s.table[i] = [1 if v else 0]
    for i, v in known.items():
        s.table[i] = [v >> k & 1 for k in range(targets[i][1])]
    for i in sorted(circuit.gate_terms):
        t = circuit.gate_terms[i]
        if t[1] <= 4096:
            s.table[i] = s.eval(t)
    values, used, pending = {}, set(), []
    for i, t in targets.items():
        if t[1] <= 4096:
            bits = s.eval(t)
            if None not in bits:
                values[i] = sum(b << k for k, b in enumerate(bits))
                pending.append(t)
    while pending:
        wires = {}
        reads(pending.pop(), wires)
        for i in wires:
            if i not in used and i in circuit.gate_terms and any(b is not None for b in s.table.get(i, ())):
                used.add(i)
                pending.append(circuit.gate_terms[i])
    return values, sorted(used)


def reads(t, out):
    if t[0] == "input":
        out[t[2]] = t[1]
    else:
        for x in t[2:]:
            if isinstance(x, tuple):
                reads(x, out)

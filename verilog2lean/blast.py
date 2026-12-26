"""Turn circuit terms into clauses exactly as Verilog2Lean/Blast.lean does.

A literal is 2*v for variable v and 2*v+1 for its negation. Variable 32 is
false, and lower variables are not in use. Variables are numbered by position,
so the kernel rebuilds the same clauses from the circuit. Nothing here is
trusted: a difference between the two sides makes the kernel reject the proof."""

FALSE, TRUE = 64, 65


def own(op, w):
    """Variables of an operation, besides those of its operands."""
    if op in ("add", "sub"):
        return 3*w
    if op == "mul":
        return 4*w*w + w
    return w*w if op in ("shl", "lshr", "ashr") else w


class Blaster:
    """Clauses in the reverse of the order in Lean, which adds at the front. For a search alone, `tight` leaves
    out the variables that Lean's numbering reserves for address bits that are always 0. A large memory has
    billions of them."""
    def __init__(self, tight=False):
        self.out, self.tight = [], tight

    def gand(self, o, a, b):
        if a <= TRUE:
            return b if a == TRUE else FALSE
        if b <= TRUE:
            return a if b == TRUE else FALSE
        if a == b:
            return a
        p = 2*o
        self.out += [(p, a ^ 1, b ^ 1), (p+1, b), (p+1, a)]
        return p

    def gxor(self, o, a, b):
        if a <= TRUE:
            return b ^ (a & 1)
        if b <= TRUE:
            return a ^ (b & 1)
        if a == b:
            return FALSE
        p = 2*o
        self.out += [(p, a, b ^ 1), (p, a ^ 1, b), (p+1, a ^ 1, b ^ 1), (p+1, a, b)]
        return p

    def gor(self, o, a, b):
        if a <= TRUE:
            return b if a == FALSE else TRUE
        if b <= TRUE:
            return a if b == FALSE else TRUE
        if a == b:
            return a
        p = 2*o
        self.out += [(p+1, a, b), (p, b ^ 1), (p, a ^ 1)]
        return p

    def gmux(self, s, o, a, b):
        if s <= TRUE:
            return a if s == TRUE else b
        if a == b:
            return a
        p = 2*o
        self.out += [(p+1, a, b), (p, a ^ 1, b ^ 1), (p+1, s, b), (p, s, b ^ 1), (p+1, s ^ 1, a), (p, s ^ 1, a ^ 1)]
        return p

    def gmaj(self, o, a, b, c):
        if a == b or a == c:
            return a
        if b == c:
            return b
        p = 2*o
        self.out += [(p+1, b, c), (p+1, a, c), (p+1, a, b), (p, b ^ 1, c ^ 1), (p, a ^ 1, c ^ 1), (p, a ^ 1, b ^ 1)]
        return p

    def add(self, o, a, b, carry):
        word = []
        for x, y in zip(a, b):
            half = self.gxor(o, x, y)
            word.append(self.gxor(o+1, half, carry))
            carry = self.gmaj(o+2, x, y, carry)
            o += 3
        return word

    def shift(self, o, left, w, fill, count, now):
        for n, s in enumerate(count):
            if s != FALSE:
                step = 1 << n
                new = []
                for k in range(w):
                    if left:
                        move = FALSE if k < step else now[k-step]
                    else:
                        move = now[k+step] if k + step < w else fill
                    new.append(self.gmux(s, o+k, move, now[k]))
                now = new
            if s != FALSE or not self.tight:
                o += w
        return now

    def look(self, o, w, a, count, need, step=1, n=0):
        """The first `need` bits of a word after a shift to the right. The largest step goes first,
        so that each step halves what is left. Stage n has the variables from o + n*w on."""
        while n < len(count) and count[n] == FALSE:     # An address is much shorter than its memory.
            step, n = 2*step, n+1
        if n == len(count):
            return (a + [FALSE]*need)[:need]
        s = count[n]
        r = self.look(o, w, a, count, min(w, need+step), 2*step, n+1)
        o += w*(sum(x != FALSE for x in count[:n]) if self.tight else n)
        return [self.gmux(s, o+k, r[k+step] if k+step < len(r) else FALSE, r[k]) for k in range(need)]

    def mul(self, o, w, a, b):
        total = [FALSE]*w
        for s in b:
            if s != FALSE:
                row = [self.gand(o+k, x, s) for k, x in enumerate(a)]
                total = self.add(o+w, total, row, FALSE)
            a = ([FALSE] + a)[:w]
            if s != FALSE or not self.tight:
                o += 4*w
        return total

    def less(self, signed, w, o, a, b):
        carry = TRUE
        for k in range(w):
            carry = self.gmaj(o+k, a[k], b[k] ^ 1, carry)
        if not signed:
            return carry ^ 1
        signs = self.gxor(o+w, a[-1], b[-1])
        return self.gxor(o+w+1, signs, carry ^ 1)

    def blast(self, get, t, o, need=None):
        """Literals of a term and the next free variable. KeyError for an unknown wire.
        Only the first `need` bits have to be right."""
        tag, w = t[0], t[1]
        if tag == "input":
            word = get(t[2])
            if len(word) != w:
                raise KeyError(t[2])
            return word, o
        if tag == "lit":
            return [FALSE + (t[2] >> k & 1) for k in range(w)], o
        if tag == "inv":
            a, o = self.blast(get, t[2], o)
            return [x ^ 1 for x in a], o
        if tag == "cat":
            a, o = self.blast(get, t[2], o)
            b, o = self.blast(get, t[3], o)
            return b + a, o
        if tag == "slice":
            a, o = self.blast(get, t[3], o, t[2]+w)
            return (a[t[2]:] + [FALSE]*w)[:w], o
        if tag in ("zext", "sext"):
            a, o = self.blast(get, t[2], o)
            return (a + [a[-1] if tag == "sext" and a else FALSE]*w)[:w], o
        if tag == "mux":
            s, o = self.blast(get, t[2], o)
            a, o = self.blast(get, t[3], o)
            b, o = self.blast(get, t[4], o)
            return [self.gmux(s[-1], o+k, x, y) for k, (x, y) in enumerate(zip(a, b))], o+w
        op = t[2]
        a, o = self.blast(get, t[3], o)
        b, o = self.blast(get, t[4], o)
        if tag == "cmp":
            m = t[3][1]
            if op == "eq":
                same = TRUE
                for k in range(m):
                    d = self.gxor(o+2*k, a[k], b[k])
                    same = self.gand(o+2*k+1, same, d ^ 1)
                return [same], o+2*m
            if op in ("ule", "sle"):
                return [self.less(op == "sle", m, o, b, a) ^ 1], o+m+2
            return [self.less(op == "slt", m, o, a, b)], o+m+2
        end = o + own(op, w)
        if self.tight and op in ("shl", "lshr", "ashr", "mul"):
            some = sum(x != FALSE for x in b)
            end = o + (w*some if op != "mul" else 4*w*some if w <= 10 or all(x <= TRUE for x in b) else w)
        gate = {"and": self.gand, "or": self.gor, "xor": self.gxor}.get(op)
        if gate:
            return [gate(o+k, x, y) for k, (x, y) in enumerate(zip(a, b))], end
        if op == "add":
            return self.add(o, a, b, FALSE), end
        if op == "sub":
            return self.add(o, a, [x ^ 1 for x in b], TRUE), end
        if op == "lshr" and need is not None and need < w:
            return self.look(o, w, a, b, need), end
        if op in ("shl", "lshr", "ashr"):
            fill = a[-1] if op == "ashr" and a else FALSE
            return self.shift(o, op == "shl", w, fill, b, a), end
        if op == "mul":
            if w <= 10 or all(x <= TRUE for x in b):
                return self.mul(o, w, a, b), end
            o += 0 if self.tight else 4*w*w
        return [2*(o+k) for k in range(w)], end


def lookup(table, k, fact):
    """Literals as a fact sees them: one sample, or wires numbered over the window."""
    return (lambda i: table[k*i + fact[1]]) if fact[0] == "at" else table.__getitem__


def emit(k, jobs, trace=None):
    """Clauses of a job list and the next free variable, as Verilog2Lean.Induct.emit.
    A list passed as `trace` receives a row for each job: its first and last clause in the order of
    creation, its first and last variable, and the literals of its value."""
    b, o, table, goals = Blaster(), 33, {}, []
    for job in jobs:
        kind, clause, variable = job[0], len(b.out), o
        if kind == "free":
            _, w, f, i = job
            word = table[k*i+f] = [2*(o+j) for j in range(w)]
            o += w
        elif kind == "wire":
            _, w, f, i, src, t = job
            word, o = b.blast(lambda j: table[k*j+src], t, o)
            table[k*i+f] = word
        else:
            word, o = b.blast(lookup(table, k, job[1]), job[1][-1], o)
            if kind == "given":
                b.out.append((word[-1],))
            else:
                goals.append(word[-1] ^ 1)
        if trace is not None:
            trace.append((clause, len(b.out), variable, o, word))
    b.out.append(tuple(goals))
    b.out.reverse()
    return b.out, o

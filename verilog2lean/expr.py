"""Width checked construction of a small Lean AST. Yosys bit arrays are LSB first."""
from dataclasses import dataclass, field


class Unsupported(ValueError):
    """A refusal. `need` names the option that would admit the construct."""
    def __init__(self, message, need=None):
        super().__init__(message)
        self.need = need


@dataclass(frozen=True)
class E:
    w: int
    code: str
    # The same term as nested tuples (tag, width, ...), for analyses in Python.
    tree: tuple = field(repr=False, compare=False)

    def __post_init__(self):
        if self.w < 1:
            raise Unsupported("zero-width signal")

    def __str__(self):
        return self.code

    def inv(self):
        return E(self.w, f"(.inv {self})", ("inv", self.w, self.tree))

    def bits(self, lo, w):
        if lo < 0 or w+lo > self.w:
            raise Unsupported("slice out of range")
        if w == self.w:
            return self
        return E(w, f"(.slice {lo} {self} : Expr {w})", ("slice", w, lo, self.tree))

    def resize(self, w, signed=False):
        if self.w >= w:
            return self.bits(0, w)
        kind = "sext" if signed else "zext"
        return E(w, f"(.{kind} {self} : Expr {w})", (kind, w, self.tree))

    def bin(self, op, b):
        if self.w != b.w:
            raise Unsupported("binary width mismatch")
        return E(self.w, f"(.bin .{op} {self} {b})", ("bin", self.w, op, self.tree, b.tree))

    def cmp(self, op, b):
        if self.w != b.w:
            raise Unsupported("comparison width mismatch")
        return E(1, f"(.cmp .{op} {self} {b})", ("cmp", 1, op, self.tree, b.tree))

    def mux(self, t, f):
        if self.w != 1 or t.w != f.w:
            raise Unsupported("invalid mux width")
        return E(t.w, f"(.mux {self} {t} {f})", ("mux", t.w, self.tree, t.tree, f.tree))

    def nz(self):
        return self if self.w == 1 else self.cmp("eq", lit(self.w, 0)).inv()


def inp(w, idx):
    return E(w, f"(.input {idx} : Expr {w})", ("input", w, idx))


def numeral(n):
    """Hexadecimal for wide constants, such as the contents of a memory."""
    return str(n) if n < 1 << 64 else hex(n)


def lit(w, n):
    return E(w, f"(.lit ({numeral(n)}#{w}) : Expr {w})", ("lit", w, n))


def balanced(items, combine):
    if not items:
        raise Unsupported("empty reduction")
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return combine(balanced(items[:mid], combine), balanced(items[mid:], combine))


def concat(low_first):
    return balanced(low_first, lambda a, b: E(
        a.w+b.w, f"(.cat (m := {b.w}) (n := {a.w}) {b} {a})", ("cat", a.w+b.w, b.tree, a.tree)))


def arithmetic(op, a, b, width, sa, sb):
    if op in ("shl", "sshl", "shr", "sshr", "shift", "shiftx"):
        # The shift count is never implicitly truncated to the data width.
        w = max(width, a.w, b.w)
        data = a.resize(max(width, a.w), sa).resize(w, op == "sshr" and sa)
        count = b.resize(w, sb)
        if op == "shiftx":
            raise Unsupported("$shiftx requires explicit padding policy")
        if op == "shift" and sb:
            neg = lit(w, 0).bin("sub", count)
            result = count.bits(w-1, 1).mux(data.bin("shl", neg), data.bin("lshr", count))
        else:
            kind = "shl" if op in ("shl", "sshl") else "ashr" if op == "sshr" and sa else "lshr"
            result = data.bin(kind, count)
        return result.resize(width)
    signed = sa and sb
    w = max(width, a.w, b.w)
    a, b = a.resize(w, signed), b.resize(w, signed)
    op = {"eqx": "eq", "nex": "ne"}.get(op, op)  # Operands are two-state.
    if op in ("lt", "le", "gt", "ge", "eq", "ne"):
        if op in ("gt", "ge"):
            a, b = b, a
        kind = "eq" if op in ("eq", "ne") else ("s" if signed else "u")+("lt" if op in ("gt", "lt") else "le")
        x = a.cmp(kind, b)
        return (x.inv() if op == "ne" else x).resize(width)
    if op in ("logic_and", "logic_or"):
        return a.nz().bin(op[6:], b.nz()).resize(width)
    if op == "xnor":
        return a.bin("xor", b).inv().resize(width)
    if op in ("div", "mod"):
        kind = ("s" if signed else "u") + ("div" if op == "div" else "rem")
        return a.bin(kind, b).resize(width)
    if op in ("add", "sub", "mul", "and", "or", "xor"):
        return a.bin(op, b).resize(width)
    raise Unsupported("unsupported binary cell $"+op)


def unary(op, a, width, signed):
    data = a.resize(width, signed)
    if op == "not":
        return data.inv()
    if op == "pos":
        return data
    if op == "neg":
        return lit(width, 0).bin("sub", data)
    if op in ("reduce_bool", "reduce_or", "logic_not"):
        x = a.nz()
        return (x.inv() if op == "logic_not" else x).resize(width)
    if op == "reduce_and":
        return a.inv().nz().inv().resize(width)
    if op in ("reduce_xor", "reduce_xnor"):
        x = balanced([a.bits(i, 1) for i in range(a.w)], lambda p, q: p.bin("xor", q))
        return (x.inv() if op == "reduce_xnor" else x).resize(width)
    raise Unsupported("unsupported unary cell $"+op)

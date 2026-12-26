"""Random synthesizable modules for the comparison of source and model.

A program is a tree of text, so that a failing one can shrink: a statement or an item may
vanish, and an expression may give way to one of its parts. Most programs have no unknown
value after reset. A `wild` one may divide by zero, select out of range or use x."""
from dataclasses import dataclass, field
from random import Random
import time

from differential.lockstep import Case

WARMUP = 3


class Node:
    """A piece of text. Its kind says how it may shrink."""
    __slots__ = ("kind", "parts")

    def __init__(self, kind, *parts):
        self.kind, self.parts = kind, list(parts)

    def __str__(self):
        return "".join(map(str, self.parts))


@dataclass
class Signal:
    name: str
    w: int
    signed: bool = False
    words: int = 0          # Depth of an unpacked array.
    fields: tuple = ()      # (name, width) of a packed structure.
    lane: int = 0           # Element width of a packed array of elements.
    low: int = 0            # The right bound of the range.
    up: bool = False        # An ascending range, as in [0:7].


@dataclass
class Program:
    top: str
    modules: list
    case: Case
    wild: bool
    unit: list = field(default_factory=list)

    def text(self):
        return "\n".join(map(str, self.modules)) + "\n"


def width(rng):
    r = rng.random()
    return 1 if r < .15 else rng.randint(2, 9) if r < .65 else rng.choice((8, 16, 32, 31, 33)) if r < .85 else rng.randint(10, 40) if r < .97 else rng.randint(60, 70)


class Module:
    def __init__(self, rng, name, wild, clocked, subs=(), depth=3, sv=True):
        self.rng, self.name, self.wild, self.subs, self.depth, self.sv = rng, name, wild, subs, depth, sv
        self.clocked, self.nest = clocked, rng.choice((1, 2, 2, 3))
        self.count, self.readable, self.arrays, self.functions = 0, [], [], []
        self.items, self.head, self.constants = [], [], []
        self.loops = []

    def fresh(self, stem):
        self.count += 1
        return f"{stem}{self.count}"

    # Expressions.

    def literal(self, w=None):
        rng = self.rng
        w = w or width(rng)
        v = rng.choice((0, 1, (1 << w)-1, 1 << w-1, rng.getrandbits(w), rng.getrandbits(w)))
        r = rng.random()
        if r < .15:
            return str(rng.choice((0, 1, 2, 3, 7, 10, 255, -1, -3))) if rng.random() < .8 else f"{rng.getrandbits(31)}"
        sign = "s" if rng.random() < .3 else ""
        if r < .5:
            return f"{w}'{sign}h{v:x}"
        if r < .75:
            return f"{w}'{sign}b{v:0{w}b}"
        return f"{w}'{sign}d{v}"

    def index(self, size):
        """An index that stays below the size, unless the program is wild."""
        rng = self.rng
        if self.loops and rng.random() < .3:
            name, n = rng.choice(self.loops)
            if n <= size:
                return name
        if self.wild and rng.random() < .5:
            return self.expr(1)
        if rng.random() < .4 or size == 1:
            return str(rng.randrange(size))
        bits = size.bit_length()-1
        fits = [s for s in self.readable if not s.fields and s.w <= bits and not s.signed]
        if fits and rng.random() < .8:
            return rng.choice(fits).name
        return Node("fixed", "((", self.expr(1), f") & {(1 << bits)-1})") if not self.wild else self.expr(1)

    def select(self, s):
        """A part of a signal, with its bounds counted as the declaration does."""
        rng = self.rng
        if s.fields and rng.random() < .7:
            return f"{s.name}.{rng.choice(s.fields)[0]}"
        if s.w == 1 or s.fields:
            return s.name
        if s.lane:
            return Node("fixed", s.name, "[", self.index(s.w//s.lane), "]")
        r = rng.random()
        if s.up:
            # Offsets of an ascending range count from its left bound.
            a = rng.randrange(s.w)
            b = rng.randrange(a, s.w)
            return f"{s.name}[{s.low+a}:{s.low+b}]" if r < .6 else f"{s.name}[{s.low+a}]"
        plus = f"{s.low} + " if s.low else ""
        if r < .3:
            return Node("fixed", s.name, "[", plus, self.index(s.w), "]")
        if r < .6:
            a = rng.randrange(s.w)
            b = rng.randrange(a+1)
            return f"{s.name}[{s.low+a}:{s.low+b}]"
        n = rng.randint(1, min(s.w, 8))
        room = s.w-n+1
        if rng.random() < .3:
            return Node("fixed", s.name, "[", f"{s.low+n-1} + ", self.index(room), f" -: {n}]")
        return Node("fixed", s.name, "[", plus, self.index(room), f" +: {n}]")

    def leaf(self):
        rng = self.rng
        r = rng.random()
        if r < .18 or not self.readable:
            return Node("leaf", self.literal())
        if r < .22 and self.constants:
            return Node("leaf", rng.choice(self.constants))
        if r < .26 and self.loops:
            return Node("leaf", rng.choice(self.loops)[0])
        if r < .33 and self.arrays:
            a = rng.choice(self.arrays)
            return Node("expr", a.name, "[", self.index(a.words), "]")
        s = rng.choice(self.readable[-8:] if rng.random() < .5 else self.readable)
        return Node("expr", self.select(s) if rng.random() < .45 else s.name)

    def expr(self, depth=None):
        rng = self.rng
        depth = self.depth if depth is None else depth
        if depth <= 0 or rng.random() < .12:
            return self.leaf()
        sub = lambda: self.expr(depth-1)
        r = rng.random()
        if r < .24:
            return Node("expr", "(", sub(), rng.choice((" + ", " - ", " * ", " & ", " | ", " ^ ", " ~^ ", " + ", " - ")), sub(), ")")
        if r < .34:
            return Node("expr", "(", sub(), rng.choice((" < ", " <= ", " > ", " >= ", " == ", " != ", " === ", " !== ")), sub(), ")")
        if r < .45:
            return Node("expr", "(", sub(), rng.choice((" << ", " >> ", " >>> ", " <<< ", " >>> ")), sub() if rng.random() < .1 else self.count_expr(), ")")
        if r < .50:
            divisor = sub() if self.wild else Node("fixed", "(", sub(), " | 1)")
            return Node("expr", "(", sub(), rng.choice((" / ", " % ")), divisor, ")")
        if r < .60:
            return Node("expr", "(", sub(), " ? ", sub(), " : ", sub(), ")")
        if r < .70:
            return Node("expr", rng.choice(("~", "-", "!", "&", "|", "^", "~&", "~|", "~^", "+", "-", "~")), "(", sub(), ")")
        if r < .75:
            return Node("expr", "(", sub(), rng.choice((" && ", " || ")), sub(), ")")
        if r < .82:
            parts = [self.sized(depth-1) for _ in range(rng.randint(1, 3))]
            return Node("expr", "{", *[x for p in parts for x in (p, ", ")][:-1], "}")
        if r < .85:
            return Node("expr", "{", str(rng.randint(1, 4)), "{", self.sized(depth-1), "}}")
        if r < .93:
            return Node("expr", rng.choice(("$signed(", "$unsigned(")), sub(), ")")
        if r < .96 and self.sv:
            return Node("expr", rng.choice(("signed'(", "unsigned'(", f"{width(rng)}'(")), sub(), ")")
        if self.functions:
            name, args = rng.choice(self.functions)
            return Node("expr", name, "(", *[x for _ in range(args) for x in (sub(), ", ")][:-1], ")")
        if self.wild and rng.random() < .3:
            return Node("expr", f"{width(rng)}'bx")
        return self.leaf()

    def count_expr(self):
        """A shift count, mostly small. Icarus runs out of memory on some huge ones."""
        rng = self.rng
        r = rng.random()
        plain = [s for s in self.readable if s.w <= 9 and not s.fields]
        if r < .5 and plain:
            return Node("expr", rng.choice(plain).name)
        return Node("leaf", str(rng.randrange(40)) if r < .8 else self.literal(rng.choice((1, 3, 6, 32, 33))))

    def sized(self, depth):
        """An operand of a concatenation needs a size of its own."""
        rng = self.rng
        if depth > 0 and rng.random() < .5:
            w = width(rng)
            return Node("fixed", "(", f"{w}'h0", " + ", self.bounded(depth), ")")
        plain = [s for s in self.readable if s.w]
        if plain and rng.random() < .8:
            s = rng.choice(plain)
            return Node("expr", self.select(s) if rng.random() < .5 else s.name)
        w = width(rng)
        return Node("leaf", f"{w}'h{rng.getrandbits(w):x}")

    def bounded(self, depth):
        """An expression without an unsized constant, whose width inside braces is a matter of taste."""
        plain = [s for s in self.readable if s.w]
        s = self.rng.choice(plain) if plain else None
        a = Node("expr", s.name) if s else Node("leaf", "4'd3")
        t = self.rng.choice(plain) if plain else None
        return Node("fixed", "(", a, self.rng.choice((" + ", " - ", " * ", " ^ ", " >> ", " < ")), Node("expr", self.select(t)) if t else "2'd1", ")")

    # Statements.

    def target(self, signals, whole=False):
        rng = self.rng
        s = rng.choice(signals)
        if whole or rng.random() < .6:
            if not whole and len(signals) > 1 and rng.random() < .1:
                t = rng.choice([x for x in signals if x is not s])
                return f"{{{s.name}, {t.name}}}"
            return s.name
        return self.select(s)

    def statement(self, signals, assign, depth, arrays=()):
        rng = self.rng
        sub = lambda: self.block(signals, assign, depth-1, arrays)
        r = rng.random()
        if depth <= 0 or r < .45:
            if arrays and rng.random() < .3:
                a = rng.choice(arrays)
                word = Node("fixed", a.name, "[", self.index(a.words), "]")
                if rng.random() < .25 and a.w > 1:
                    word = Node("fixed", word, f"[{rng.randrange(a.w)}]")
                return Node("stmt", word, " <= ", self.expr(), ";\n")
            if assign == " = " and self.sv and rng.random() < .15:
                op = rng.choice(("+=", "-=", "^=", "|=", "&=", "<<=", ">>=", ">>>=", "*="))
                if op[0] in "<>":
                    # A shift count has its own width (IEEE 1800-2017, 11.4.1 and 11.6.1). Icarus 12 widens it here.
                    return Node("stmt", self.target(signals), f" {op} {{", self.expr(2), "};\n")
                return Node("stmt", self.target(signals), f" {op} ", self.expr(2), ";\n")
            return Node("stmt", self.target(signals), assign, self.expr(), ";\n")
        if r < .65:
            return Node("stmt", "if (", self.expr(2), ") ", sub(), *(["else ", sub()] if rng.random() < .6 else []))
        if r < .85:
            return self.case(signals, assign, depth, arrays)
        n, i = rng.randint(1, 5), self.fresh("i")
        self.loops.append((i, n))
        body = self.block(signals, assign, depth-1, arrays)
        self.loops.pop()
        if self.sv:
            step = rng.choice((f"{i}++", f"{i} = {i} + 1", f"{i} += 1"))
            return Node("stmt", f"for (int {i} = 0; {i} < {n}; {step}) ", body)
        self.head.append(f"integer {i};\n")
        return Node("stmt", f"for ({i} = 0; {i} < {n}; {i} = {i} + 1) ", body)

    def case(self, signals, assign, depth, arrays):
        rng = self.rng
        kind = rng.choice(("case", "case", "casez", "casex"))
        hint = rng.choice(("unique ", "priority ", "unique0 ")) if self.sv and rng.random() < .15 else ""
        w = rng.randint(1, 5)
        plain = [s for s in self.readable if not s.fields and s.w <= 5 and not s.lane]
        reverse = rng.random() < .15
        if reverse:
            subject = "1'b1"
        elif plain and rng.random() < .6:
            s = rng.choice(plain)
            subject, w = s.name, s.w
        else:
            subject = Node("fixed", "(", f"{w}'h0 | ", self.leaf(), ")") if rng.random() < .3 else self.leaf()
        parts = [hint, kind, " (", subject, ")\n"]
        for _ in range(rng.randint(1, 5)):
            labels = []
            for _ in range(1 if rng.random() < .8 else 2):
                if reverse:
                    labels.append(self.expr(1))
                elif kind == "case":
                    labels.append(f"{w}'d{rng.getrandbits(w)}" if rng.random() < .8 else self.expr(1))
                else:
                    labels.append(f"{w}'b" + "".join(rng.choice("01??") for _ in range(w)))
            parts.append(Node("item", *[x for q in labels for x in (q, ", ")][:-1], ": ", self.block(signals, assign, depth-1, arrays)))
        if rng.random() < .7:
            parts.append(Node("item", "default: ", self.block(signals, assign, depth-1, arrays)))
        return Node("stmt", *parts, "endcase\n")

    def block(self, signals, assign, depth, arrays=()):
        n = self.rng.choice((1, 1, 1, 1, 2))
        return Node("block", "begin\n", *[self.statement(signals, assign, depth, arrays) for _ in range(n)], "end\n")

    # Items.

    def declare(self, stem, kind="logic", w=None):
        """A new signal and its declaration without the final semicolon."""
        rng = self.rng
        s = Signal(self.fresh(stem), w or width(rng), rng.random() < .35)
        sign = " signed" if s.signed else ""
        r = rng.random()
        if w is None and self.sv and kind == "logic" and r < .08:
            s.fields = tuple((self.fresh("f"), width(rng)) for _ in range(rng.randint(1, 3)))
            s.w = sum(x for _, x in s.fields)
            inner = " ".join(f"logic {'signed ' if rng.random() < .3 else ''}[{x-1}:0] {f};" for f, x in s.fields)
            return s, f"struct packed{sign} {{ {inner} }} {s.name}"
        if w is None and self.sv and kind == "logic" and r < .16:
            s.lane, n = rng.randint(1, 8), rng.choice((2, 4, 8, 3))
            s.w, s.signed = s.lane*n, False
            return s, f"logic [{n-1}:0][{s.lane-1}:0] {s.name}"
        if r < .22 and s.w > 1:
            s.low = rng.randint(1, 9)
        elif r < .26 and s.w > 1:
            s.up = True
            return s, f"{kind}{sign} [{s.low}:{s.low+s.w-1}] {s.name}"
        return s, f"{kind}{sign} [{s.low+s.w-1}:{s.low}] {s.name}"

    def function(self):
        rng = self.rng
        name, n = self.fresh("fn"), rng.randint(1, 3)
        outer, self.readable = self.readable, []
        arrays, self.arrays = self.arrays, []
        ports = []
        for _ in range(n):
            s, text = self.declare("x", "logic" if self.sv else "reg", width(rng))
            ports.append("input " + (text if self.sv else text.removeprefix("reg")))
            self.readable.append(s)
        w = width(rng)
        result = Signal(name, w)
        local, text = self.declare("t", "logic" if self.sv else "reg", width(rng))
        first = Node("line", local.name, " = ", self.expr(2), ";\n")
        self.readable.append(local)
        loops, self.loops = self.loops, []
        sv, self.sv = self.sv, True
        body = Node("block", "begin\n", first, *[self.statement([local], " = ", 2) for _ in range(rng.randint(1, 3))],
                    Node("line", name, " = ", self.expr(2), ";\n"), "end\n")
        self.sv = sv
        self.loops = loops
        sign = " signed" if rng.random() < .3 else ""
        self.items.append(Node("item", f"function automatic{sign} [{w-1}:0] {name}({', '.join(ports)});\n{text};\n", body, "endfunction\n"))
        self.readable, self.arrays = outer, arrays
        self.functions.append((result.name, n))

    def wire(self):
        s, text = self.declare("w", "logic" if self.sv else "wire")
        if self.sv or self.rng.random() < .5:
            self.items.append(Node("item", text + ";\nassign " + s.name + " = ", self.expr(), ";\n"))
        else:
            self.items.append(Node("item", text + " = ", self.expr(), ";\n"))
        self.readable.append(s)

    def lanes(self):
        """A generate loop that drives one lane in each round."""
        rng = self.rng
        n, w, g = rng.randint(1, 4), rng.randint(1, 8), self.fresh("g")
        s = Signal(self.fresh("w"), n*w)
        self.loops.append((g, n))
        body = self.expr(2)
        self.loops.pop()
        self.items.append(Node("item", f"wire [{n*w-1}:0] {s.name};\ngenvar {g};\ngenerate for ({g} = 0; {g} < {n}; {g} = {g} + 1) begin : b{g}\n"
                               f"assign {s.name}[{g}*{w} +: {w}] = ", body, ";\nend endgenerate\n"))
        self.readable.append(s)

    def comb(self):
        rng = self.rng
        made = [self.declare("c", "logic" if self.sv else "reg") for _ in range(rng.randint(1, 3))]
        signals = [s for s, _ in made]
        first = [Node("line", s.name, " = ", self.expr(2), ";\n") for s in signals]
        before = len(self.readable)
        self.readable += signals
        body = [self.statement(signals, " = ", self.nest) for _ in range(rng.randint(1, 3))]
        del self.readable[before:]
        self.readable += signals
        self.items.append(Node("item", *[t + ";\n" for _, t in made], "always_comb begin\n" if self.sv else "always @* begin\n", *first, *body, "end\n"))

    def registers(self):
        """Declare registers. They are readable everywhere."""
        rng = self.rng
        for _ in range(rng.randint(1, 3)):
            made = [self.declare("r", "logic" if self.sv else "reg") for _ in range(rng.randint(1, 3))]
            arrays = []
            for _, t in made:
                self.head.append(t + ";\n")
            if rng.random() < .25:
                w, bits = rng.randint(1, 12), rng.randint(1, 4)
                words = 1 << bits if not self.wild or rng.random() < .5 else rng.randint(2, 1 << bits)
                a = Signal(self.fresh("m"), w, words=words)
                i = self.fresh("i")
                self.head.append(f"reg [{w-1}:0] {a.name} [0:{words-1}];\n")
                if not self.wild:
                    self.head.append(f"integer {i};\ninitial for ({i} = 0; {i} < {words}; {i} = {i} + 1) {a.name}[{i}] = {rng.getrandbits(w)} ^ {i};\n")
                arrays.append(a)
            yield [s for s, _ in made], arrays

    def process(self, signals, arrays):
        rng = self.rng
        clock, edge = rng.choice(self.clocks)
        kind = "always_ff" if self.sv and rng.random() < .7 else "always"
        asynchronous = self.reset_edge if rng.random() < self.odds_async else None
        event = f"{edge} {clock}" + (f" or {asynchronous} rst" if asynchronous else "")
        condition = "!rst" if self.reset_edge == "negedge" else "rst"
        skip = self.wild and rng.random() < .3
        lines = [Node("line", s.name, " <= ", f"{s.w}'h{rng.getrandbits(s.w):x}" if rng.random() < .6 else "0", ";\n") for s in signals]
        local, inner = None, [self.statement(signals, " <= ", self.nest, arrays if not asynchronous else ()) for _ in range(rng.randint(1, 3))]
        body = Node("block", "begin\n", *inner, "end\n")
        writes = []
        if asynchronous and arrays:
            for a in arrays:
                writes.append(Node("item", f"always @({edge} {clock}) if (", self.expr(1), f") {a.name}[", self.index(a.words), "] <= ", self.expr(2), ";\n"))
        if skip and not asynchronous:
            self.items.append(Node("item", f"{kind} @({event}) ", body))
        else:
            self.items.append(Node("item", f"{kind} @({event}) if ({condition}) begin\n", *lines, "end else ", body))
        self.items += writes

    def instance(self):
        rng = self.rng
        sub = rng.choice(self.subs)
        pins = []
        for p, w in sub.case.inputs.items():
            if p != "rst":
                # An operator at a wider port needs the slang front end, which is slower.
                pins.append((p, self.expr(2) if rng.random() < .3 else self.sized(0) if rng.random() < .8 else self.leaf()))
        outs = []
        for p, w in sub.case.outputs.items():
            s = Signal(self.fresh("w"), w if rng.random() < .6 else width(rng), rng.random() < .3)
            self.items.append(f"wire {'signed ' if s.signed else ''}[{s.w-1}:0] {s.name};\n")
            pins.append((p, s.name))
            outs.append(s)
        parts = [x for p, e in pins for x in (f".{p}(", e, "), ")]
        fixed = ", ".join(f".{c}({c if c == 'rst' else 'clk'})" for c in (*sub.case.clocks, *(["rst"] if "rst" in sub.case.inputs else [])))
        tail = parts[-1]
        parts[-1] = tail if fixed else ")"
        change = f" #(.P({rng.randint(0, 9)}))" if rng.random() < .5 else ""
        self.items.append(Node("item", f"{sub.top}{change} {self.fresh('u')} (", *parts, fixed, ");\n"))
        self.readable += outs

    def build(self):
        rng = self.rng
        inputs, outputs, ports = {}, {}, []
        clocks = {}
        self.reset_edge = rng.choice(("posedge", "negedge"))
        self.odds_async = rng.choice((0, 0, 0, 1, .5))
        if self.clocked:
            clocks["clk"] = "posedge"
            self.clocks = [("clk", "posedge")]
            ports.append("input clk")
            if self.clocked > 1:
                extra = rng.random()
                if extra < .1:
                    self.clocks.append(("clk", "negedge"))
                elif extra < .2:
                    self.clocks.append(("clk2", rng.choice(("posedge", "negedge"))))
                    clocks["clk2"] = self.clocks[-1][1]
                    ports.append("input clk2")
            ports.append("input rst")
            inputs["rst"] = 1
        for _ in range(rng.randint(2, 4)):
            s, text = self.declare("a", "logic" if self.sv else "wire", width(rng))
            inputs[s.name] = s.w
            ports.append("input " + text)
            self.readable.append(s)
        if rng.random() < .5:
            name, w = "P", width(rng)
            self.constants.append(name)
            parameter = f"#(parameter {rng.choice(('', 'signed ', f'[{w-1}:0] ', f'signed [{w-1}:0] '))}{name} = {rng.getrandbits(5)}) "
        else:
            parameter = "#(parameter P = 3) "
        if rng.random() < .4:
            name = self.fresh("K")
            w = width(rng)
            self.items.append(Node("item", f"localparam {rng.choice(('', f'signed [{w-1}:0] ', f'[{w-1}:0] '))}{name} = ",
                                   Node("leaf", self.literal()), rng.choice((" + P", " - P", " * 3", " >>> 1", "")), ";\n"))
            self.constants.append(name)
        banks = list(self.registers()) if self.clocked else []
        for signals, arrays in banks:
            self.readable += signals
            self.arrays += arrays
        for _ in range(rng.choice((0, 0, 1, 2))):
            self.function()
        for _ in range(rng.randint(1, 5)):
            r = rng.random()
            if r < .4:
                self.wire()
            elif r < .75:
                self.comb()
            elif r < .85 or not self.subs:
                self.lanes()
            else:
                self.instance()
        for signals, arrays in banks:
            self.process(signals, arrays)
        for _ in range(rng.randint(1, 3)):
            s, text = self.declare("y", "logic" if self.sv else "wire", width(rng))
            outputs[s.name] = s.w
            ports.append("output " + text)
            self.items.append(Node("item", f"assign {s.name} = ", self.expr(), ";\n"))
        # Every register reaches an output, so that a wrong one shows.
        seen = [s for bank, _ in banks for s in bank] + self.readable[-2:]
        if seen:
            w = min(sum(s.w for s in seen), 90)
            outputs["all"] = w
            ports.append(f"output [{w-1}:0] all")
            self.items.append(Node("line", "assign all = {" + ", ".join(s.name for s in seen) + "};\n"))
        text = Node("module", f"module {self.name} {parameter}({', '.join(ports)});\n", *self.head, *self.items, "endmodule\n")
        return text, Case(self.name, inputs, outputs, clocks)


def program(seed, rows=24):
    rng = Random(seed)
    wild, sv = rng.random() < .15, rng.random() < .7
    clocked = rng.random() < .7
    modules, subs = [], []
    for k in range(rng.choice((0, 0, 1, 2))):
        text, case = Module(rng, f"p{seed}s{k}", wild, int(clocked and rng.random() < .6), depth=2, sv=sv).build()
        modules.append(text)
        subs.append(Program(case.top, [], case, wild))
    top = Module(rng, f"p{seed}", wild, 2 if clocked else 0, subs, depth=rng.choice((1, 2, 2, 3, 3, 4)), sv=sv)
    text, case = top.build()
    active = int(top.reset_edge == "posedge")
    for k in range(rows):
        row = {}
        for name, w in case.inputs.items():
            r = rng.random()
            row[name] = rng.getrandbits(w) if r < .7 or not k else rng.choice((0, 1, (1 << w)-1, 1 << w-1)) if r < .85 else case.rows[-1][name]
        if clocked:
            row["rst"] = active if k < WARMUP or rng.random() < .05 else 1-active
        case.rows.append(row)
        case.ticks.append(set(case.clocks) if k < WARMUP else {c for c in case.clocks if rng.random() < .85})
    return Program(case.top, [*modules, text], case, wild)


def shrink(prog, fails, seconds=90):
    """Remove and simplify parts while the failure stays."""
    def nodes(parent):
        for k, x in enumerate(parent.parts):
            if isinstance(x, Node):
                yield parent, k
                yield from nodes(x)
    root = Node("root", *prog.modules)
    trial = Program(prog.top, [root], prog.case, prog.wild)
    changed, end = True, time.monotonic()+seconds
    while changed and time.monotonic() < end:
        changed = False
        for parent, k in sorted(nodes(root), key=lambda x: -len(str(x[0].parts[x[1]]))):
            if k >= len(parent.parts) or not isinstance(parent.parts[k], Node):
                continue
            old = parent.parts[k]
            if old.kind in ("module", "root"):
                options = ["\n"]
            elif old.kind in ("stmt", "item", "line"):
                options = ["\n", *(x for x in old.parts if isinstance(x, Node) and x.kind == "block")]
            elif old.kind == "expr":
                options = [Node("leaf", "1'b1"), *(x for x in old.parts if isinstance(x, Node))]
            elif old.kind == "fixed":
                options = [x for x in old.parts if isinstance(x, Node)]
            else:
                options = []
            for new in options:
                if time.monotonic() > end or str(new) == str(old):
                    continue
                parent.parts[k] = new
                try:
                    ok = fails(trial)
                except Exception:   # The smaller text is not a program.
                    ok = False
                if ok:
                    changed = True
                    break
                parent.parts[k] = old
    return trial

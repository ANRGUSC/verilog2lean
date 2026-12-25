"""alu_flags: ALU with carry, overflow, zero and sign flags, and a signed and an unsigned less-than."""
ABOUT = 'ALU with carry, overflow, zero and sign flags, and a signed and an unsigned less-than.'
CLAUSES = [
    '11.4.12 concatenation operators',
    '11.4.4 relational operators',
    '11.4.10 shift operators',
]
CONSTRUCTS = ['ALU', 'concatenated target', 'borrow', '$signed comparison']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'op': 3, 'a': 8, 'b': 8}, 'outputs': {'y': 8, 'c': 1, 'v': 1, 'z': 1, 'n': 1}}
EXPECT = 'accept'


def mask(w):
    return (1 << w) - 1


def sx(v, w):
    """The w-bit pattern v read as a two's complement number."""
    v &= mask(w)
    return v - (1 << w) if v >> (w - 1) & 1 else v


def mix(rng, ports, directed, n, reset, bias):
    """Directed samples first (after reset), then a mix of corner and random values."""
    def val(name, w):
        if name in bias:
            return int(rng.random() < bias[name])
        r = rng.random()
        if w > 1 and r < 0.35:
            return rng.choice([0, 1, mask(w), 1 << (w - 1), mask(w) >> 1, mask(w) - 1])
        return rng.getrandbits(w)
    rows = []
    for k in range(n):
        s = {p: val(p, w) for p, w in ports.items()}
        d = k - (2 if reset else 0)
        for r, active in reset.items():
            on = k < 2 or (d >= len(directed) and rng.random() < 0.04)
            s[r] = active if on else 1 - active
        if 0 <= d < len(directed):
            s.update(directed[d])
        rows.append(s)
    return rows


class NS:
    def __init__(self, d):
        self.__dict__.update(d)


class Base:
    """start(): unknown state (None). settle(i): level-sensitive effects (async reset, latches).
    tick(i, edges): one full clock pulse, inputs held. out(i): name -> int, None (all x/z) or (value, known)."""
    def __init__(self):
        self.start()

    def start(self):
        pass

    def settle(self, i):
        pass

    def tick(self, i, edges):
        pass

    def outputs(self, inputs):
        i = NS(inputs)
        self.settle(i)
        res = {}
        for k, v in self.out(i).items():
            m = mask(PORTS["outputs"][k])
            if v is None:
                v = (0, 0)
            elif not isinstance(v, tuple):
                v = (int(v), m)
            res[k] = (v[0] & v[1] & m, v[1] & m)
        return res

    def clock(self, inputs, edges):
        i = NS(inputs)
        self.settle(i)
        self.tick(i, edges)
        self.settle(i)

SAMPLES = 120
RESET = {}
BIAS = {}
DIRECTED = [dict(op=o, a=x, b=y) for o in range(8) for x, y in ((0x80, 0x80), (0x80, 1), (0x7F, 0xFF), (3, 3))]


class Reference(Base):
    def out(self, i):
        a, b, sa, sb = i.a, i.b, sx(i.a, 8), sx(i.b, 8)
        c = v = 0
        if i.op == 0:
            y, c, v = a + b, a + b > 255, not -128 <= sa + sb <= 127
        elif i.op == 1:
            y, c, v = a - b, a < b, not -128 <= sa - sb <= 127
        else:
            y = {2: int(sa < sb), 3: int(a < b), 4: sa // 2 ** (b % 8), 5: a // 2 ** (b % 8),
                 6: 255 - (a | b), 7: b}[i.op]
        y %= 256
        return dict(y=y, c=c, v=v, z=y == 0, n=y > 127)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

"""compound_assign: Compound assignment evaluates its right side at the width of the target and wraps."""
ABOUT = 'Compound assignment evaluates its right side at the width of the target and wraps.'
CLAUSES = [
    '11.4.1 assignment operators',
    '11.4.2 increment and decrement operators',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['+=', '-=', '<<=', '>>>=', '^=', '++']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8, 'b': 8, 's': 8}, 'outputs': {'y': 8, 'z': 8, 'w': 8}}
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
DIRECTED = [dict(a=255, b=1, s=0x80), dict(a=200, b=100, s=0xFF), dict(a=3, b=15, s=1)]


class Reference(Base):
    def out(self, i):
        t = ((i.a + i.b) % 256 // 2) ^ i.b
        # w *= e means w = w * (e): e is context determined at 8 bits, so 15 + 1 is 16
        return dict(y=t + 1, z=(sx(i.s, 8) >> 2) - 3, w=i.a * (i.b % 16 + 1))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

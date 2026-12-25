"""fixed_point: Q4.4 signed multiply with rounding half up, truncation and a leaky integrator."""
ABOUT = 'Q4.4 signed multiply with rounding half up, truncation and a leaky integrator.'
CLAUSES = [
    '11.4.10 shift operators',
    '11.8.1 rules for expression types',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['fixed point', 'rounding constant', 'arithmetic shift of a product']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'x': 8, 'k': 8}, 'outputs': {'rnd': 12, 'flr': 12, 'tz': 8, 'acc': 12}}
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
BIAS = {}
RESET = dict(rst=1)
DIRECTED = [dict(x=0x80, k=0x80), dict(x=0xFF, k=1), dict(x=0xFF, k=8), dict(x=0x7F, k=0x80), dict(x=0xF1, k=0x10), dict(x=1, k=8)]


class Reference(Base):
    def start(self):
        self.a = None

    def out(self, i):
        x, k = sx(i.x, 8), sx(i.k, 8)
        return dict(rnd=(2 * x * k + 16) // 32, flr=x * k // 16, tz=abs(x) // 16 * (-1 if x < 0 else 1), acc=self.a)

    def tick(self, i, edges):
        # |acc| stays below 4 * 128 + 4, so it never wraps
        self.a = 0 if i.rst else self.a - self.a // 4 + sx(i.x, 8)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

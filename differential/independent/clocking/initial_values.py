"""initial_values: Registers that start from declaration initialisers and an initial block and have no reset at all."""
ABOUT = 'Registers that start from declaration initialisers and an initial block and have no reset at all.'
CLAUSES = [
    '6.8 variable declarations',
    '9.2.1 initial procedures',
]
CONSTRUCTS = ['variable initialiser', 'initial block', 'no reset']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'en': 1}, 'outputs': {'a': 4, 'b': 4, 'ring': 8, 'never': 1}}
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

DIRECTED = []
SAMPLES = 120
RESET = {}
BIAS = {}
class Reference(Base):
    def start(self):
        self.n = self.t = 0

    def out(self, i):
        # a = 12 + n and b = 6 - n, so a = 12 and b = 0 never meet
        r = 0b01001001 << self.t % 8
        return dict(a=12 + self.n, b=6 - self.n, ring=r % 256 | r // 256, never=1)

    def tick(self, i, edges):
        self.n += i.en
        self.t += 1


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

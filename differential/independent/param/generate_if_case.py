"""generate_if_case: Generate if and case choose hardware, and the branch not taken may hold code that would not fit."""
ABOUT = 'Generate if and case choose hardware, and the branch not taken may hold code that would not fit.'
CLAUSES = [
    '27.5 conditional generate constructs',
    '27.6 external names for unnamed generate blocks',
]
CONSTRUCTS = ['generate if', 'generate case', 'unselected branch']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8}, 'outputs': {'w0': 8, 'w5': 8, 'n0': 4, 'n1': 4, 'n2': 4, 'n3': 4}}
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
    def out(self, i):
        lo, hi = i.a % 16, i.a // 16
        return dict(w0=lo * 16 + hi, w5=hi * 16 + 5, n0=15 - lo, n1=lo * 2, n2=lo * 4, n3=15)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

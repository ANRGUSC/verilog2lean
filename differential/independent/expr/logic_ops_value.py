"""logic_ops_value: Logical operators give one unsigned bit and test the whole operand, not bit 0."""
ABOUT = 'Logical operators give one unsigned bit and test the whole operand, not bit 0.'
CLAUSES = [
    '11.4.7 logical operators',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['&&', '||', '!', 'implicit truth of a vector']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'b': 4, 's': 4}, 'outputs': {'y_and': 1, 'y_or': 1, 'y_bit': 1, 'y_if': 1, 'y_trunc': 1, 'add': 4}}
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
DIRECTED = [dict(a=2, b=4, s=8), dict(a=2, b=2, s=0), dict(a=0, b=8, s=0), dict(a=8, b=8, s=2)]


class Reference(Base):
    def out(self, i):
        x, y = i.a > 0, i.b > 0
        return dict(y_and=x and y, y_or=i.s > 0 or i.a % 2 == 1, y_bit=i.a % 2 and i.b % 2, y_trunc=i.a % 2,
                    y_if=i.a != i.b, add=int(x and y) + int(x or y) + int(i.s == 0))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

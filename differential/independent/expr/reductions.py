"""reductions: Reduction operators on whole expressions whose operand is self determined."""
ABOUT = 'Reduction operators on whole expressions whose operand is self determined.'
CLAUSES = [
    '11.4.9 reduction operators',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['reduction &', '|', '^', '~&', '~|', '~^']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 5, 'b': 5}, 'outputs': {'r_and': 1, 'r_or': 1, 'r_xor': 1, 'r_nand': 1, 'r_nor': 1, 'r_xnor': 1, 'sum_or': 1, 'sum_or_wide': 1, 'count': 4, 'minus_red': 4}}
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
DIRECTED = [dict(a=31, b=1), dict(a=16, b=16), dict(a=0, b=0), dict(a=31, b=0), dict(a=30, b=2)]


class Reference(Base):
    def out(self, i):
        al, an, od = i.a == 31, i.a != 0, bin(i.a).count("1") % 2
        s = i.a + i.b
        return dict(r_and=al, r_or=an, r_xor=od, r_nand=not al, r_nor=not an, r_xnor=1 - od,
                    sum_or=s % 32 != 0, sum_or_wide=s != 0, count=al + an + od, minus_red=-int(al))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

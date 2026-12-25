"""ternary_sign: The unselected branch of a conditional still decides the sign and width of the result."""
ABOUT = 'The unselected branch of a conditional still decides the sign and width of the result.'
CLAUSES = [
    '11.4.11 conditional operator',
    '11.8.1 rules for expression types',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['conditional operator', 'signed', 'extension']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'sel': 1, 's4': 4, 's6': 6, 'u6': 6}, 'outputs': {'y_mixed': 12, 'y_signed': 12, 'y_cat': 12, 'y_add': 7}}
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
DIRECTED = [dict(sel=1, s4=8, s6=0, u6=0), dict(sel=0, s4=8, s6=32, u6=63), dict(sel=1, s4=15, s6=1, u6=1)]


class Reference(Base):
    def out(self, i):
        p = sx(i.s4, 4) if i.sel else sx(i.s6, 6)
        return dict(y_mixed=i.s4 if i.sel else i.u6, y_signed=p, y_cat=p & 63, y_add=p + 1)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

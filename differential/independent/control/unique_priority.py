"""unique_priority: unique, unique0 and priority qualifiers on full and non-overlapping decisions do not change the result."""
ABOUT = 'unique, unique0 and priority qualifiers on full and non-overlapping decisions do not change the result.'
CLAUSES = [
    '12.5.3 unique-case, unique0-case, and priority-case',
    '12.4.2 unique-if, unique0-if, and priority-if',
]
CONSTRUCTS = ['unique case', 'priority casez', 'unique0 if']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'s': 2, 'r': 3, 'a': 4, 'b': 4, 'c': 4, 'd': 4}, 'outputs': {'m': 4, 'p': 2, 'w': 4}}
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
DIRECTED = [dict(s=x, r=y) for x in range(4) for y in range(8)]


class Reference(Base):
    def out(self, i):
        return dict(m=[i.a, i.b, i.c, i.d][i.s], p=i.r.bit_length(),
                    w={1: i.a + i.b, 2: i.c - i.d}.get(i.s, 0))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

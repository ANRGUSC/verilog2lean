"""concat_repl: Concatenation, replication, nested replication and a concatenation as assignment target."""
ABOUT = 'Concatenation, replication, nested replication and a concatenation as assignment target.'
CLAUSES = [
    '11.4.12 concatenation operators',
    '11.4.12.1 replication operator',
    '10.7 assignment extension and truncation',
]
CONSTRUCTS = ['concatenation', 'replication', 'concatenated left-hand side']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 's': 4, 'c': 1}, 'outputs': {'r3': 12, 'nest': 12, 'sgn_cat': 12, 'co': 1, 'sum': 4, 'manual_sx': 8, 'hi_lo': 8}}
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
DIRECTED = [dict(a=15, s=15, c=1), dict(a=8, s=8, c=0), dict(a=1, s=8, c=1)]


class Reference(Base):
    def out(self, i):
        g = (i.a % 4) << 4 | (i.c << 1 | i.a >> 3) * 5
        t = i.a + i.s + i.c
        return dict(r3=i.a * 0x111, nest=g << 6 | g, sgn_cat=i.s * 4 + i.s % 4, co=t >> 4, sum=t % 16,
                    manual_sx=sx(i.s, 4), hi_lo=i.s << 4 | i.a)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

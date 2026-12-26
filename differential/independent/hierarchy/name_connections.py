"""name_connections: Implicit .name and .* connections next to explicit overrides and an open output."""
ABOUT = 'Implicit .name and .* connections next to explicit overrides and an open output.'
CLAUSES = [
    '23.3.2.3 connecting module instance using implicit named port connections (.name)',
    '23.3.2.4 connecting module instance using wildcard named port connections (.*)',
]
CONSTRUCTS = ['.name', '.*', 'unconnected output']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'b': 4, 'sub': 1}, 'outputs': {'y': 4, 'y2': 4, 'y3': 4, 'z': 1, 'z2': 1, 'c': 1}}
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
DIRECTED = [dict(a=3, b=3, sub=1), dict(a=0, b=1, sub=1), dict(a=15, b=1, sub=0), dict(a=0, b=0, sub=0)]


class Reference(Base):
    def out(self, i):
        t = i.a - i.b if i.sub else i.a + i.b
        y2 = (i.a - t) % 16
        return dict(y=t, z=t % 16 == 0, c=not 0 <= t <= 15, y2=y2, z2=y2 == 0,
                    y3=i.b - i.a if i.sub else i.b + i.a)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

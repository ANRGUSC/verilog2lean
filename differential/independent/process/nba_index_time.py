"""nba_index_time: The index and right side of a nonblocking write are evaluated when the statement runs, not when the update lands."""
ABOUT = 'The index and right side of a nonblocking write are evaluated when the statement runs, not when the update lands.'
CLAUSES = [
    '10.4.2 nonblocking procedural assignments',
    '4.9.4 nonblocking assignment',
]
CONSTRUCTS = ['nonblocking array write', 'blocking index']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'step': 2, 'd': 4}, 'outputs': {'r0': 4, 'r1': 4, 'r2': 4, 'r3': 4, 'ptr': 2}}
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
DIRECTED = [dict(step=0, d=5), dict(step=1, d=3), dict(step=3, d=1), dict(step=0, d=8)]


class Reference(Base):
    def start(self):
        self.r, self.p = [None] * 4, None

    def out(self, i):
        return dict(r0=self.r[0], r1=self.r[1], r2=self.r[2], r3=self.r[3], ptr=self.p)

    def tick(self, i, edges):
        if i.rst:
            self.r, self.p = [0, 1, 2, 3], 0
            return
        old = list(self.r)
        second = (self.p + i.step) % 4
        self.r[self.p] = i.d
        self.r[second] = (old[second] + i.d) % 16
        self.p = (second + 1) % 4


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

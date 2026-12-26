"""arbiters: A fixed-priority arbiter by two's complement and a round-robin arbiter with a rotating mask."""
ABOUT = "A fixed-priority arbiter by two's complement and a round-robin arbiter with a rotating mask."
CLAUSES = [
    '11.4.8 bitwise operators',
    '11.4.3 arithmetic operators',
    '12.7.1 the for-loop',
]
CONSTRUCTS = ['arbiter', 'r & -r', 'mask', 'thermometer code']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'hold': 1, 'req': 4}, 'outputs': {'fix': 4, 'rr': 4}}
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
DIRECTED = [dict(req=15, hold=0)] * 6 + [dict(req=9, hold=0)] * 3 + [dict(req=0, hold=0), dict(req=4, hold=1), dict(req=5, hold=0)]


class Reference(Base):
    def start(self):
        self.nxt = None                 # first index to look at

    def pick(self, i):
        return next(((self.nxt + k) % 4 for k in range(4) if i.req >> (self.nxt + k) % 4 & 1), None)

    def out(self, i):
        fix = next((1 << k for k in range(4) if i.req >> k & 1), 0)
        if self.nxt is None:
            return dict(fix=fix, rr=(0, 15 - i.req))       # only requesters can be granted
        g = self.pick(i)
        return dict(fix=fix, rr=0 if g is None else 1 << g)

    def tick(self, i, edges):
        if i.rst:
            self.nxt = 0
        elif not i.hold and i.req:
            self.nxt = (self.pick(i) + 1) % 4


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

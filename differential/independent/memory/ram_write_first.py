"""ram_write_first: Synchronous RAM with new-data read behaviour, once by a blocking write and once by a registered address."""
ABOUT = 'Synchronous RAM with new-data read behaviour, once by a blocking write and once by a registered address.'
CLAUSES = [
    '7.4.3 operations on arrays',
    '10.4.1 blocking procedural assignments',
]
CONSTRUCTS = ['memory', 'write first', 'blocking memory write', 'registered address']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'we': 1, 'a': 2, 'd': 6}, 'outputs': {'q_blk': 6, 'q_adr': 6}}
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
DIRECTED = [dict(we=0, a=x) for x in range(4)] + [dict(we=1, a=2, d=60), dict(we=1, a=2, d=61), dict(we=0, a=1)]


class Reference(Base):
    # both forms deliver the word as it stands after the write; after reset m[0] = 0
    def start(self):
        self.m = self.q = None

    def out(self, i):
        return dict(q_blk=self.q, q_adr=self.q)

    def tick(self, i, edges):
        if i.rst:
            self.m, self.q = [0, 1, 2, 3], 0
        else:
            if i.we:
                self.m[i.a] = i.d
            self.q = self.m[i.a]


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

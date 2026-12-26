"""last_nba_wins: Several nonblocking assignments to one register in one block: the last one executed wins for each bit."""
ABOUT = 'Several nonblocking assignments to one register in one block: the last one executed wins for each bit.'
CLAUSES = [
    '10.4.2 nonblocking procedural assignments',
    '4.6 determinism',
]
CONSTRUCTS = ['multiple nonblocking', 'partial overlap', 'default then override']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'x': 1, 'y': 1, 'd': 8}, 'outputs': {'q': 8}}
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
DIRECTED = [dict(x=1, y=0, d=0xA5), dict(x=0, y=1, d=0xA5), dict(x=1, y=1, d=0x3C), dict(x=0, y=0)]


class Reference(Base):
    def start(self):
        self.q = None

    def out(self, i):
        return dict(q=self.q)

    def tick(self, i, edges):
        if i.rst:
            self.q = 15
            return
        n = (self.q + 1) % 256
        if i.x:
            n = n & 0xF0 | i.d & 15
        if i.y:
            n = n & 0b11000011 | (i.d >> 4) << 2
        if i.x and i.y:
            n = n & 127 | (128 if self.q < 128 else 0)
        self.q = n


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

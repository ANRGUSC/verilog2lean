"""reset_variants: Four registers with synchronous and asynchronous resets of both polarities."""
ABOUT = 'Four registers with synchronous and asynchronous resets of both polarities.'
CLAUSES = [
    '9.2.2.4 sequential logic always_ff procedure',
    '9.4.2 event control',
]
CONSTRUCTS = ['sync reset', 'async reset', 'active low', 'active high', 'reset value']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'arst': 1, 'arst_n': 0}
PORTS = {'inputs': {'srst': 1, 'srst_n': 1, 'arst': 1, 'arst_n': 1, 'd': 4}, 'outputs': {'qs': 4, 'qsn': 4, 'qa': 4, 'qan': 4}}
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

DIRECTED = []
SAMPLES = 120
BIAS = {}
RESET = dict(srst=1, srst_n=0, arst=1, arst_n=0)


class Reference(Base):
    def start(self):
        self.s = self.sn = self.a = self.an = None

    def settle(self, i):
        if i.arst:
            self.a = 3
        if not i.arst_n:
            self.an = 4

    def out(self, i):
        return dict(qs=self.s, qsn=self.sn, qa=self.a, qan=self.an)

    def tick(self, i, edges):
        self.s = 1 if i.srst else (self.s + i.d) % 16
        self.sn = self.sn ^ i.d if i.srst_n else 2
        if not i.arst:
            self.a = (self.a + i.d) % 16
        if i.arst_n:
            self.an = (self.an - i.d) % 16


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

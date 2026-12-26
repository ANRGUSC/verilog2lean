"""derived_clock: A counter on a clock divided by two flip-flops, with data that comes straight from an input."""
ABOUT = 'A counter on a clock divided by two flip-flops, with data that comes straight from an input.'
CLAUSES = [
    '9.4.2 event control',
    '4.4.2 active and NBA event regions',
]
CONSTRUCTS = ['ripple divider', 'derived clock', 'async reset']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'd': 4}, 'outputs': {'div2': 1, 'div4': 1, 'sum': 4, 'cap': 4}}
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
RESET = dict(rst_n=0)


class Reference(Base):
    # n counts clocks since reset. div2 rises on odd clocks, div4 toggles there.
    # An asynchronous reset may make div4 fall, but cap is itself in reset then.
    def start(self):
        self.n = self.s = self.c = None

    def settle(self, i):
        if not i.rst_n:
            self.n = self.s = self.c = 0

    def out(self, i):
        return dict(div2=self.n % 2, div4=(self.n + 1) // 2 % 2, sum=self.s, cap=self.c)

    def tick(self, i, edges):
        if not i.rst_n:
            return
        self.n += 1
        if self.n % 2:
            self.s = (self.s + i.d) % 16
        if self.n % 4 == 3:
            self.c = i.d


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

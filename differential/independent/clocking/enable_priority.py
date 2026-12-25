"""enable_priority: Reset, clear, load and enable with an explicit order, plus a register without reset next to one with it."""
ABOUT = 'Reset, clear, load and enable with an explicit order, plus a register without reset next to one with it.'
CLAUSES = [
    '9.2.2.4 sequential logic always_ff procedure',
    '12.4.1 if-else-if construct',
]
CONSTRUCTS = ['async reset', 'sync clear', 'load', 'enable', 'register without reset in a reset block']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'clr': 1, 'load': 1, 'en': 1, 'up': 1, 'd': 4}, 'outputs': {'q': 4, 'last': 4}}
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
RESET = dict(rst_n=0)
DIRECTED = [dict(clr=1, load=1, en=1, d=9), dict(clr=0, load=1, en=1, d=9), dict(clr=0, load=0, en=1, up=1), dict(clr=1, load=0, en=1), dict(clr=0, load=0, en=1, up=0)]


class Reference(Base):
    def start(self):
        self.q = self.l = None

    def settle(self, i):
        if not i.rst_n:
            self.q = 0

    def out(self, i):
        return dict(q=self.q, last=self.l)

    def tick(self, i, edges):
        if not i.rst_n:
            return
        if i.load:
            self.l = i.d
        if i.clr:
            self.q = 0
        elif i.load:
            self.q = i.d
        elif i.en:
            self.q = (self.q + (1 if i.up else 15)) % 16


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

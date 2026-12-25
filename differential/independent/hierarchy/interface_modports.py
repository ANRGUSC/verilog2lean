"""interface_modports: A valid/ready producer and consumer joined by an interface with modports and a parameter."""
ABOUT = 'A valid/ready producer and consumer joined by an interface with modports and a parameter.'
CLAUSES = [
    '25.5 modports',
    '25.3 interface syntax',
    '25.8 parameterized interfaces',
]
CONSTRUCTS = ['interface', 'modport', 'interface parameter', 'signal in interface body']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'go': 1, 'open': 1}, 'outputs': {'valid': 1, 'data': 6, 'sum': 8}}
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
DIRECTED = [dict(go=1, open=0), dict(go=0, open=0), dict(go=0, open=1), dict(go=1, open=1), dict(go=1, open=1), dict(go=1, open=1)]


class Reference(Base):
    def start(self):
        self.v = self.d = self.s = None

    def out(self, i):
        return dict(valid=self.v, data=self.d, sum=self.s)

    def tick(self, i, edges):
        if i.rst:
            self.v = self.d = self.s = 0
        elif not self.v:
            self.v = i.go
        elif i.open:
            self.s = (self.s + self.d) % 256
            self.d = (self.d + 5) % 64
            self.v = i.go


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

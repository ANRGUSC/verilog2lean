"""swap_lhs: Selects on both sides of clocked assignments: rotate, swap and a dynamic nibble write."""
ABOUT = 'Selects on both sides of clocked assignments: rotate, swap and a dynamic nibble write.'
CLAUSES = [
    '10.4.2 nonblocking procedural assignments',
    '11.4.12 concatenation operators',
    '11.5.1 vector bit-select and part-select addressing',
]
CONSTRUCTS = ['concatenated target', 'dynamic part write', 'nonblocking']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'op': 2, 'n': 2, 'v': 4}, 'outputs': {'q': 16, 'f': 1}}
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
DIRECTED = [dict(op=0), dict(op=1), dict(op=1), dict(op=2, n=3, v=15), dict(op=3, n=3, v=1), dict(op=1), dict(op=2, n=0, v=0)]


class Reference(Base):
    def start(self):
        self.q = self.f = None

    def out(self, i):
        return dict(q=self.q, f=self.f)

    def tick(self, i, edges):
        if i.rst:
            self.q, self.f = 0x1234, 0
        elif i.op == 0:
            self.q = (self.q % 256) * 256 + self.q // 256
        elif i.op == 1:
            self.q, self.f = (self.q * 2 + self.f) % 65536, self.q >> 15
        else:
            h = list(format(self.q, "04x"))
            old = int(h[3 - i.n], 16)
            h[3 - i.n] = format(i.v if i.op == 2 else old ^ i.v, "x")
            self.q = int("".join(h), 16)
            if i.op == 3:
                self.f = bin(i.v).count("1") % 2


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

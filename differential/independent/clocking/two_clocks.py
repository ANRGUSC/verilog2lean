"""two_clocks: Two unrelated clocks: a toggle request crosses through a two-stage synchroniser into a pulse counter."""
ABOUT = 'Two unrelated clocks: a toggle request crosses through a two-stage synchroniser into a pulse counter.'
CLAUSES = [
    '9.4.2 event control',
    '4.4.2 active and NBA event regions',
]
CONSTRUCTS = ['two clocks', 'synchroniser', 'toggle handshake']
CLOCKS = {'ca': 'posedge', 'cb': 'posedge'}
ASYNC = {'rst': 1}
PORTS = {'inputs': {'rst': 1, 'req': 1}, 'outputs': {'tog': 1, 'sync': 3, 'na': 4, 'nb': 4, 'pulse': 1}}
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
RESET = dict(rst=1)


class Reference(Base):
    # when both clocks tick together, cb still sees the toggle from before the edge
    def start(self):
        self.t = self.s = self.na = self.nb = None

    def settle(self, i):
        if i.rst:
            self.t, self.s, self.na, self.nb = 0, (0, 0, 0), 0, 0

    def out(self, i):
        s0, s1, s2 = self.s
        return dict(tog=self.t, sync=s2 * 4 + s1 * 2 + s0, na=self.na, nb=self.nb, pulse=s1 != s2)

    def tick(self, i, edges):
        if i.rst:
            return
        t = self.t
        if "ca" in edges:
            self.na = (self.na + 1) % 16
            self.t = t ^ i.req
        if "cb" in edges:
            if self.s[1] != self.s[2]:
                self.nb = (self.nb + 1) % 16
            self.s = (t, self.s[0], self.s[1])


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

"""skid_buffer: Two-entry skid buffer with registered ready on a valid/ready stream."""
ABOUT = 'Two-entry skid buffer with registered ready on a valid/ready stream.'
CLAUSES = [
    '9.2.2.4 sequential logic always_ff procedure',
    '10.4.2 nonblocking procedural assignments',
]
CONSTRUCTS = ['valid/ready', 'skid register', 'registered ready']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'iv': 1, 'ordy': 1, 'id': 8}, 'outputs': {'irdy': 1, 'ov': 1, 'od': 8}}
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
DIRECTED = [dict(iv=1, ordy=0, id=1), dict(iv=1, ordy=0, id=2), dict(iv=1, ordy=0, id=3), dict(iv=1, ordy=1, id=3), dict(iv=1, ordy=1, id=3), dict(iv=0, ordy=1), dict(iv=0, ordy=1)]


class Reference(Base):
    # a queue of at most two words; the producer may write while the second place was free
    def start(self):
        self.q = None

    def out(self, i):
        if self.q is None:
            return dict(irdy=None, ov=None, od=None)
        return dict(irdy=len(self.q) < 2, ov=len(self.q) > 0, od=self.q[0] if self.q else 0)

    def tick(self, i, edges):
        if i.rst:
            self.q = []
            return
        take = i.iv and len(self.q) < 2
        if i.ordy:
            self.q = self.q[1:]
        if take:
            self.q.append(i.id)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

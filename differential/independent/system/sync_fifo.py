"""sync_fifo: Five-word FIFO with wrapping pointers, a count and simultaneous push and pop."""
ABOUT = 'Five-word FIFO with wrapping pointers, a count and simultaneous push and pop.'
CLAUSES = [
    '7.4.3 operations on arrays',
    '10.4.2 nonblocking procedural assignments',
]
CONSTRUCTS = ['FIFO', 'pointer wrap at a depth that is not a power of two', 'full and empty', 'case on concatenation']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'push': 1, 'pop': 1, 'din': 4}, 'outputs': {'dout': 4, 'full': 1, 'empty': 1, 'count': 3}}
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

RESET = dict(rst_n=0)
DIRECTED = [dict(push=1, pop=1, din=7)] + [dict(push=1, pop=0, din=x) for x in range(6)] + [dict(push=1, pop=1, din=9)] * 2 + [dict(push=0, pop=1)] * 7
BIAS = dict(push=0.6)
SAMPLES = 180


class Reference(Base):
    def start(self):
        self.q = None

    def settle(self, i):
        if not i.rst_n:
            self.q = []

    def out(self, i):
        return dict(dout=self.q[0] if self.q else 0, full=len(self.q) == 5, empty=not self.q, count=len(self.q))

    def tick(self, i, edges):
        if not i.rst_n:
            return
        room = len(self.q) < 5 or i.pop
        if i.pop:
            self.q = self.q[1:]
        if i.push and room:
            self.q.append(i.din)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

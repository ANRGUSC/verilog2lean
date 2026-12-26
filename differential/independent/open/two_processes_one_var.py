"""two_processes_one_var: One register written by two clocked processes with nonblocking assignments."""
ABOUT = 'One register written by two clocked processes with nonblocking assignments.'
CLAUSES = [
    '9.2.2.4 sequential logic always_ff procedure',
    '4.8 race conditions',
    '4.7 nondeterminism',
]
CONSTRUCTS = ['multiple procedural drivers', 'race of nonblocking assignments']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'sa': 1, 'sb': 1, 'a': 4, 'b': 4}, 'outputs': {'q': 4}}
EXPECT = 'refuse'
WHY = 'When both conditions hold the last update depends on the order of the processes.'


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
DIRECTED = [dict(sa=1, sb=0), dict(sa=0, sb=1), dict(sa=1, sb=1, a=3, b=12), dict(sa=0, sb=0), dict(sa=1, sb=1, a=9, b=9)]


class Reference(Base):
    def start(self):
        self.q = None

    def out(self, i):
        return dict(q=self.q)

    def tick(self, i, edges):
        if i.rst:
            self.q = 0
        elif i.sa and i.sb:
            self.q = (i.a, 15 ^ i.a ^ i.b)
        elif i.sa or i.sb:
            self.q = i.a if i.sa else i.b


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

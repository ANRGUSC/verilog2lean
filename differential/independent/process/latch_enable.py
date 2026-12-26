"""latch_enable: Transparent latches, one with an enable and one with a clear, feeding a flip-flop."""
ABOUT = 'Transparent latches, one with an enable and one with a clear, feeding a flip-flop.'
CLAUSES = [
    '9.2.2.3 latched logic always_latch procedure',
    '9.2.2.4 sequential logic always_ff procedure',
]
CONSTRUCTS = ['always_latch', 'inferred latch', 'flip-flop after latch']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'en': 1, 'clr': 1, 'd': 4}, 'outputs': {'lq': 4, 'cq': 4, 'fq': 4}}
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
RESET = {}
BIAS = {}
DIRECTED = [dict(en=0, clr=0), dict(en=0, clr=1), dict(en=1, clr=0, d=5), dict(en=0, clr=0, d=9), dict(en=0, clr=1, d=9), dict(en=0, clr=0, d=2)]


class Reference(Base):
    def start(self):
        self.l = self.c = self.f = None

    def settle(self, i):
        if i.en:
            self.l = i.d
        if i.clr:
            self.c = 0
        elif i.en:
            self.c = 15 - i.d

    def out(self, i):
        return dict(lq=self.l, cq=self.c, fq=self.f)

    def tick(self, i, edges):
        self.f = None if self.l is None or self.c is None else self.l ^ self.c


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

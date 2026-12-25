"""pipeline_stall: Three-stage pipeline with stall and flush, valid bits and data that travels with them."""
ABOUT = 'Three-stage pipeline with stall and flush, valid bits and data that travels with them.'
CLAUSES = [
    '10.4.2 nonblocking procedural assignments',
    '9.2.2.4 sequential logic always_ff procedure',
]
CONSTRUCTS = ['pipeline', 'stall', 'flush', 'bubble', 'several always_ff blocks']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'iv': 1, 'stall': 1, 'flush': 1, 'a': 8, 'b': 8}, 'outputs': {'v1': 1, 'v2': 1, 'v3': 1, 'o': 9}}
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
RESET = dict(rst=1)
DIRECTED = [dict(iv=1, stall=0, flush=0, a=255, b=255), dict(iv=1, stall=1, flush=0), dict(iv=1, stall=0, flush=0, a=1, b=2), dict(iv=0, stall=1, flush=1), dict(iv=0, stall=0, flush=0)]
BIAS = dict(iv=0.7, stall=0.25, flush=0.1)


class Reference(Base):
    # an instruction is its sum; None is a bubble. s1val is the sum of the operands held in stage 1
    def start(self):
        self.s1 = self.s2 = None

    def out(self, i):
        if self.s1 is None:
            return dict(v1=None, v2=None, v3=None, o=None)
        return dict(v1=self.s1[0], v2=self.s2[0], v3=self.v3, o=self.o)

    def tick(self, i, edges):
        if i.rst:
            self.s1 = self.s2 = (0, 0)
            self.v3 = self.o = 0
            return
        self.v3 = self.s2[0]
        if self.s2[0]:
            t = self.s2[1]
            self.o = 511 - t if t > 255 else t
        self.s2 = (int(self.s1[0] and not i.stall and not i.flush), self.s1[1])
        kept = self.s1 if i.stall else (i.iv, i.a + i.b)
        self.s1 = (0 if i.flush else kept[0], kept[1])


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

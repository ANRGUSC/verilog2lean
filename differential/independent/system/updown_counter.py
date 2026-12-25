"""updown_counter: Up/down counter that saturates at both ends next to a modulo-10 counter with carry out."""
ABOUT = 'Up/down counter that saturates at both ends next to a modulo-10 counter with carry out.'
CLAUSES = [
    '11.4.3 arithmetic operators',
    '9.2.2.4 sequential logic always_ff procedure',
]
CONSTRUCTS = ['counter', 'saturation', 'terminal count']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'en': 1, 'up': 1}, 'outputs': {'sat': 3, 'bcd': 4, 'tc': 1}}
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

RESET = dict(rst=1)
DIRECTED = [dict(en=1, up=1)] * 12 + [dict(en=1, up=0)] * 13
BIAS = dict(en=0.8)
SAMPLES = 160


class Reference(Base):
    def start(self):
        self.s = self.b = None

    def out(self, i):
        return dict(sat=self.s, bcd=self.b, tc=None if self.b is None else self.b == (9 if i.up else 0))

    def tick(self, i, edges):
        if i.rst:
            self.s, self.b = 4, 0
        elif i.en:
            step = 1 if i.up else -1
            self.s = min(7, max(0, self.s + step))
            self.b = (self.b + step) % 10


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

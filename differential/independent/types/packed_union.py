"""packed_union: A packed union gives several views of the same bits."""
ABOUT = 'A packed union gives several views of the same bits.'
CLAUSES = [
    '7.3.1 packed unions',
    '7.2.1 packed structures',
]
CONSTRUCTS = ['packed union', 'struct view', 'array view']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'raw': 16, 'b': 8, 's': 1}, 'outputs': {'y': 16, 'exp': 8, 'sgn': 1}}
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
DIRECTED = [dict(raw=0x7F80, b=0, s=1), dict(raw=0, b=0x80, s=1), dict(raw=0xFFFF, b=0, s=0)]


class Reference(Base):
    def out(self, i):
        y = i.b << 8 | i.raw & 255 if i.s else i.raw & 0xFF00 | i.b
        y |= 1
        return dict(y=y, exp=i.raw >> 7 & 255, sgn=y >> 15)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

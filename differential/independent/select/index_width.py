"""index_width: Index arithmetic is self determined: a sized sum wraps, an unsized one does not."""
ABOUT = 'Index arithmetic is self determined: a sized sum wraps, an unsized one does not.'
CLAUSES = [
    '11.5.1 vector bit-select and part-select addressing',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['variable bit select', 'index expression']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'d': 8, 'i': 3, 'j': 3}, 'outputs': {'wrap_add': 1, 'wrap_sub': 1, 'guarded': 1, 'pair': 2}}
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
DIRECTED = [dict(d=0x01, i=7, j=1), dict(d=0x80, i=0, j=0), dict(d=0x81, i=7, j=7), dict(d=0xC0, i=6, j=2)]


class Reference(Base):
    def out(self, i):
        b = [(i.d >> k) & 1 for k in range(8)]
        return dict(wrap_add=b[(i.i + i.j) % 8], wrap_sub=b[(i.i + 7) % 8],
                    guarded=b[i.i + 1] if i.i < 7 else 0, pair=(i.d >> (i.i // 2 * 2)) & 3)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

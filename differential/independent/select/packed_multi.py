"""packed_multi: Two- and three-dimensional packed arrays: element, slice, bit and whole-vector access."""
ABOUT = 'Two- and three-dimensional packed arrays: element, slice, bit and whole-vector access.'
CLAUSES = [
    '7.4.1 packed arrays',
    '7.4.5 multidimensional arrays',
    '7.4.6 indexing and slicing of arrays',
]
CONSTRUCTS = ['multidimensional packed array', 'element slice', 'mixed ranges']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'p': 32, 'i': 2, 'j': 3}, 'outputs': {'elem': 8, 'lastdim': 8, 'abit': 1, 'mid': 16, 'nib': 4, 'swapped': 32, 'wr': 32}}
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
DIRECTED = [dict(p=0x44332211, i=x, j=y) for x in range(4) for y in (0, 4, 7)]


class Reference(Base):
    def out(self, i):
        by = [(i.p >> 8 * k) & 255 for k in range(4)]
        e = by[i.i]
        # j & (3'd4) is the start: + binds tighter than &, but +: is not an operator
        return dict(elem=e, abit=(e >> i.j) & 1, mid=by[2] << 8 | by[1], nib=(e >> (i.j & 4)) & 15,
                    swapped=int.from_bytes(bytes(by), "big"), lastdim=by[2], wr=i.p ^ (8 << 8 * i.i))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

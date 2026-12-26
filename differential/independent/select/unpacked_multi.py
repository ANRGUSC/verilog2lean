"""unpacked_multi: Two-dimensional unpacked register array with full reset, written at one element and read at another."""
ABOUT = 'Two-dimensional unpacked register array with full reset, written at one element and read at another.'
CLAUSES = [
    '7.4.2 unpacked arrays',
    '7.4.5 multidimensional arrays',
    '7.4.6 indexing and slicing of arrays',
]
CONSTRUCTS = ['unpacked array', 'two indices', 'nested for loop']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'we': 1, 'r': 2, 'c': 2, 'd': 6}, 'outputs': {'q': 6, 'corner': 6}}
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
DIRECTED = [dict(we=0, r=x, c=y) for x in range(4) for y in range(4)]


class Reference(Base):
    def start(self):
        self.m = {}

    def out(self, i):
        return dict(q=self.m.get((i.r, i.c)), corner=self.m.get((3, 0)))

    def tick(self, i, edges):
        if i.rst:
            self.m = {(r, c): 8 * r + c for r in range(4) for c in range(4)}
        elif i.we:
            self.m[i.r, i.c] = i.d


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

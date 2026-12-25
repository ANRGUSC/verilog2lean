"""compare_width: Comparison operands are sized to the wider side, so an overflow is seen or not."""
ABOUT = 'Comparison operands are sized to the wider side, so an overflow is seen or not.'
CLAUSES = [
    '11.6.1 rules for expression bit lengths',
    '11.4.5 equality operators',
    '11.4.4 relational operators',
]
CONSTRUCTS = ['==', '>', 'unary minus', 'inversion in a comparison']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'b': 4, 'c4': 4, 'c5': 5}, 'outputs': {'eq4': 1, 'eq5': 1, 'gt_const': 1, 'inv_eq': 1, 'inv_eq_wide': 1, 'minus_big': 1}}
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
DIRECTED = [dict(a=15, b=1, c4=0, c5=16), dict(a=15, b=1, c4=0, c5=0), dict(a=5, b=10, c4=15, c5=15),
            dict(a=0, b=15, c4=1, c5=15), dict(a=3, b=3), dict(a=3, b=4)]


class Reference(Base):
    def out(self, i):
        s = i.a + i.b
        # 5-bit inversion of a zero extended 4-bit value always has bit 4 set
        return dict(eq4=s % 16 == i.c4, eq5=s == i.c5, gt_const=s > 15, inv_eq=15 - i.a == i.b,
                    inv_eq_wide=0, minus_big=i.a < i.b)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

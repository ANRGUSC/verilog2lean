"""literals: Based, signed, truncated, underscored and negated literals."""
ABOUT = 'Based, signed, truncated, underscored and negated literals.'
CLAUSES = [
    '5.7.1 integer literal constants',
    '11.8.1 rules for expression types',
    '11.3.3 using integer literals in expressions',
]
CONSTRUCTS = ['signed based literal', 'underscore', 'oversized literal', 'negative literal']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'s': 8}, 'outputs': {'k_sb': 16, 'k_ub': 16, 'k_neg_u': 16, 'k_under': 16, 'k_shf': 16, 'add_s': 16, 'add_u': 16, 'ge_m1': 1, 'ge_um1': 1}}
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

RESET = {}
BIAS = {}
DIRECTED = [dict(s=0xFF), dict(s=0), dict(s=0x80), dict(s=0xFE)]
SAMPLES = 60


class Reference(Base):
    def out(self, i):
        v = sx(i.s, 8)
        return dict(k_sb=-2, k_ub=14, k_neg_u=0xFFFF, k_under=0xA0F3, k_shf=-4,
                    add_s=v - 1, add_u=i.s + 15, ge_m1=v >= -1, ge_um1=i.s == 255)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

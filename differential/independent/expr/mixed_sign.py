"""mixed_sign: One unsigned operand turns the whole expression unsigned, so signed operands are zero extended."""
ABOUT = 'One unsigned operand turns the whole expression unsigned, so signed operands are zero extended.'
CLAUSES = [
    '11.8.1 rules for expression types',
    '11.8.2 steps for evaluating an expression',
    '11.4.4 relational operators',
]
CONSTRUCTS = ['signed', 'unsigned', '$signed', 'comparison']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'s': 8, 'u': 8}, 'outputs': {'mixed': 16, 'both': 16, 'lt_mixed': 1, 'lt_signed': 1, 'lt_zero': 1, 'lt_uzero': 1}}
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
DIRECTED = [dict(s=0xFF, u=1), dict(s=0x80, u=0x7F), dict(s=1, u=0xFF), dict(s=0, u=0)]


class Reference(Base):
    def out(self, i):
        a, b = sx(i.s, 8), sx(i.u, 8)
        return dict(mixed=i.s + i.u, both=a + b, lt_mixed=i.s < i.u, lt_signed=a < b,
                    lt_zero=a < 0, lt_uzero=0)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

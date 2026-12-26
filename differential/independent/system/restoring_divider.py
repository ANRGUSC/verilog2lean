"""restoring_divider: Combinational restoring divider unrolled in a loop, with a defined answer for a zero divisor."""
ABOUT = 'Combinational restoring divider unrolled in a loop, with a defined answer for a zero divisor.'
CLAUSES = [
    '12.7.1 the for-loop',
    '11.6.1 rules for expression bit lengths',
    '11.4.4 relational operators',
]
CONSTRUCTS = ['unrolled loop', 'partial remainder with an extra bit']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'n': 8, 'd': 8}, 'outputs': {'q': 8, 'r': 8, 'dz': 1}}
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
DIRECTED = [dict(n=255, d=1), dict(n=255, d=255), dict(n=255, d=128), dict(n=0, d=5), dict(n=7, d=0), dict(n=254, d=255)]


class Reference(Base):
    def out(self, i):
        # by zero every step succeeds: all ones, and the remainder collects the dividend
        q, r = divmod(i.n, i.d) if i.d else (255, i.n)
        return dict(q=q, r=r, dz=i.d == 0)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

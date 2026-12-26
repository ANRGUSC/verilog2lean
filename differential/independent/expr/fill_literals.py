"""fill_literals: Unbased unsized literals take the width of their context."""
ABOUT = 'Unbased unsized literals take the width of their context.'
CLAUSES = [
    '5.7.1 integer literal constants',
    '11.6.1 rules for expression bit lengths',
    '10.7 assignment extension and truncation',
]
CONSTRUCTS = ["'0", "'1", "comparison with '1"]
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 5, 's': 1}, 'outputs': {'ones': 37, 'm': 5, 'z': 5, 'inc': 5, 'all1': 1, 'all0': 1, 'plain1': 1, 'sel': 10}}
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
DIRECTED = [dict(a=31, s=1), dict(a=0, s=0), dict(a=1, s=0), dict(a=1, s=1)]
SAMPLES = 60


class Reference(Base):
    def out(self, i):
        # a + '1 adds the all-ones pattern, that is minus one
        return dict(ones=mask(37), m=31 - i.a, z=0, inc=i.a - 1, all1=i.a == 31, all0=i.a == 0,
                    plain1=i.a == 1, sel=1023 if i.s else i.a)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

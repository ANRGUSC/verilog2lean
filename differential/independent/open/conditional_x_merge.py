"""conditional_x_merge: A conditional with an unknown condition merges its branches bit by bit, and logic with x keeps controlled bits."""
ABOUT = 'A conditional with an unknown condition merges its branches bit by bit, and logic with x keeps controlled bits.'
CLAUSES = [
    '11.4.11 conditional operator',
    '11.4.8 bitwise operators',
    '11.4.7 logical operators',
]
CONSTRUCTS = ['x condition', 'bit merge', 'x & 0', 'x | 1', 'x ^ x']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'b': 4}, 'outputs': {'m': 4, 'land': 4, 'lor': 4, 'lxor': 4, 'sum': 4, 'eq': 1}}
EXPECT = 'open'
WHY = 'The unknown comes from a literal x; the bits that both choices share are fixed, the others are open.'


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
DIRECTED = [dict(a=5, b=5), dict(a=5, b=6), dict(a=0, b=15), dict(a=15, b=15)]


class Reference(Base):
    def out(self, i):
        # one unknown bit makes a sum wholly unknown; an equality is 0 once a pair of known bits differs
        return dict(m=(i.a, 15 ^ i.a ^ i.b), land=(0, 15 - i.a), lor=(15, i.a), lxor=None, sum=None,
                    eq=None if i.a == i.b else 0)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

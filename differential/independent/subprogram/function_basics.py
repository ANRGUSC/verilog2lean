"""function_basics: Functions truncate and extend arguments, return through their name or return, and keep the declared sign."""
ABOUT = 'Functions truncate and extend arguments, return through their name or return, and keep the declared sign.'
CLAUSES = [
    '13.4 functions',
    '13.4.1 return values and void functions',
    '13.5 subroutine calls and argument passing',
]
CONSTRUCTS = ['function', 'return', 'signed return type', 'argument truncation']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8, 's': 4}, 'outputs': {'y_trunc': 8, 'y_early': 8, 'y_name': 8, 'y_sign': 12, 'y_unsign': 12, 'y_argext': 12}}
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
DIRECTED = [dict(a=255, s=8), dict(a=200, s=1), dict(a=201, s=15), dict(a=19, s=7), dict(a=20, s=0), dict(a=21, s=9)]


class Reference(Base):
    def out(self, i):
        c = 200 if i.a > 200 else 20 if i.a < 20 else i.a // 2 * 2
        s = sx(i.s, 4)
        n = sx(-s, 4)
        return dict(y_trunc=(i.a % 16) ** 2, y_early=c, y_name=(c // 16) ** 2 + 1, y_sign=n, y_unsign=n % 16,
                    y_argext=s)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

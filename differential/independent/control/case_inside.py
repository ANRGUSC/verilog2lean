"""case_inside: case inside with ranges, wildcards and single values, first match first."""
ABOUT = 'case inside with ranges, wildcards and single values, first match first.'
CLAUSES = [
    '12.5.4 set membership case statement',
    '11.4.13 set membership operator',
]
CONSTRUCTS = ['case inside', 'value range', 'inside expression']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8, 's': 8}, 'outputs': {'y': 3, 'hit': 1, 'shit': 1}}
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
DIRECTED = [dict(a=x, s=y) for x, y in ((0, 0), (255, 251), (1, 250), (15, 5), (16, 6), (0x81, 0), (0x91, 128), (130, 127), (131, 255), (0x41, 0), (0x60, 0), (0x61, 0), (0x7A, 0), (0x7B, 0), (0xF3, 0), (0xF4, 0))]


class Reference(Base):
    def out(self, i):
        a = i.a
        if a in (0, 255):
            y = 0
        elif a < 16:
            y = 1
        elif a >= 128 and a % 16 == 1:
            y = 2
        else:
            y = 3 if a <= 130 else 4
        return dict(y=y, hit=a == 0x41 or 0x61 <= a <= 0x7A or 0xF0 <= a <= 0xF3, shit=abs(sx(i.s, 8)) <= 5)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

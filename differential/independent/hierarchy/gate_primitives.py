"""gate_primitives: Gate primitives with several inputs, buffers with several outputs and a structural full adder."""
ABOUT = 'Gate primitives with several inputs, buffers with several outputs and a structural full adder.'
CLAUSES = [
    '28.4 and, nand, nor, or, xor, and xnor gates',
    '28.5 buf and not gates',
]
CONSTRUCTS = ['and', 'nand', 'xor with three inputs', 'not with two outputs', 'xnor']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 1, 'b': 1, 'c': 1}, 'outputs': {'s': 1, 'co': 1, 'nd': 1, 'xn': 1, 'n1': 1, 'n2': 1, 'bf': 1}}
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
DIRECTED = [dict(a=x & 1, b=x >> 1 & 1, c=x >> 2) for x in range(8)]
SAMPLES = 60


class Reference(Base):
    def out(self, i):
        t = i.a + i.b + i.c
        # xnor of three inputs is the inverted parity, not a chain of xnors
        return dict(s=t % 2, co=t > 1, nd=t < 3, xn=1 - t % 2, n1=1 - i.a, n2=1 - i.a, bf=i.c)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

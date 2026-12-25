"""size_cast_context: A widening size cast acts like an assignment to that width, so the carry inside the cast is kept."""
ABOUT = 'A widening size cast acts like an assignment to that width, so the carry inside the cast is kept.'
CLAUSES = [
    '6.24.1 cast operator',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['size cast', 'addition', 'product', 'truncating cast']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8, 'b': 8}, 'outputs': {'in_cast': 9, 'in_cat': 9, 'prod_in': 16, 'prod_cat': 16, 'half': 6, 'gt': 1}}
EXPECT = 'accept'
NOTE = 'The operand is sized as in an assignment to an n-bit vector ("the value that a packed array type with a single [n-1:0] dimension would hold after being assigned the expression"). A first draft of the reference took the operand as self determined; the text and both simulators contradict that.'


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
DIRECTED = [dict(a=255, b=255), dict(a=128, b=128), dict(a=16, b=16), dict(a=255, b=1)]


class Reference(Base):
    def out(self, i):
        s, p = i.a + i.b, i.a * i.b
        return dict(in_cast=s, in_cat=s % 256, prod_in=p, prod_cat=p % 256, half=s % 256 // 2 % 32, gt=s > 255)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

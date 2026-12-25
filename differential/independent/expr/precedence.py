"""precedence: Operator precedence and associativity without parentheses."""
ABOUT = 'Operator precedence and associativity without parentheses.'
CLAUSES = [
    '11.3.2 operator precedence',
    '11.4.11 conditional operator',
]
CONSTRUCTS = ['precedence', 'right-associative ?:', 'reduction after binary operator']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'b': 4, 'c': 4}, 'outputs': {'and_eq': 8, 'add_shift': 8, 'or_and': 8, 'tern': 8, 'sub3': 8, 'red_mix': 8, 'not_eq': 8, 'xor_and': 8}}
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
DIRECTED = [dict(a=1, b=3, c=3), dict(a=2, b=3, c=3), dict(a=0, b=1, c=15), dict(a=0, b=0, c=0), dict(a=15, b=15, c=15)]


class Reference(Base):
    def out(self, i):
        a, b, c = i.a, i.b, i.c
        return dict(and_eq=a % 2 if b == c else 0, add_shift=(a + b) * 2 ** (c % 4), or_and=a | (b & c),
                    tern=1 if a > b else (2 if b > c else 3), sub3=(a - b) - c,
                    red_mix=a % 2 if b == 15 else 0, not_eq=int(a == 0) == b,
                    # & then ^ then | then &&
                    xor_and=((a ^ (b & c)) | a) != 0 and b != 0)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

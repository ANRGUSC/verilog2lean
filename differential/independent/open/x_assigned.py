"""x_assigned: A decoder that gives x on purpose for the codes that should not occur."""
ABOUT = 'A decoder that gives x on purpose for the codes that should not occur.'
CLAUSES = [
    '5.7.1 integer literal constants',
    '12.5 case statement',
    '11.4.11 conditional operator',
]
CONSTRUCTS = ["'x", 'x in default', 'partial x literal']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'sel': 2, 'a': 4, 'b': 4}, 'outputs': {'y': 4, 'w': 4, 'kept': 4}}
EXPECT = 'open'
WHY = 'The designer left the value free for sel = 3 and for bit 1 of w; every two-valued choice is a refinement.'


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
DIRECTED = [dict(sel=x) for x in range(4)]


class Reference(Base):
    def out(self, i):
        y = {0: i.a, 1: i.b, 2: i.a ^ i.b}.get(i.sel)
        return dict(y=y, w=(0b1001, 0b1101) if i.sel == 3 else i.a, kept=y or 0)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

"""case_sizing: All case items and the selector are widened to the widest and are signed only if all are signed."""
ABOUT = 'All case items and the selector are widened to the widest and are signed only if all are signed.'
CLAUSES = [
    '12.5 case statement',
    '11.8.1 rules for expression types',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['case', 'mixed width', 'signed item', 'carry in selector']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'b': 4, 's': 4}, 'outputs': {'y_sum': 2, 'y_neg': 2, 'y_mix': 2, 'y_x': 2}}
EXPECT = 'accept'
NOTE = "Verilator 5.020 differs on y_mix for s = 4'hF: it takes the item -1. By 12.5 all items and the selector are sized and typed together, so the unsigned 5'd15 makes s zero extended and -1 is 32'hFFFFFFFF. Icarus agrees with the reference."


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
DIRECTED = [dict(a=15, b=1, s=15), dict(a=0, b=0, s=8), dict(a=15, b=15, s=7), dict(a=9, b=7, s=0), dict(a=1, b=15, s=1), dict(a=13, b=0, s=9)]


class Reference(Base):
    def out(self, i):
        # y_mix: 5'd15 makes the comparison unsigned, s is zero extended to 32 bits and equals 15 for 4'hF
        return dict(y_sum={0: 1, 16: 2, 30: 3}.get(i.a + i.b, 0), y_neg={15: 1, 8: 2, 7: 3}.get(i.s, 0),
                    y_mix=2 if i.s == 15 else 0, y_x=2 if i.a == 9 else 0)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

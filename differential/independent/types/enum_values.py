"""enum_values: Enumerations whose members continue from the last explicit value, with a signed and a sized base."""
ABOUT = 'Enumerations whose members continue from the last explicit value, with a signed and a sized base.'
CLAUSES = [
    '6.19 enumerations',
    '6.19.3 enumerated types in type-checking and expressions',
]
CONSTRUCTS = ['enum', 'implicit increment', 'base type', 'default int base']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'sel': 3, 'raw': 3}, 'outputs': {'v': 8, 'w': 8, 'is_c': 1}}
EXPECT = 'accept'
NOTE = 'Verilator 5.020 rejects the signed int enumeration at the step from -1 to 0 as a wrap-around; that step is legal under 6.19 and Icarus agrees with the reference.'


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
DIRECTED = [dict(sel=x, raw=x) for x in range(8)]
SAMPLES = 60


class Reference(Base):
    def out(self, i):
        k = min(i.sel, 4)
        return dict(v=(0, 3, 4, 6, 7)[k], w=(-2, -1, 0, 9, 17)[k], is_c=i.raw == 4)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

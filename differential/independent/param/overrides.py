"""overrides: Parameters set by name, by position and by defparam, with a derived localparam and a derived parameter."""
ABOUT = 'Parameters set by name, by position and by defparam, with a derived localparam and a derived parameter.'
CLAUSES = [
    '23.10 overriding module parameters',
    '23.10.1 defparam statement',
    '6.20.4 local parameters',
]
CONSTRUCTS = ['named override', 'positional override', 'defparam', 'localparam', 'dependent parameter']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8}, 'outputs': {'y_def': 16, 'y_pos': 16, 'y_name': 16, 'y_dp': 16, 'y_dep': 16}}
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

DIRECTED = []
SAMPLES = 120
RESET = {}
BIAS = {}
class Reference(Base):
    def out(self, i):
        def leaf(bits, k, d):
            return i.a % 2 ** bits * k + d + 100 * bits
        return dict(y_def=leaf(4, 3, 4), y_pos=leaf(8, 5, 6), y_name=leaf(2, 3, 0), y_dp=leaf(6, 10, 11),
                    y_dep=leaf(4, 7, 8))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

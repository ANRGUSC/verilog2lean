"""tristate_output: A top-level output that floats when it is not enabled, and an internal bus with an idle state."""
ABOUT = 'A top-level output that floats when it is not enabled, and an internal bus with an idle state.'
CLAUSES = [
    '6.6.1 wire and tri nets',
    '11.4.11 conditional operator',
    '6.3.1 logic values',
]
CONSTRUCTS = ["'z at an output", 'floating bus', 'z read as x']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'oe': 1, 'sel': 1, 'd': 4, 'e': 4}, 'outputs': {'pad': 4, 'rd': 4}}
EXPECT = 'open'
WHY = 'The released output is z and gates that read a floating net give x; two-valued logic has no such value.'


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
DIRECTED = [dict(oe=x & 1, sel=x >> 1) for x in range(4)]


class Reference(Base):
    def out(self, i):
        return dict(pad=i.d if i.oe else None, rd=((i.d if i.sel else i.e) & 7) if i.oe else (0, 8))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

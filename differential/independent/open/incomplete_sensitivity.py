"""incomplete_sensitivity: A combinational-looking block whose sensitivity list lacks one of its inputs."""
ABOUT = 'A combinational-looking block whose sensitivity list lacks one of its inputs.'
CLAUSES = [
    '9.4.2 event control',
    '9.4.2.2 implicit event_expression list',
    '9.2.2.1 general purpose always procedure',
]
CONSTRUCTS = ['always @(a or s)', 'missing signal']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'s': 1, 'a': 4, 'b': 4}, 'outputs': {'y': 4}}
EXPECT = 'refuse'
WHY = 'The simulated design holds an old y when only b changes, while synthesis builds a multiplexer; the two differ.'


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

def STIMULUS(rng):
    # the first sample is an event for every simulator, as a and s leave x (or a random start value)
    rows = [dict(s=1, a=5, b=0), dict(s=0, a=10, b=3)]
    for _ in range(98):
        r = dict(rows[-1])
        k = rng.choice("sabbb")
        r[k] = 1 - r[k] if k == "s" else rng.getrandbits(4)
        rows.append(r)
    return rows


class Reference(Base):
    # the rule of the standard: evaluated only when a or s changes
    def start(self):
        self.seen = self.y = None

    def settle(self, i):
        if (i.a, i.s) != self.seen:
            self.seen = (i.a, i.s)
            self.y = i.a if i.s else i.b

    def out(self, i):
        return dict(y=self.y)

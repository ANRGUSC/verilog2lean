"""star_function_hidden: always @* does not see the module signals that only the called function reads."""
ABOUT = 'always @* does not see the module signals that only the called function reads.'
CLAUSES = [
    '9.4.2.2 implicit event_expression list',
    '9.2.2.2.2 always_comb compared to always @*',
]
CONSTRUCTS = ['always @*', 'function reading a module signal']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 4, 'm': 4}, 'outputs': {'y': 4}}
EXPECT = 'refuse'
WHY = 'The implicit list holds only a, so y keeps an old value when only m changes; synthesis would build y = a & m.'
NOTE = 'Verilator 5.020 inlines the function and so also reacts to m; Icarus follows the implicit list as the reference does.'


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
    rows = [dict(a=15, m=5), dict(a=10, m=15)]
    for _ in range(78):
        r = dict(rows[-1])
        r[rng.choice("am")] = rng.getrandbits(4)
        rows.append(r)
    return rows


class Reference(Base):
    def start(self):
        self.a = self.y = None

    def settle(self, i):
        if i.a != self.a:
            self.a, self.y = i.a, i.a & i.m

    def out(self, i):
        return dict(y=self.y)

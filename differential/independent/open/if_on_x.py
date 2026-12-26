"""if_on_x: An if on an unknown register takes its else branch, although hardware may take either."""
ABOUT = 'An if on an unknown register takes its else branch, although hardware may take either.'
CLAUSES = [
    '12.4 conditional if-else statement',
    '12.5 case statement',
    '11.4.5 equality operators',
]
CONSTRUCTS = ['x condition in if', 'x selector in case', '===']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'load': 1, 'm': 1, 'a': 4, 'b': 4}, 'outputs': {'y_if': 4, 'y_case': 4, 'known': 1}}
EXPECT = 'open'
WHY = 'Simulation is optimistic: it picks else and default for an x condition. A sound two-state flow must allow both branches before mode is loaded.'
NOTE = 'Before mode is loaded the simulator shows known values (else branch, default item, known = 0). The reference marks those bits unknown on purpose, as they depend on the free start value.'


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
    rows = mix(rng, PORTS["inputs"], [], 80, {}, dict(load=0.2))
    for r in rows[:10]:
        r["load"] = 0
    return rows


class Reference(Base):
    # the mask says what holds for either start value of mode: a stricter claim than the simulator's
    def start(self):
        self.m = None

    def out(self, i):
        if self.m is None:
            return dict(y_if=(i.a, 15 ^ i.a ^ i.b), y_case=None, known=None)
        return dict(y_if=i.a if self.m else i.b, y_case=i.b if self.m else i.a, known=1)

    def tick(self, i, edges):
        if i.load:
            self.m = i.m

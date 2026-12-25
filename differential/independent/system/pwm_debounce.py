"""pwm_debounce: PWM whose compare value loads only at the wrap, and a debouncer that needs three equal samples."""
ABOUT = 'PWM whose compare value loads only at the wrap, and a debouncer that needs three equal samples.'
CLAUSES = [
    '9.2.2.4 sequential logic always_ff procedure',
    '11.4.4 relational operators',
]
CONSTRUCTS = ['shadow register', 'free-running counter', 'debounce counter']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'btn': 1, 'duty': 3}, 'outputs': {'pwm': 1, 'clean': 1, 'cnt': 3}}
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

def STIMULUS(rng):
    rows, b = mix(rng, PORTS["inputs"], [], 180, {"rst": 1}, {}), 0
    for r in rows:
        b ^= rng.random() < 0.3
        r["btn"] = b
        if rng.random() < 0.7:
            r["rst"] = 0 if r is not rows[0] else 1
    return rows


class Reference(Base):
    def start(self):
        self.t = None

    def out(self, i):
        if self.t is None:
            return dict(pwm=None, clean=None, cnt=None)
        return dict(pwm=self.t % 8 < self.d, clean=self.c, cnt=self.t % 8)

    def tick(self, i, edges):
        if i.rst:
            self.t = self.d = self.c = 0
            self.run = []
            return
        if self.t % 8 == 7:
            self.d = i.duty
        self.t += 1
        self.run = [] if i.btn == self.c else self.run + [i.btn]
        if len(self.run) == 3:
            self.c, self.run = i.btn, []

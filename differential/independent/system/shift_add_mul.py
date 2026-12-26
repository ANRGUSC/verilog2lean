"""shift_add_mul: Sequential shift-and-add multiplier with start, busy and done."""
ABOUT = 'Sequential shift-and-add multiplier with start, busy and done.'
CLAUSES = [
    '11.4.12 concatenation operators',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['iterative datapath', 'carry kept by concatenated target', 'handshake']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst': 1}
PORTS = {'inputs': {'rst': 1, 'start': 1, 'a': 8, 'b': 8}, 'outputs': {'busy': 1, 'done': 1, 'p': 16}}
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

RESET = dict(rst=1)


def STIMULUS(rng):
    rows = mix(rng, PORTS["inputs"], [dict(start=1, a=255, b=255)] + [dict(start=0)] * 9, 200, {}, dict(start=0.4))
    for k, r in enumerate(rows):
        r["rst"] = 1 if k < 2 or rng.random() < 0.01 else 0
    rows[2].update(start=1, a=255, b=255)
    return rows


class Reference(Base):
    # after k steps the register pair holds (a * (b mod 2^k)) * 2^(8-k) with the unread bits of b below
    def start(self):
        self.job = None

    def settle(self, i):
        if i.rst:
            self.job, self.done = (0, 0, 8), 0

    def out(self, i):
        a, b, k = self.job
        return dict(busy=k < 8, done=self.done, p=(a * (b % 2 ** k) << 8 - k) + (b >> k))

    def tick(self, i, edges):
        if i.rst:
            return
        a, b, k = self.job
        self.done = 0
        if k < 8:
            self.job = (a, b, k + 1)
            self.done = int(k == 7)
        elif i.start:
            self.job = (i.a, i.b, 0)

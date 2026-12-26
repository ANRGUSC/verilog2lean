"""async_fifo: Dual-clock FIFO with Gray pointers and two-stage synchronisers."""
ABOUT = 'Dual-clock FIFO with Gray pointers and two-stage synchronisers.'
CLAUSES = [
    '9.4.2 event control',
    '7.4.3 operations on arrays',
]
CONSTRUCTS = ['async FIFO', 'Gray pointer', 'two clock domains', 'async reset']
CLOCKS = {'wclk': 'posedge', 'rclk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'push': 1, 'pop': 1, 'din': 4}, 'outputs': {'dout': 4, 'full': 1, 'empty': 1}}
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
RESET = dict(rst_n=0)
BIAS = dict(push=0.6, pop=0.6)
SAMPLES = 200


class Reference(Base):
    # each side counts its own words and sees the other side's count two of its own clocks late
    def start(self):
        self.w = None

    def settle(self, i):
        if not i.rst_n:
            self.w = self.r = 0
            self.w_seen, self.r_seen = [0, 0], [0, 0]
            self.words = []

    def out(self, i):
        e = self.r == self.w_seen[1]
        return dict(full=self.w - self.r_seen[1] == 4, empty=e, dout=0 if e else self.words[self.r])

    def tick(self, i, edges):
        if not i.rst_n:
            return
        o = self.out(i)
        w, r = self.w, self.r
        if "wclk" in edges:
            self.r_seen = [r, self.r_seen[0]]
            if i.push and not o["full"]:
                self.words.append(i.din)
                self.w += 1
        if "rclk" in edges:
            self.w_seen = [w, self.w_seen[0]]
            if i.pop and not o["empty"]:
                self.r += 1


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

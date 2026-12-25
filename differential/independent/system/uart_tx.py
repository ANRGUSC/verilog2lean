"""uart_tx: Serial transmitter with a divided bit rate, start, eight data bits LSB first, odd parity and stop."""
ABOUT = 'Serial transmitter with a divided bit rate, start, eight data bits LSB first, odd parity and stop.'
CLAUSES = [
    '9.2.2.4 sequential logic always_ff procedure',
    '11.4.12 concatenation operators',
]
CONSTRUCTS = ['serialiser', 'shift register with fill', 'two counters', 'parameter']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'send': 1, 'd': 8}, 'outputs': {'txd': 1, 'busy': 1}}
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
    rows = mix(rng, PORTS["inputs"], [], 200, {}, dict(send=0.5))
    for k, r in enumerate(rows):
        r["rst_n"] = 0 if k < 2 or k == 120 else 1
    rows[2].update(send=1, d=0x01)
    return rows


class Reference(Base):
    def start(self):
        self.line = None

    def settle(self, i):
        if not i.rst_n:
            self.line = []              # levels still to come, one per clock

    def out(self, i):
        return dict(txd=self.line[0] if self.line else 1, busy=len(self.line) > 0)

    def tick(self, i, edges):
        if not i.rst_n:
            return
        if self.line:
            self.line = self.line[1:]
        elif i.send:
            bits = [i.d >> k & 1 for k in range(8)]
            frame = [0] + bits + [1 - sum(bits) % 2] + [1]
            self.line = [b for b in frame for _ in range(3)]

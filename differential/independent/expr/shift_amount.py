"""shift_amount: Shift amounts are self determined and unsigned, and amounts at or past the width empty the value."""
ABOUT = 'Shift amounts are self determined and unsigned, and amounts at or past the width empty the value.'
CLAUSES = [
    '11.4.10 shift operators',
    '11.6.1 rules for expression bit lengths',
]
CONSTRUCTS = ['shift', 'wide amount', 'signed amount', 'self-determined operand']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'a': 8, 'sa': 8, 'big': 8, 'neg': 4, 'n': 2, 'm': 2}, 'outputs': {'shr_big': 8, 'shl_big': 8, 'asr_big': 8, 'shr_neg': 8, 'shl_sum': 16, 'shl_sum_wide': 16}}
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

SAMPLES = 120
RESET = {}
BIAS = {}
DIRECTED = [dict(big=8, sa=0x80), dict(big=7, sa=0x80, a=0x80), dict(big=255, sa=0x90), dict(big=9, sa=0x7F),
            dict(n=3, m=3), dict(n=2, m=2), dict(n=3, m=1), dict(neg=15), dict(neg=8), dict(neg=1)]


class Reference(Base):
    def out(self, i):
        k = min(i.big, 8)
        return dict(shr_big=i.a >> k, shl_big=(i.a << k) & 255, asr_big=sx(i.sa, 8) >> k,
                    shr_neg=i.a >> i.neg,
                    shl_sum=i.a << ((i.n + i.m) % 4), shl_sum_wide=i.a << (i.n + i.m))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

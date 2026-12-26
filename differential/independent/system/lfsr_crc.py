"""lfsr_crc: A maximal-length Galois LFSR and a CRC-8 that takes one byte per clock through a loop."""
ABOUT = 'A maximal-length Galois LFSR and a CRC-8 that takes one byte per clock through a loop.'
CLAUSES = [
    '12.7.1 the for-loop',
    '11.4.12 concatenation operators',
    '13.4 functions',
]
CONSTRUCTS = ['LFSR', 'CRC', 'feedback in a loop', 'function']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'en': 1, 'd': 8}, 'outputs': {'lfsr': 8, 'crc': 8}}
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
BIAS = {}
RESET = dict(rst_n=0)
DIRECTED = [dict(en=1, d=c) for c in b"123456789"] + [dict(en=0)]


def gf_mod(v, poly, deg):
    """Remainder of the polynomial v over GF(2)."""
    while v.bit_length() > deg:
        v ^= poly << (v.bit_length() - 1 - deg)
    return v


class Reference(Base):
    # CRC-8 with polynomial x^8+x^2+x+1: "123456789" gives 0xF4
    def start(self):
        self.l = self.c = None

    def settle(self, i):
        if not i.rst_n:
            self.l, self.c = 1, 0

    def out(self, i):
        return dict(lfsr=self.l, crc=self.c)

    def tick(self, i, edges):
        if i.rst_n:
            # one shift right; a one that falls out comes back at taps 8, 6, 5, 4
            self.l = self.l // 2 ^ (0b10111000 if self.l % 2 else 0)
            if i.en:
                self.c = gf_mod((self.c ^ i.d) << 8, 0x107, 8)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

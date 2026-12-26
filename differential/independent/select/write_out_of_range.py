"""write_out_of_range: Writes to bits that do not exist are dropped, and a part select writes only its bits in range."""
ABOUT = 'Writes to bits that do not exist are dropped, and a part select writes only its bits in range.'
CLAUSES = [
    '11.5.1 vector bit-select and part-select addressing',
]
CONSTRUCTS = ['variable bit write', '+: write', 'out-of-range write']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'base': 10, 'i': 4, 'v': 4}, 'outputs': {'onebit': 10, 'part_up': 10, 'part_dn': 10}}
EXPECT = 'accept'
NOTE = 'Verilator 5.020 drops the whole write part_dn[i -: 4] when i < 3; by 11.5.1 the bits inside the range are written. Icarus agrees with the reference.'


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
DIRECTED = [dict(base=0, i=x, v=15) for x in range(16)] + [dict(base=1023, i=x, v=6) for x in range(16)]


class Reference(Base):
    def put(self, base, places):
        for pos, bit in places:
            if 0 <= pos <= 9:
                base = base & ~(1 << pos) | bit << pos
        return base

    def out(self, i):
        v = [(i.v >> k) & 1 for k in range(4)]
        return dict(onebit=self.put(i.base, [(i.i, v[0])]),
                    part_up=self.put(i.base, [(i.i + k, v[k]) for k in range(4)]),
                    part_dn=self.put(i.base, [(i.i - 3 + k, v[k]) for k in range(4)]))


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

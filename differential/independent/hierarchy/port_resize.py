"""port_resize: Port connections of the wrong width are cut or extended, and the sign of the source decides how."""
ABOUT = 'Port connections of the wrong width are cut or extended, and the sign of the source decides how.'
CLAUSES = [
    '23.3.3 port connection rules',
    '10.8 assignment-like contexts',
    '11.8.1 rules for expression types',
    '10.7 assignment extension and truncation',
]
CONSTRUCTS = ['wider port', 'narrower port', 'signed actual', 'unsigned actual', 'output truncation']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'s': 4, 'u': 4, 'w': 12}, 'outputs': {'s_into_u': 8, 'u_into_s': 8, 'w_cut': 8, 'ext_out': 8, 'cut_out': 3, 'part_into_s': 8, 'sum_in': 8}}
EXPECT = 'accept'
NOTE = "Icarus 12 differs on part_into_s and sum_in. It sign extends the part select s[3:0], which 11.8.1 makes unsigned, and it computes u + s in 4 bits, although 10.8 makes an input port connection an assignment-like context of the port's 8 bits. Verilator agrees with the reference."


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
DIRECTED = [dict(s=8, u=8, w=0xFFF), dict(s=15, u=1, w=0x100), dict(s=1, u=15, w=0x0F8)]


class Reference(Base):
    def out(self, i):
        # so is a signed 4-bit output driving an 8-bit net: it is sign extended
        return dict(s_into_u=sx(i.s, 4), u_into_s=i.u, w_cut=i.w % 256, ext_out=sx(i.s, 4), cut_out=i.w >> 4 & 7,
                    part_into_s=i.s, sum_in=i.u + i.s)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

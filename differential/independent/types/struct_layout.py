"""struct_layout: The first member of a packed struct is the most significant, also when structs nest."""
ABOUT = 'The first member of a packed struct is the most significant, also when structs nest.'
CLAUSES = [
    '7.2.1 packed structures',
    '10.9.2 structure assignment patterns',
    '11.5.1 vector bit-select and part-select addressing',
]
CONSTRUCTS = ['packed struct', 'nested struct', "'{name: value}", 'member select', 'bit select of a struct']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'raw': 16, 'n': 4}, 'outputs': {'built': 16, 'patched': 16, 'zeroed': 16, 'op': 3, 'rd': 5, 'bit9': 1}}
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
DIRECTED = [dict(raw=0xFFFF, n=1), dict(raw=0, n=15), dict(raw=0x1080, n=9)]


class Reference(Base):
    def out(self, i):
        # op 15:13, rd.v 12, rd.idx 11:7, pad 6:4, imm 3:0
        r = i.raw
        imm = (r + i.n) % 16
        return dict(op=r >> 13, rd=r >> 7 & 31, bit9=r >> 9 & 1, built=5 << 13 | 1 << 12 | i.n << 7 | i.n,
                    patched=(r & 0xFFF0 ^ 0x1000) | 0x20 | imm, zeroed=r & 0xE07F)


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

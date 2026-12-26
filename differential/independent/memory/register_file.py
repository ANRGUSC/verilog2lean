"""register_file: Register file with a hard-wired zero register, two read ports and forwarding of the word being written."""
ABOUT = 'Register file with a hard-wired zero register, two read ports and forwarding of the word being written.'
CLAUSES = [
    '7.4.3 operations on arrays',
    '9.2.2.2 combinational logic always_comb procedure',
]
CONSTRUCTS = ['register file', 'bypass', 'zero register', 'unpacked array written in one place']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst_n': 0}
PORTS = {'inputs': {'rst_n': 1, 'we': 1, 'rd': 3, 'rs1': 3, 'rs2': 3, 'wd': 8}, 'outputs': {'r1': 8, 'r2': 8, 'fwd': 1}}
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
DIRECTED = [dict(we=1, rd=0, rs1=0, rs2=0, wd=0xFF), dict(we=1, rd=7, rs1=7, rs2=7, wd=0x81), dict(we=0, rd=7, rs1=7, rs2=7), dict(we=0, rs1=0, rs2=0)]


class Reference(Base):
    def start(self):
        self.x = {}

    def settle(self, i):
        if not i.rst_n:
            self.x = {k: 0 for k in range(8)}

    def out(self, i):
        f = i.we == 1 and i.rs2 == i.rd and i.rs2 != 0
        return dict(r1=self.x[i.rs1], r2=i.wd if f else self.x[i.rs2], fwd=f)

    def tick(self, i, edges):
        if i.rst_n and i.we and i.rd:
            self.x[i.rd] = i.wd


def STIMULUS(rng):
    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)

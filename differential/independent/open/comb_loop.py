"""comb_loop: Two gates in a ring form a set/reset latch without any latch statement."""
ABOUT = 'Two gates in a ring form a set/reset latch without any latch statement.'
CLAUSES = [
    '10.3 continuous assignments',
    '4.5 SystemVerilog simulation reference algorithm',
]
CONSTRUCTS = ['combinational loop', 'cross-coupled NOR']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'s': 1, 'r': 1}, 'outputs': {'q': 1, 'qn': 1}}
EXPECT = 'refuse'
WHY = 'With both inputs low the value depends on history, and after both were high on the order of evaluation.'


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
    # never from s = r = 1 straight to 0, which would race
    rows = [dict(s=0, r=0)]
    for _ in range(99):
        p = rows[-1]
        while True:
            n = dict(s=rng.getrandbits(1), r=rng.getrandbits(1))
            if not (p["s"] and p["r"] and not n["s"] and not n["r"]):
                break
        rows.append(n)
    return rows


class Reference(Base):
    def start(self):
        self.q = None

    def settle(self, i):
        if i.s or i.r:
            self.q = 0 if i.r else 1

    def out(self, i):
        return dict(q=self.q, qn=0 if i.s else None if self.q is None else 1 - self.q)

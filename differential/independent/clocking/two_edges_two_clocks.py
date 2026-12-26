"""two_edges_two_clocks: Two clocks of opposite active edge, each with its own synchronous reset and an exchange of data."""
ABOUT = 'Two clocks of opposite active edge, each with its own synchronous reset and an exchange of data.'
CLAUSES = [
    '9.4.2 event control',
]
CONSTRUCTS = ['posedge clock and negedge clock', 'data exchange']
CLOCKS = {'cp': 'posedge', 'cn': 'negedge'}
ASYNC = {}
PORTS = {'inputs': {'rp': 1, 'rn': 1, 'd': 4}, 'outputs': {'p': 4, 'n': 4}}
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
    rows = mix(rng, PORTS["inputs"], [], 150, {}, dict(rp=0.05, rn=0.05))
    for r in rows[:10]:
        r["rp"] = r["rn"] = 1
    return rows


class Reference(Base):
    def start(self):
        self.p = self.n = None

    def out(self, i):
        return dict(p=self.p, n=self.n)

    def tick(self, i, edges):
        p, n = self.p, self.n
        if "cp" in edges:
            self.p = 1 if i.rp else None if n is None else (n + i.d) % 16
        if "cn" in edges:
            self.n = 2 if i.rn else None if p is None else (p - i.d) % 16

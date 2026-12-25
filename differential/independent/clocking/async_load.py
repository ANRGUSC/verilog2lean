"""async_load: An asynchronous set and an asynchronous clear that are never active together, on two flags."""
ABOUT = 'An asynchronous set and an asynchronous clear that are never active together, on two flags.'
CLAUSES = [
    '9.4.2 event control',
    '9.2.2.4 sequential logic always_ff procedure',
]
CONSTRUCTS = ['async set', 'async clear', 'reset value one']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'ctl': 1, 'dir': 1, 'd': 1}, 'outputs': {'q': 1, 'qn': 1}}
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
    # dir moves only while ctl is low, so no two asynchronous events come at once
    rows, dir_ = [], 0
    for k in range(120):
        ctl = 1 if k < 2 else int(rng.random() < 0.2)
        if k == 0 or (not ctl and not rows[-1]["ctl"]):
            dir_ = rng.getrandbits(1)
        rows.append(dict(ctl=ctl, dir=dir_, d=rng.getrandbits(1)))
    return rows


class Reference(Base):
    def start(self):
        self.q = None

    def settle(self, i):
        if i.ctl:
            self.q = i.dir

    def out(self, i):
        return dict(q=self.q, qn=1 - self.q)

    def tick(self, i, edges):
        if not i.ctl:
            self.q ^= i.d

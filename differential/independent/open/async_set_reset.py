"""async_set_reset: The classic flip-flop with asynchronous reset and set, where the reset is released under an active set."""
ABOUT = 'The classic flip-flop with asynchronous reset and set, where the reset is released under an active set.'
CLAUSES = [
    '9.4.2 event control',
    '9.2.2.4 sequential logic always_ff procedure',
]
CONSTRUCTS = ['two asynchronous controls', 'missing event', 'simulation and synthesis mismatch']
CLOCKS = {'clk': 'posedge'}
ASYNC = {'rst': 1, 'set': 1}
PORTS = {'inputs': {'rst': 1, 'set': 1, 'd': 1}, 'outputs': {'q': 1}}
EXPECT = 'open'
WHY = 'Releasing rst while set is high is no event in the list, so the simulated q stays 0 until the next edge; a real cell goes to 1 at once.'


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
    rows = mix(rng, PORTS["inputs"], [], 150, {}, dict(rst=0.35, set=0.35))
    rows[0].update(rst=1, set=0)
    rows[1].update(rst=1, set=1)
    rows[2].update(rst=0, set=1)
    return rows


class Reference(Base):
    # events: the inputs of one sample change together; a rise of rst or set runs the block once
    def start(self):
        self.q, self.old = None, (0, 0)

    def decide(self, i):
        self.q = 0 if i.rst else 1 if i.set else i.d

    def settle(self, i):
        if i.rst > self.old[0] or i.set > self.old[1]:
            self.decide(i)
        self.old = (i.rst, i.set)

    def out(self, i):
        return dict(q=self.q)

    def tick(self, i, edges):
        self.decide(i)

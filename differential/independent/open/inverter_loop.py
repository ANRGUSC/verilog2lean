"""inverter_loop: A net that depends on its own inversion while an input is high."""
ABOUT = 'A net that depends on its own inversion while an input is high.'
CLAUSES = [
    '10.3 continuous assignments',
    '9.2.2.2 combinational logic always_comb procedure',
]
CONSTRUCTS = ['combinational loop', 'no stable value']
CLOCKS = {}
ASYNC = {}
PORTS = {'inputs': {'en': 1, 'd': 1}, 'outputs': {'y': 1, 'ok': 1}}
EXPECT = 'refuse'
WHY = 'For en = 1 there is no two-valued solution of y = ~y.'
NOTE = "Verilator 5.020 stops with 'did not converge', as it has no x to settle on."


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
    # en starts high and d is never applied before, so a four-state simulator stays at x and terminates;
    # afterwards en stays low, because re-entering the loop from a known value would oscillate for ever
    return [dict(en=1, d=rng.getrandbits(1)) for _ in range(5)] + [dict(en=0, d=rng.getrandbits(1)) for _ in range(55)]


class Reference(Base):
    def out(self, i):
        return dict(y=None if i.en else i.d, ok=i.en ^ i.d)

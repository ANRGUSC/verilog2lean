"""struct_array_mem: A small table of packed structs with writes to a single member."""
ABOUT = 'A small table of packed structs with writes to a single member.'
CLAUSES = [
    '7.2.1 packed structures',
    '7.4.2 unpacked arrays',
    '7.4.6 indexing and slicing of arrays',
]
CONSTRUCTS = ['array of structs', 'member write', 'priority search']
CLOCKS = {'clk': 'posedge'}
ASYNC = {}
PORTS = {'inputs': {'rst': 1, 'alloc': 1, 'hitinc': 1, 'idx': 2, 'tag': 4}, 'outputs': {'found': 1, 'where': 2, 'cnt': 3}}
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

RESET = dict(rst=1)
DIRECTED = [dict(alloc=1, idx=3, tag=0), dict(alloc=1, idx=1, tag=5), dict(alloc=0, hitinc=1, tag=5), dict(alloc=0, hitinc=1, tag=0),
            dict(alloc=1, idx=0, tag=5), dict(alloc=0, hitinc=1, tag=5), dict(alloc=0, hitinc=0, tag=5), dict(alloc=0, tag=7, hitinc=1)]


def STIMULUS(rng):
    rows = mix(rng, PORTS["inputs"], DIRECTED, 160, RESET, dict(alloc=0.3))
    for r in rows[12:]:
        r["tag"] %= 4
    return rows


class Reference(Base):
    def start(self):
        self.t = None

    def hit(self, tag):
        return next((k for k in range(4) if self.t[k] and self.t[k][0] == tag), None)

    def out(self, i):
        if self.t is None:
            return dict(found=None, where=None, cnt=None)
        h = self.hit(i.tag)
        e = self.t[h or 0]
        return dict(found=h is not None, where=h or 0, cnt=e[1] if e else 0)

    def tick(self, i, edges):
        if i.rst:
            self.t = [None] * 4
        elif i.alloc:
            self.t[i.idx] = (i.tag, 0)
        elif i.hitinc and self.hit(i.tag) is not None:
            h = self.hit(i.tag)
            self.t[h] = (i.tag, (self.t[h][1] + 1) % 8)

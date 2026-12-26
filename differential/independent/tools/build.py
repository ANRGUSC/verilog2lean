#!/usr/bin/env python3
"""Split the hand-written bundles in ../src/*.txt into THEME/NAME.sv and THEME/NAME.py."""
import re, glob, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HELP = '''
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

'''
def width(rng):
    w = 1
    for a, b in re.findall(r'\[\s*(-?\d+)\s*:\s*(-?\d+)\s*\]', rng):
        w *= abs(int(a) - int(b)) + 1
    return w
def ports(sv, name):
    m = re.search(r'\bmodule\s+%s\b[^(#]*(#\s*\(.*?\)\s*)?\((?=\s*(input|output))' % name, sv, re.S)
    k = m.end(); d = 1; e = k
    while d:
        d += {'(': 1, ')': -1}.get(sv[e], 0); e += 1
    txt = re.sub(r'//.*', '', sv[k:e-1])
    res = {'input': {}, 'output': {}}; cur = None; w = 1
    for p in txt.split(','):
        p = p.strip()
        t = re.match(r'(input|output|inout)\b', p)
        if t:
            cur = t.group(1); w = width(p)
        elif '[' in p:
            w = width(p)
        res[cur][re.search(r'(\w+)\s*(=.*)?$', p).group(1)] = w
    return res['input'], res['output']
def kv(s, f): return dict((a, f(b)) for a, b in (x.split('=') for x in s.split()))
def main():
    seen = {}
    for f in sorted(glob.glob(ROOT + '/src/*.txt')):
        for part in re.split(r'^=== ', open(f).read(), flags=re.M)[1:]:
            head, rest = part.split('\n--- sv\n', 1)
            sv, py = rest.split('\n--- py\n', 1)
            lines = head.split('\n'); path = lines[0].strip(); name = path.split('/')[1]
            assert name not in seen, name
            seen[name] = f
            h = {}
            for l in lines[1:]:
                if l.strip():
                    k, v = l.split(':', 1); h[k.strip()] = v.strip()
            assert not set(h) - {'about', 'clauses', 'constructs', 'clocks', 'async', 'expect', 'why', 'note', 'in', 'out'}, h
            if 'in' in h: i, o = kv(h['in'], int), kv(h['out'], int)
            else: i, o = ports(sv, name)
            ck = kv(h.get('clocks', ''), str)
            i = {k: v for k, v in i.items() if k not in ck}
            out = '"""%s: %s"""\n' % (name, h['about'])
            def w(k, v): return '%s = %r\n' % (k, v)
            out += w('ABOUT', h['about'])
            out += 'CLAUSES = [\n' + ''.join('    %r,\n' % x.strip() for x in h['clauses'].split(';')) + ']\n'
            out += w('CONSTRUCTS', [x.strip() for x in h['constructs'].split(',')])
            out += w('CLOCKS', ck) + w('ASYNC', kv(h.get('async', ''), int))
            out += w('PORTS', dict(inputs=i, outputs=o)) + w('EXPECT', h.get('expect', 'accept'))
            if h.get('expect', 'accept') != 'accept': out += w('WHY', h['why'])
            if 'note' in h: out += w('NOTE', h['note'])
            out += '\n' + HELP
            defs = ''
            if 'def STIMULUS' not in py:
                for k, v in (('DIRECTED', '[]'), ('SAMPLES', '120'), ('RESET', '{}'), ('BIAS', '{}')):
                    if not re.search(r'^%s = ' % k, py, re.M): defs += '%s = %s\n' % (k, v)
                py = py.rstrip() + '\n\n\ndef STIMULUS(rng):\n    return mix(rng, PORTS["inputs"], DIRECTED, SAMPLES, RESET, BIAS)\n'
            out += defs + py.strip() + '\n'
            compile(out, name, 'exec')
            os.makedirs(ROOT + '/' + path.split('/')[0], exist_ok=True)
            open(ROOT + '/' + path + '.sv', 'w').write(sv.strip() + '\n')
            open(ROOT + '/' + path + '.py', 'w').write(out)
    print(len(seen), 'fixtures')
main()

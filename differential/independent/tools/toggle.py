"""List output bits that never show both values as known bits under the stimulus (seeds 1 to 3)."""
import sys, glob, os, random
sys.dont_write_bytecode = True
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
import importlib.util
for f in sorted(glob.glob(R + '/*/*.sv')):
    s = importlib.util.spec_from_file_location('m', f[:-3] + '.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    one, zero = {}, {}
    for seed in (1, 2, 3):
        g = random.Random(seed); r = m.Reference(); c = list(m.CLOCKS)
        for i in m.STIMULUS(g):
            for k, (v, n) in r.outputs(dict(i)).items(): one[k] = one.get(k, 0) | v & n; zero[k] = zero.get(k, 0) | ~v & n
            r.clock(dict(i), set(c) if len(c) == 1 else {x for x in c if g.random() < .6})
    bad = {k: '%x' % (((1 << w) - 1) & ~(one[k] & zero[k])) for k, w in m.PORTS['outputs'].items() if ((1 << w) - 1) & ~(one[k] & zero[k])}
    if bad: print(os.path.relpath(f, R), bad)

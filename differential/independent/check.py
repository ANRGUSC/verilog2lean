#!/usr/bin/env python3
"""Check each fixture's Python reference against Icarus (four-state) and Verilator (two-state).

usage: check.py [--verilator] [--seed N] [-j N] [THEME/NAME ...]

Protocol: a sample applies all inputs while the clocks are idle (posedge clocks idle low, negedge
clocks idle high), waits, compares outputs, pulses the clocks that tick (all at the same instant),
returns them to idle and only then moves on. Single-clock designs tick at every sample; with more
clocks each sample draws a random subset. clock() is called at every sample, also with no edges.
"""
import sys, os, glob, random, subprocess, tempfile, importlib.util, argparse, json, shutil
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.abspath(__file__))

def load(path):
    s = importlib.util.spec_from_file_location(os.path.basename(path), path + '.py')
    m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m

def bench(top, m, rows, ticks, prime):
    ins, outs, cks = m.PORTS['inputs'], m.PORTS['outputs'], list(m.CLOCKS)
    wi, wc, wo = sum(ins.values()), max(1, len(cks)), sum(outs.values())
    d = ''.join('  reg [%d:0] %s;\n' % (w - 1, n) for n, w in ins.items())
    d += ''.join('  wire [%d:0] %s;\n' % (w - 1, n) for n, w in outs.items())
    idle = [0 if m.CLOCKS[c] == 'posedge' else 1 for c in cks]
    d += ''.join('  reg %s = %d;\n' % (c, v) for c, v in zip(cks, idle))
    conn = ', '.join('.%s(%s)' % (n, n) for n in list(cks) + list(ins) + list(outs))
    ivec = '{%s}' % ', '.join(ins)
    ck = '{%s}' % ', '.join(cks)
    idv = "%d'b%s" % (wc, ''.join(map(str, idle)) or '0')
    # Two-state simulators have no x -> active edge at time 0, so they first see the async resets inactive.
    pre = '    %s = 0;%s #20;\n' % (ivec, ''.join(' %s = %d;' % (n, 1 - v) for n, v in m.ASYNC.items())) if prime and m.ASYNC else ''
    s = 'module tb_check;\n' + d
    s += '  reg [%d:0] tb_v [0:%d];\n  integer tb_k;\n' % (wi + wc - 1, len(rows) - 1)
    s += '  wire [%d:0] tb_all = {%s};\n' % (wo - 1, ', '.join(outs))
    s += '  %s dut (%s);\n' % (top, conn)
    s += '  initial begin\n    $readmemb("vec.txt", tb_v);\n%s    for (tb_k = 0; tb_k < %d; tb_k = tb_k + 1) begin\n' % (pre, len(rows))
    s += '      %s = tb_v[tb_k][%d:%d];\n      #20 $display("@%%b", tb_all);\n' % (ivec, wi + wc - 1, wc)
    if cks: s += '      %s = %s ^ tb_v[tb_k][%d:0]; #20 %s = %s; #20;\n' % (ck, idv, wc - 1, ck, idv)
    s += '    end\n    $finish;\n  end\nendmodule\n'
    vec = ''
    for r, t in zip(rows, ticks):
        vec += ''.join(format(r[n], '0%db' % w) for n, w in ins.items())
        vec += (''.join('1' if c in t else '0' for c in cks) or '0') + '\n'
    return s, vec

def run(cmd, cwd, t=300):
    try: p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=t)
    except subprocess.TimeoutExpired: return 124, 'timeout'
    return p.returncode, p.stdout + p.stderr

def one(name, sim, seed):
    path = os.path.join(ROOT, name); top = name.split('/')[1]; m = load(path)
    rng = random.Random(seed); rows = m.STIMULUS(rng); cks = list(m.CLOCKS)
    r = dict(name=name, sim=sim, samples=len(rows), known=0, unknown=0, x_when_unknown=0, x_when_known=0, diffs=[], total=0, status='')
    for s in rows:
        assert set(s) == set(m.PORTS['inputs']), name
        for n, w in m.PORTS['inputs'].items(): assert 0 <= s[n] < 1 << w, (name, n)
    ticks = [set(cks) if len(cks) == 1 else {c for c in cks if rng.random() < 0.6} for _ in rows]
    ref = m.Reference(); exp = []
    for s, t in zip(rows, ticks):
        exp.append(ref.outputs(dict(s))); ref.clock(dict(s), set(t))
    assert all(set(e) == set(m.PORTS['outputs']) for e in exp), name
    tb, vec = bench(top, m, rows, ticks, sim == 'verilator')
    d = tempfile.mkdtemp(prefix='chk_')
    try:
        open(d + '/tb.sv', 'w').write(tb); open(d + '/vec.txt', 'w').write(vec)
        rc, lint = run(['verilator', '--lint-only', '-Wno-fatal', '--timing', '--top-module', top, path + '.sv'], d)
        r['lint'] = 'ok' if rc == 0 else [l for l in lint.split('\n') if 'rror' in l][:2]
        if sim == 'icarus':
            rc, out = run(['iverilog', '-g2012', '-o', 'a.vvp', '-s', 'tb_check', 'tb.sv', path + '.sv'], d)
            if rc: r['status'] = 'unsupported'; r['msg'] = out.replace(ROOT, '')[:300]; return r
            rc, out = run(['vvp', '-n', 'a.vvp'], d, 20)
        else:
            rc, out = run(['verilator', '--binary', '--timing', '-Wno-fatal', '-Wno-lint', '--x-initial', 'unique', '--x-assign', 'unique', '-CFLAGS', '-O0', '--top-module', 'tb_check', '-Mdir', 'o', 'tb.sv', path + '.sv'], d)
            if rc: r['status'] = 'unsupported'; r['msg'] = '\n'.join(l for l in out.split('\n') if 'rror' in l)[:300]; return r
            rc, out = run(['./o/Vtb_check', '+verilator+rand+reset+2', '+verilator+seed+%d' % (seed + 7)], d, 20)
        got = [l[1:] for l in out.split('\n') if l.startswith('@')]
        if len(got) != len(rows): r['status'] = 'no output'; r['msg'] = out[-300:]; return r
        for k, g in enumerate(got):
            p = 0
            for n, w in m.PORTS['outputs'].items():
                b = g[p:p + w].lower(); p += w; val, kn = exp[k][n]; bad = False
                for j in range(w):
                    c = b[w - 1 - j]
                    if kn >> j & 1:
                        r['known'] += 1
                        if c in 'xz': r['x_when_known'] += 1; bad = True
                        elif int(c) != val >> j & 1: bad = True
                    else:
                        r['unknown'] += 1; r['x_when_unknown'] += c in 'xz'
                if bad:
                    r['total'] += 1
                    if len(r['diffs']) < 3: r['diffs'].append('#%d %s sim=%s ref=%s known=%s in=%s edges=%s' % (k, n, b, format(val, '0%db' % w), format(kn, 'b'), {a: hex(z) for a, z in rows[k].items()}, sorted(ticks[k])))
        r['status'] = 'DIFF' if r['total'] else 'agree'
        return r
    finally: shutil.rmtree(d, ignore_errors=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('names', nargs='*'); ap.add_argument('--verilator', action='store_true')
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('-j', type=int, default=2); ap.add_argument('--json')
    a = ap.parse_args()
    names = a.names or sorted(os.path.relpath(p, ROOT)[:-3] for p in glob.glob(ROOT + '/*/*.sv'))
    with ThreadPoolExecutor(a.j) as ex:
        res = list(ex.map(lambda n: one(n, 'verilator' if a.verilator else 'icarus', a.seed), names))
    for r in res:
        if r['status'] != 'agree' or r['lint'] != 'ok' or r['x_when_unknown'] != r['unknown'] and not a.verilator:
            print(r['status'], r['name'], 'lint', r['lint'], 'unknown bits', r['unknown'], 'of them x/z', r['x_when_unknown'], r.get('msg', ''))
            for x in r['diffs']: print('    ', x)
    c = {}
    for r in res: c[r['status']] = c.get(r['status'], 0) + 1
    print(c, 'known bits', sum(r['known'] for r in res), 'unknown', sum(r['unknown'] for r in res))
    if a.json: json.dump(res, open(a.json, 'w'), indent=1)
main()

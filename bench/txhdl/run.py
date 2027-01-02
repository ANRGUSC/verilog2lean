"""Run from repo root on Linux with the release emitter already built."""
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent
work = base / 'work'
work.mkdir(exist_ok=True)
root = base.parents[1]
os.environ['LEAN_PATH'] = f"{work}:{root}/.lake/build/lib/lean"
os.environ['PYTHONPATH'] = str(root)
os.chdir(work)


def measure(*args):
    result = subprocess.run([base/'target/measure', *args], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode or 'sorry' in result.stdout:
        raise RuntimeError(args, result.stdout)
    return tuple(map(float, Path('metrics').read_text().split()))


def trial(d, route):
    mod = ('N' if route == 'native' else 'X') + d
    src = Path(mod + '.lean')
    rtl = d + '.v'
    ms, rss = measure(base/'target/release/emit', d, route,
                      src if route == 'native' else rtl)
    if route == 'rtl':
        extra = ['--nondet'] if d == 'arith' else []
        t, m = measure(sys.executable, '-m', 'verilog2lean', rtl, '--top', d,
                       '--out', src, *extra)
        ms += t
        rss = max(rss, m)
    build = measure('lean', '-o', mod + '.olean', src)
    proof = measure('lean', base/'proofs'/src)
    return [d, route, src.stat().st_size, ms, rss, *build, *proof,
            hashlib.sha256(src.read_bytes()).hexdigest()]


designs = sys.argv[1:] or ['counter', 'blinky', 'arith', 'alu']
print('trial,design,route,bytes,translate_ms,translate_MiB,build_ms,build_MiB,proof_ms,proof_MiB,sha256', flush=True)
for i in range(4):
    for j, design in enumerate(designs):
        routes = ['native', 'rtl']
        if (i+j) % 2:
            routes.reverse()
        for route in routes:
            result = trial(design, route)
            if i:
                csv.writer(sys.stdout, lineterminator='\n').writerow([i, *[round(v, 3) if isinstance(v, float) else v for v in result]])
                sys.stdout.flush()

"""Check paired data and print medians."""
import csv
from pathlib import Path
from statistics import median

rows = list(csv.DictReader(Path(__file__).with_name("results.csv").open()))
assert len(rows) == 24
print('| Design | Route | Bytes | Emit ms | Build ms | Proof ms | Total ms | Emit MiB | Build MiB | Proof MiB |')
print('|---|---|---:|---:|---:|---:|---:|---:|---:|---:|')
for design in ['counter', 'blinky', 'arith', 'alu']:
    for route in ['native', 'rtl']:
        group = [r for r in rows if (r['design'], r['route']) == (design, route)]
        assert sorted(r['trial'] for r in group) == ['1', '2', '3']
        assert len({r['sha256'] for r in group}) == 1
        times = ['translate_ms', 'build_ms', 'proof_ms']
        for r in group:
            r['total'] = sum(float(r[k]) for k in times)
        cols = times + ['total', 'translate_MiB', 'build_MiB', 'proof_MiB']
        vals = [f'{median(float(r[k]) for r in group):.1f}' for k in cols]
        print('| ' + ' | '.join([design, route, group[0]['bytes'], *vals]) + ' |')

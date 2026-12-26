"""Write README.md from the fixtures and the last check results (usage: readme.py icarus.json verilator.json...)."""
import sys, glob, os, json, collections, runpy
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
F = {}
for f in sorted(glob.glob(R + '/*/*.sv')): F[os.path.relpath(f, R)[:-3]] = runpy.run_path(f[:-3] + '.py')
ic = {r['name']: r for r in json.load(open(sys.argv[1]))}
vl = {}
for p in sys.argv[2:]: vl.update({r['name']: r for r in json.load(open(p)) if r['name'] in F})
C = collections.Counter
th = C(n.split('/')[0] for n in F); ex = C(m['EXPECT'] for m in F.values())
cl, co = collections.defaultdict(list), C()
for n, m in F.items():
    for c in m['CLAUSES']: cl[c].append(n.split('/')[1])
    co.update(m['CONSTRUCTS'])
def st(d): return ', '.join('%d %s' % (v, k) for k, v in C(r['status'] for r in d.values()).most_common())
o = '''# Blind fixtures for an RTL-to-Lean translator

%d designs, each `THEME/NAME.sv` with a hand-written reference `THEME/NAME.py`, in the format of `fixture-format.md`.

## Who wrote this and how

An AI agent (Claude Opus 5.6) wrote the set on 2026-12-25. It had not seen the translator, its documentation, tests or issues, and did not run it. It read only `fixture-format.md` and, for the size-cast question, two public Accellera sv-bc committee pages (message 11518 and the text of Mantis 2269).

1. Each design aims at a rule of IEEE 1800-2017 that tools often get wrong, or at a common piece of RTL.
2. Each `Reference` was written from the intended behaviour (integer arithmetic, queues, lists of bits), not from the RTL text. The same agent wrote both, so a shared misreading of the standard is possible.
3. `check.py` drives `STIMULUS` through Icarus 12 (four-state) and Verilator 5.020 (two-state) and compares every bit just before the active edge.
4. Each difference was settled by the rules of the standard. The remaining ones are in the `NOTE` of the file and below.

`src/*.txt` holds the bundles as written; `tools/build.py` splits them into the fixture files and adds the shared helpers (`mask`, `sx`, `mix`, `Base`) to each `.py`, so that each file stands alone. The clause numbers and titles were cited from memory, without a copy of the standard at hand.

## Protocol

- A sample applies all inputs while the clocks are idle (low for a posedge clock, high for a negedge one), compares the outputs, pulses the ticking clocks at one instant and returns them to idle. The inputs hold during the whole pulse, so one tick also contains the opposite edge (`clocking/both_edges`).
- Single-clock designs tick at every sample. With two clocks each sample draws a random subset, possibly empty.
- Call `outputs(inputs)` and then `clock(inputs, edges)` at every sample, also when `edges` is empty: asynchronous resets and latches act without a clock edge.
- `ASYNC` lists resets that are top-level inputs. `clocking/async_load` derives its set and clear inside.
- `EXPECT` is "open" when some output bits are x or z in normal use, or simulation and hardware differ for a reachable input. Registers that are unknown only before their reset or first load count as "accept". "refuse" means that no single two-valued circuit is faithful.

Run `python3 check.py [--verilator] [--seed N] [THEME/NAME ...]`. `tools/toggle.py` lists output bits that never take both values; those left are constant by design (zero extension, constants).

## Counts

| Theme | Fixtures |
|---|---|
''' % len(F)
o += ''.join('| %s | %d |\n' % x for x in th.items()) + '\n'
o += 'By `EXPECT`: ' + ', '.join('%d %s' % (v, k) for k, v in ex.most_common()) + '.\n\n'
o += '## Check results\n\n- Icarus (seeds 1, 2 and 3 alike): %s; %d known bits compared at seed 1, %d bits marked unknown, of which Icarus shows x or z in %d.\n' % (st(ic), sum(r['known'] for r in ic.values()), sum(r['unknown'] for r in ic.values()), sum(r['x_when_unknown'] for r in ic.values()))
o += '- Verilator (seed 1, known bits only, asynchronous resets first seen inactive): %s.\n' % st(vl)
ok = lambda r: r['status'] == 'agree'
none = [n for n in F if not ok(ic[n]) and not ok(vl[n])]
o += '- Every fixture agrees with at least one of the two simulators.\n' if not none else '- No simulator confirms: %s.\n' % none
o += '- Confirmed by Verilator only, as Icarus 12 does not support the syntax: %s.\n' % ', '.join(n for n in F if ic[n]['status'] == 'unsupported')
o += '- `verilator --lint-only -Wno-fatal` parses all files but: %s.\n' % ', '.join(n for n in F if ic[n]['lint'] != 'ok')
o += '- Bits marked unknown where Icarus shows 0 or 1: %s. These depend on a race or on a free start value.\n' % ', '.join('%s (%d)' % (n, ic[n]['unknown'] - ic[n]['x_when_unknown']) for n in F if ok(ic[n]) and ic[n]['unknown'] != ic[n]['x_when_unknown'])
o += '\n## Notes and disagreements\n\n' + ''.join('- `%s`: %s\n' % (n, m['NOTE']) for n, m in F.items() if 'NOTE' in m)
o += '\n## Fixtures\n\n| Fixture | What it does | Expect |\n|---|---|---|\n' + ''.join('| %s | %s | %s |\n' % (n, m['ABOUT'].replace('|', '\\|'), m['EXPECT']) for n, m in F.items())
key = lambda c: [int(x) if x.isdigit() else 99 for x in c.split()[0].split('.')]
o += '\n## Clauses\n\n| Clause | Count | Fixtures |\n|---|---|---|\n' + ''.join('| %s | %d | %s |\n' % (c, len(v), ', '.join(v)) for c, v in sorted(cl.items(), key=lambda x: key(x[0])))
o += '\n## Constructs\n\n' + '; '.join(k.replace('|', '\\|') + (' (%d)' % v if v > 1 else '') for k, v in sorted(co.items(), key=lambda x: (-x[1], x[0].lower()))) + '\n'
open(R + '/README.md', 'w').write(o)
print(len(F), th, ex, none, len(cl), len(co))

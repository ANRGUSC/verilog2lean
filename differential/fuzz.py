#!/usr/bin/env python3
"""Compare random programs with their models.

  python3 -m differential.fuzz --count 200 --seed 0

Each program goes through the translator in automatic mode, four-state Icarus and Verilator.
An error is a known bit of Icarus that no run of the model shows, a run that Lean or the
Python simulator evaluates differently, or a bit that is unknown in the source and has a
value in the model although the program has no source of unknowns. If Verilator sides with
the model, the simulators disagree among themselves. Such cases are listed apart. Failing
programs shrink and go to build/fuzz."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import shutil
import signal
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(20000)
from bench.notices import notices  # noqa: E402
from differential import lockstep  # noqa: E402
from differential.programs import WARMUP, program, shrink  # noqa: E402
from verilog2lean.automatic import automatic, settle  # noqa: E402
from verilog2lean.expr import Unsupported  # noqa: E402
from verilog2lean.frontend import Options  # noqa: E402

BAD = ("model differs", "Lean differs", "Python differs", "crash", "ports changed")


LIMIT = 40      # Seconds for the solver on one program.


def slow(*_):
    raise TimeoutError


def translate(path, top, slang=False, one=False):
    if one:         # Only the first front end, for speed.
        return settle([str(path)], top, {}, [], Options(slang=slang), 30)
    return automatic([str(path)], top, {}, [], options=Options(slang=slang), timeout=90)


def simulate(tool, programs, paths, work):
    """Traces of many programs, or None for each one that the simulator rejects."""
    if not programs:
        return []
    work.mkdir(parents=True, exist_ok=True)
    try:
        return tool([p.resolve() for p in paths], [p.case for p in programs], work)
    except Exception as e:
        if len(programs) == 1:
            return [str(e)[-400:]]
        half = len(programs)//2
        return simulate(tool, programs[:half], paths[:half], work/"a") + simulate(tool, programs[half:], paths[half:], work/"b")


def judge(prog, c, trace, second):
    """Name the outcome of one program and the run to replay in Lean."""
    v = lockstep.judge(c, prog.case, trace)
    row = dict(known=v.known, unknown=v.unknown, looser=v.looser)
    late = [x for x in v.fixed if x[0] >= 3*WARMUP or not prog.case.clocks]
    apart = second is not None and next(((t, j, b) for t, (x, y) in enumerate(zip(trace, second)) for j, (p, q) in enumerate(zip(x, y))
                                         for b, (m, n) in enumerate(zip(reversed(p), reversed(q))) if m in "01" and m != n), None)
    if v.denied:
        t, name, b = v.denied[0]
        j = list(prog.case.outputs).index(name)
        row.update(where=v.denied[0], bits=len(v.denied))
        if second is None:
            return "model differs", row, None
        sides = all(second[t][list(prog.case.outputs).index(n)][-1-b] != trace[t][list(prog.case.outputs).index(n)][-1-b] for t, n, b in v.denied)
        return "Icarus differs from both" if sides else "model differs", row, None
    if v.status in ("denied as a whole", "undecided"):
        return v.status, row, None
    if apart:
        row["where"] = apart
    if late and not prog.wild:
        row["where"] = late[0]
        return "unknown bit has a value", row, v.run
    return "agree, Verilator differs" if apart else "agree", row, v.run


def batch(job):
    seeds, slang, lean, keep, use_verilator = job
    out = []
    with TemporaryDirectory(dir=ROOT/"build") as directory:
        work = Path(directory)
        programs, paths, circuits = [], [], []
        for seed in seeds:
            prog = program(seed)
            path = (work/f"p{seed}.sv").relative_to(ROOT)
            path.write_text(prog.text())
            row = dict(seed=seed, wild=prog.wild)
            out.append(row)
            try:
                c, meta = translate(path, prog.top, slang)
                lockstep.check_ports(c, prog.case)
                row.update(front_end=meta["front_end"], relaxations=[r["option"] for r in meta["relaxations"]], choices=len(c.info["choices"]))
            except Unsupported as e:
                row.update(outcome="refused", reason=str(e)[-400:])
                c = None
            except Exception as e:
                row.update(outcome="crash", reason=repr(e)[-600:])
                c = None
            programs.append(prog)
            paths.append(path)
            circuits.append(c)
        live = [k for k, c in enumerate(circuits) if c]
        pick = lambda xs: [xs[k] for k in live]
        first = simulate(lockstep.icarus, pick(programs), pick(paths), work/"icarus")
        second = simulate(lockstep.verilator, pick(programs), pick(paths), work/"verilator") if use_verilator else [None]*len(live)
        runs = []
        for k, trace, other in zip(live, first, second):
            row, prog, c = out[k], programs[k], circuits[k]
            if isinstance(trace, str):
                row.update(outcome="Icarus rejects it", reason=trace)
                continue
            if isinstance(other, str):
                row["verilator"] = other[-300:]
                other = None
            try:
                began = time.monotonic()
                signal.signal(signal.SIGALRM, slow)
                signal.alarm(LIMIT)
                try:
                    row["outcome"], found, run = judge(prog, c, trace, other)
                finally:
                    signal.alarm(0)
                row.update(found, seconds=round(time.monotonic()-began, 2))
                if run:
                    if lockstep.differs(trace, lockstep.python_run(c, prog.case, run)):
                        row["outcome"] = "Python differs"
                    elif lean and len(c.info["gates"]) < 1500:
                        runs.append((k, trace, (c, prog.case, run)))
            except TimeoutError:
                row["outcome"] = "undecided"
            except Exception as e:
                row.update(outcome="crash", reason=repr(e)[-600:])
        if runs:
            try:
                for (k, trace, _), seen in zip(runs, lockstep.lean_runs([r for _, _, r in runs], work)):
                    out[k]["lean"] = True
                    if lockstep.differs(trace, seen):
                        out[k]["outcome"] = "Lean differs"
            except Exception as e:
                out[runs[0][0]].update(outcome="crash", reason="Lean: "+repr(e)[-900:])
        for row, prog in zip(out, programs):
            if row["outcome"] in keep:
                (ROOT/"build/fuzz").mkdir(exist_ok=True)
                (ROOT/f"build/fuzz/p{row['seed']}.sv").write_text(prog.text())
    return out


def reduce(seed, slang=False, seconds=int(os.environ.get("SHRINK_SECONDS", 90))):
    """Shrink one failing program to a small one with the same outcome."""
    prog = program(seed)
    with TemporaryDirectory(dir=ROOT/"build") as directory:
        work, last = Path(directory), []
        def outcome(p):
            path = (work/"p.sv").relative_to(ROOT)
            path.write_text(p.text())
            shutil.rmtree(work/"obj", ignore_errors=True)
            try:
                trace = lockstep.icarus([path.resolve()], [p.case], work)[0]
                c, _ = translate(path, p.top, slang, True)
            except Unsupported:
                return "refused"
            found, row, run = judge(p, c, trace, None)
            if "where" in row:
                last.append(row["where"][0])
            if found == "agree" and run and lockstep.differs(trace, lockstep.python_run(c, p.case, run)):
                return "Python differs"
            return found
        want = outcome(prog)
        if want == "refused" and not slang:
            slang = True
            want = outcome(prog)
        if last:        # Later rows play no part.
            n = last[-1]//3 + 1
            prog.case.rows, prog.case.ticks = prog.case.rows[:n], prog.case.ticks[:n]
        signal.signal(signal.SIGALRM, slow)
        def same(p):
            signal.alarm(8)
            try:
                return outcome(p) == want
            finally:
                signal.alarm(0)
        small = shrink(prog, same, seconds) if want not in ("agree", "refused") else prog
        return want + (" with slang" if slang else ""), small.text()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--seed", type=int, default=0, help="the first seed")
    parser.add_argument("--batch", type=int, default=40)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--slang", action="store_true", help="read all programs with slang")
    parser.add_argument("--lean", type=int, default=1, metavar="N", help="run Lean on every Nth batch, 0 for none")
    parser.add_argument("--no-verilator", action="store_true")
    parser.add_argument("--reduce", type=int, metavar="SEED", help="shrink one failing program and print it")
    parser.add_argument("--seeds", type=int, nargs="*", help="only these programs")
    parser.add_argument("--report", type=Path, default=ROOT/"build/fuzz.json")
    args = parser.parse_args()
    (ROOT/"build").mkdir(exist_ok=True)
    if args.reduce is not None:
        found, text = reduce(args.reduce, args.slang)
        print(f"// {found}\n{text}")
        return
    keep = (*BAD, "unknown bit has a value", "denied as a whole", "Icarus differs from both", "undecided")
    seeds = args.seeds or range(args.seed, args.seed+args.count)
    jobs = [(seeds[k:k+args.batch], args.slang, args.lean and n % args.lean == 0, keep, not args.no_verilator)
            for n, k in enumerate(range(0, len(seeds), args.batch))]
    rows, started = [], time.time()
    with ProcessPoolExecutor(args.workers) as pool:
        for part in pool.map(batch, jobs):
            rows += part
            print(f"{len(rows)} after {time.time()-started:.0f} s: {dict(Counter(r['outcome'] for r in rows))}", flush=True)
    totals = dict(Counter(r["outcome"] for r in rows))
    odd = [r for r in rows if r["outcome"] in keep]
    args.report.write_text(json.dumps(dict(programs=len(rows), first_seed=args.seed, slang=args.slang, outcomes=totals,
                                           evaluated_in_lean=sum("lean" in r for r in rows), known_bits=sum(r.get("known", 0) for r in rows),
                                           refusals=Counter(r["reason"].strip().splitlines()[-1][:160] for r in rows if r["outcome"] == "refused").most_common(20),
                                           cases=odd, rows=rows), indent=1) + "\n")
    print(json.dumps(totals))
    for r in odd[:20]:
        print(r["seed"], r["outcome"], r.get("where"), r.get("reason", "")[:200])
    notices("Random programs", [json.dumps(totals), *(f"{r['seed']} {r['outcome']} {r.get('where', '')} {r.get('reason', '')[-200:]!r}" for r in odd if "outcome" in r)])
    if any(r["outcome"] in BAD for r in rows):
        sys.exit(1)


if __name__ == "__main__":
    main()

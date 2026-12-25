#!/usr/bin/env python3
"""Compare the independent fixtures with their models.

  python3 -m differential.independent --report build/independent.json

Someone who did not write the translator wrote each fixture: a source, a stimulus and a
reference model in Python that follows the standard. For every output bit at every sample
this compares four-state Icarus, the reference, the Python circuit simulator and the Lean
evaluator of the generated model. A bit that is x or z in the source must stay open in the
model, or the design must be refused. Differences that are understood stand with their cause
in causes.json. Any other difference fails, and so does a listed one that no longer occurs."""
import argparse
from collections import Counter
import importlib.util
import json
import os
from pathlib import Path
from random import Random
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(20000)
from differential import lockstep  # noqa: E402
from verilog2lean.automatic import automatic  # noqa: E402
from verilog2lean.expr import Unsupported  # noqa: E402
from verilog2lean.frontend import Options  # noqa: E402

HERE = ROOT/"differential/independent"
CAUSES = ROOT/"differential/causes.json"
SEED = 20261225


def load(path):
    spec = importlib.util.spec_from_file_location(f"fixture_{path.parent.name}_{path.stem}", path)
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    return module


def case_of(name, fixture):
    clocks = dict(fixture.CLOCKS)
    inputs = {n: w for n, w in fixture.PORTS["inputs"].items() if n not in clocks}
    rows = fixture.STIMULUS(Random(SEED))
    rng, ticks = Random(SEED+1), []
    for k in range(len(rows)):
        # Several clocks tick together while the design is in reset, and in any mixture later.
        some = {c for c in clocks if rng.random() < .6}
        ticks.append(set(clocks) if len(clocks) < 2 or k < 6 else some or {rng.choice(sorted(clocks))})
    return lockstep.Case(name, inputs, dict(fixture.PORTS["outputs"]), clocks, rows, ticks)


def reference(fixture, case):
    """What the reference expects before each active edge, as (value, known mask)."""
    model, out = fixture.Reference(), []
    for row, ticks in zip(case.rows, case.ticks):
        seen = model.outputs(dict(row))
        out.append([seen[name] for name in case.outputs])
        if case.clocks:
            model.clock(dict(row), set(ticks))
    return out


def against_reference(case, trace, expected):
    """Bits where the simulated source and the reference differ, by kind."""
    out = Counter()
    first = {}
    for t, want in enumerate(expected):
        for (name, w), bits, (value, mask) in zip(case.outputs.items(), trace[3*t], want, strict=True):
            for b, bit in enumerate(reversed(bits)):
                kind = None
                if mask >> b & 1:
                    if bit not in "01":
                        kind = "source unknown, reference known"
                    elif int(bit) != value >> b & 1:
                        kind = "source and reference differ"
                elif bit in "01":
                    kind = "source known, reference unknown"
                if kind:
                    out[kind] += 1
                    first.setdefault(kind, f"sample {t}, {name}[{b}]")
    return {k: dict(bits=n, first=first[k]) for k, n in out.items()}


def grade(path, work, slang=False):
    """The result of one fixture, and the run to replay in Lean."""
    fixture, name = load(path), path.stem
    source = path.with_suffix(".sv").relative_to(ROOT)
    row = dict(fixture=f"{path.parent.name}/{name}", about=fixture.ABOUT, clauses=fixture.CLAUSES, expect=fixture.EXPECT, differences={})
    case = case_of(name, fixture)
    row.update(samples=len(case.rows), observations=3*len(case.rows))
    folder = work/name
    folder.mkdir(parents=True)
    trace = None
    try:
        trace = lockstep.icarus([source.resolve()], [case], folder)[0]
    except RuntimeError as e:
        row["differences"]["Icarus rejects the source"] = dict(detail=str(e)[-300:])
    expected = reference(fixture, case)
    if trace:
        row["differences"].update(against_reference(case, trace, expected))
    else:       # The reference alone decides, at the samples before each edge.
        words = [["".join(str(v >> b & 1) if m >> b & 1 else "x" for b in reversed(range(w))) for (v, m), w in zip(want, case.outputs.values())]
                 for want in expected]
        trace = [x for want in words for x in (want, ["x"*w for w in case.outputs.values()], ["x"*w for w in case.outputs.values()])]
    try:
        c, meta = automatic([str(source)], name, {}, [], options=Options(slang=slang))
    except Unsupported as e:
        row.update(result="refused", reason=str(e)[-300:])
        if fixture.EXPECT == "accept":
            row["differences"]["refused"] = dict(detail=str(e)[-300:])
        return row, None
    lockstep.check_ports(c, case)
    row.update(front_end=meta["front_end"], relaxations=[r["option"] for r in meta["relaxations"]], choices=len(c.info["choices"]))
    if fixture.EXPECT == "refuse":
        row["differences"]["accepted"] = dict(detail=fixture.WHY)
    v = lockstep.judge(c, case, trace)
    row.update(result=v.status, known=v.known, unknown=v.unknown, looser=v.looser)
    if v.status.startswith("denied") or v.status == "undecided":
        where = v.denied[0] if v.denied else None
        row["differences"]["model " + v.status] = dict(bits=len(v.denied), first=str(where))
        return row, None
    if v.fixed:
        row["differences"]["unknown in the source, fixed in the model"] = dict(bits=len(v.fixed), first=str(v.fixed[0]))
    if lockstep.differs(trace, lockstep.python_run(c, case, v.run)):
        row["differences"]["Python simulator differs"] = {}
    return row, (c, case, v.run, trace, expected)


def with_reference(case, seen, expected):
    """The first bit where the Lean run and the reference differ, or None."""
    for t, want in enumerate(expected):
        for name, got, (value, mask) in zip(case.outputs, seen[3*t], want, strict=True):
            if (got ^ value) & mask:
                return f"sample {t}, {name}: Lean {got:#x}, reference {value:#x} with mask {mask:#x}"
    return None


def undocumented(rows, causes):
    """Differences without a cause, and causes without a difference."""
    bad = []
    for row in rows:
        known = causes.get(row["fixture"], {})
        bad += [f"{row['fixture']}: {kind} {detail}" for kind, detail in row["differences"].items() if kind not in known]
        bad += [f"{row['fixture']}: the listed difference {kind!r} no longer occurs" for kind in known if kind not in row["differences"]]
    return bad


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--only", default="", help="part of a fixture name")
    parser.add_argument("--slang", action="store_true", help="read all fixtures with slang")
    parser.add_argument("--report", type=Path, default=ROOT/"build/independent.json")
    args = parser.parse_args()
    os.chdir(ROOT)
    (ROOT/"build").mkdir(exist_ok=True)
    paths = [p for p in sorted(HERE.glob("*/*.py")) if args.only in f"{p.parent.name}/{p.stem}"]
    if not paths:
        parser.error("no fixture")
    rows, jobs = [], []
    with TemporaryDirectory(dir=ROOT/"build") as directory:
        work = Path(directory)
        for path in paths:
            row, job = grade(path, work/path.parent.name, args.slang)
            rows.append(row)
            if job:
                jobs.append((row, *job))
        if jobs:
            for (row, c, case, run, trace, expected), seen in zip(jobs, lockstep.lean_runs([j[1:4] for j in jobs], work)):
                row["lean_observations"] = len(seen)
                where = lockstep.differs(trace, seen)
                if where:
                    row["differences"]["Lean differs from the source"] = dict(first=str(where))
                where = with_reference(case, seen, expected)
                if where:
                    row["differences"]["Lean differs from the reference"] = dict(first=where)
    causes = json.loads(CAUSES.read_text()) if CAUSES.exists() else {}
    if args.only or args.slang:
        causes = {r["fixture"]: causes.get(r["fixture"], {}) for r in rows}
    bad = undocumented(rows, causes)
    for row in rows:
        row["causes"] = causes.get(row["fixture"], {})
        print(f"{row['fixture']}: {row['result']}" + "".join(f"; {k}" for k in row["differences"]), flush=True)
    totals = dict(fixtures=len(rows), results=dict(Counter(r["result"] for r in rows)), agree=sum(not r["differences"] for r in rows),
                  documented=sum(bool(r["differences"]) for r in rows) - len({b.split(":")[0] for b in bad}), undocumented=len(bad),
                  known_bits=sum(r.get("known", 0) for r in rows), unknown_bits=sum(r.get("unknown", 0) for r in rows))
    args.report.write_text(json.dumps(dict(totals=totals, fixtures=rows), indent=1) + "\n")
    print(json.dumps(totals))
    if bad:
        print("\n".join(bad))
        sys.exit(1)


if __name__ == "__main__":
    main()

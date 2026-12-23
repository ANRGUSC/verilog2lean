"""Measure automatic proofs on accepted designs, with injected faults.

  python3 -m bench.proofs --root DIR --split development --every 10

A design counts as proved when Lean's kernel accepts at least one nontrivial
register invariant or RTL assertion. A design where only the reset values are
proved counts separately. Each fault changes one cell of the
netlist. A fault is caught when some proved claim fails on the changed
circuit. Many faults only touch data that no invariant describes, or change
nothing observable, so the catch rate is a floor on usefulness and never
reaches one."""
import argparse
from collections import Counter
import copy
import json
from multiprocessing import Pool
import os
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(20000)
from bench.run import TIMEOUT  # noqa: E402
from verilog2lean.automatic import automatic  # noqa: E402
from verilog2lean.expr import Unsupported  # noqa: E402
from verilog2lean.frontend import Options  # noqa: E402
from verilog2lean.invariants import Explorer, document  # noqa: E402
from verilog2lean.known import audit_names  # noqa: E402
from verilog2lean.lower import Circuit  # noqa: E402
from verilog2lean.sweep import settled  # noqa: E402

FAULTS = 12
SWAP = {"$eq": "$ne", "$ne": "$eq", "$add": "$sub", "$sub": "$add", "$and": "$or", "$or": "$and",
        "$lt": "$le", "$le": "$lt", "$gt": "$ge", "$ge": "$gt", "$logic_and": "$logic_or", "$logic_or": "$logic_and"}


def fault(module, rng):
    """One changed cell: an operator, a branch order, a constant bit or a reset."""
    m = copy.deepcopy(module)
    names = [n for n, c in m["cells"].items() if c["type"] in SWAP or c["type"] == "$mux" or "SRST" in c["connections"]]
    if not names:
        return None
    c = m["cells"][rng.choice(sorted(names))]
    if c["type"] == "$mux":
        w = c["connections"]
        w["A"], w["B"] = w["B"], w["A"]
    elif "SRST" in c["connections"]:
        value = list(c["parameters"]["SRST_VALUE"])
        k = rng.randrange(len(value))
        value[k] = "0" if value[k] == "1" else "1"
        c["parameters"]["SRST_VALUE"] = "".join(value)
    else:
        fixed = [k for k, b in enumerate(c["connections"]["B"]) if b in ("0", "1")]
        if fixed and rng.random() < .5:
            k = rng.choice(fixed)
            c["connections"]["B"][k] = "0" if c["connections"]["B"][k] == "1" else "1"
        else:
            c["type"] = SWAP[c["type"]]
    return m


def grade(job):
    d, mutate = job
    started, row = time.time(), dict(id=d["id"], file=d["file"])
    try:
        c, meta = automatic(d["files"], d["top"], {}, [], options=Options(incdirs=tuple(d["incdirs"])), timeout=TIMEOUT)
    except (Unsupported, subprocess.TimeoutExpired, ValueError, KeyError, RecursionError):
        return dict(row, grade="not translated")
    if not c.info["registers"]:
        return dict(row, grade="combinational")
    explorer = Explorer(c)
    found = explorer.discover(limit=12, seconds=40)
    proved, unproved = explorer.goals(seconds=20)
    reset = explorer.resets_all()
    row.update(gates=len(c.info["gates"]), registers=len(c.info["registers"]), invariants=len(found),
               assertions=len(proved), open_assertions=len(unproved),
               reset_registers=len(reset["values"]) if reset else 0, search=round(time.time()-started, 1))
    if not found and not proved and not reset:
        return dict(row, grade="nothing found")
    text, expected, claims = document(c, ([reset] if reset else []) + found + proved, explorer)
    row["claims"] = [x["invariant"] for x in claims]
    with TemporaryDirectory() as directory:
        path = Path(directory)/"Proof.lean"
        path.write_text(text)
        env = dict(os.environ, LEAN_PATH=str(ROOT/".lake/build/lib/lean"), LEAN_NUM_THREADS="1")
        try:
            p = subprocess.run(["lean", "-DwarningAsError=true", "-s", "64000", str(path)], env=env,
                               capture_output=True, text=True, timeout=200)
        except subprocess.TimeoutExpired:
            return dict(row, grade="Lean timeout")
    names, extra = audit_names(p.stdout)
    if p.returncode < 0 or "memory" in p.stdout[-400:] + p.stderr[-400:]:
        return dict(row, grade="Lean out of resources")
    if p.returncode or extra or sorted(names) != sorted(expected):
        # A claim that the kernel evaluates to false would mean a wrong search.
        false = "evaluated" in p.stdout and "false" in p.stdout
        return dict(row, grade="claim false in Lean" if false else "other Lean error", detail=p.stdout[:600])
    row["grade"] = "proved" if found or proved else "reset only"
    if mutate:
        rng, caught, tried = random.Random(d["id"]), 0, 0
        for _ in range(FAULTS):
            m = fault(c.module, rng)
            if m is None:
                break
            try:
                bad = Explorer(Circuit(m, True, events=c.events, ports_only=c.ports_only, features=c.features).build())
            except (Unsupported, KeyError):
                continue
            ids = {r["name"]: i for i, r in bad.reg.items()}
            tried += 1
            if reset:
                new = settled(bad.c, reset["start"], bad.next)[0]
                names = {i: x["name"] for i, x in explorer.reg.items()}
                if all(i in bad.inputs for i, _ in reset["start"]) and any(
                        ids.get(names[i]) is not None and new.get(ids[names[i]]) != v for i, v in reset["values"].items()):
                    caught += 1
                    continue
            for r in found:
                group = [ids.get(explorer.reg[i]["name"]) for i in r["group"]]
                if None in group or (r["kind"] == "start" and any(i not in bad.inputs for i, _ in r["start"])):
                    continue
                if bad.holds(group, r["values"], r["kind"], r["start"]) is False:
                    caught += 1
                    break
        row.update(faults=tried, caught=caught)
    return dict(row, seconds=round(time.time()-started, 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--split", choices=["development", "heldout", "heldout-2"], required=True)
    parser.add_argument("--corpus", type=Path, default=Path("build/bench/corpus.json"))
    parser.add_argument("--every", type=int, default=1)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    designs = [d for d in json.loads(args.corpus.read_text()) if d["split"] == args.split][::args.every]
    out = args.corpus.parent.resolve()
    os.chdir(args.root)
    rows = []
    with Pool(args.workers, maxtasksperchild=20) as pool:
        for row in pool.imap_unordered(grade, [(d, True) for d in designs]):
            rows.append(row)
            if args.split == "development":
                with (out/"proofs.jsonl").open("w" if len(rows) == 1 else "a") as f:
                    f.write(json.dumps(row) + "\n")
    sequential = [r for r in rows if r["grade"] not in ("not translated", "combinational")]
    summary = dict(split=args.split, modules=len(rows), grades=dict(Counter(r["grade"] for r in rows)),
                   sequential=len(sequential), proved=sum(r["grade"] == "proved" for r in sequential),
                   invariants=sum(r["invariants"] for r in sequential if r["grade"] == "proved"),
                   reset_theorems=sum(r["reset_registers"] > 0 for r in sequential if r["grade"] in ("proved", "reset only")),
                   assertions=sum(r["assertions"] for r in sequential if r["grade"] == "proved"),
                   faults=sum(r.get("faults", 0) for r in rows), caught=sum(r.get("caught", 0) for r in rows))
    (out/f"{args.split}-proofs.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()

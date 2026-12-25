"""Grade the translator on one split.

  python3 -m bench.run --root DIR --split development --simulate 4
  python3 -m bench.run --root DIR --split heldout --simulate 1

Each module first passes through reference front ends, independently of the
translator's own checks. Modules that none of them elaborate leave the
denominator. A net with conflicting drivers must be refused.

Held-out results are reduced to totals before anything is printed or saved."""
import argparse
from collections import Counter
import hashlib
import json
from multiprocessing import Pool
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.setrecursionlimit(20000)
from bench.corpus import SPLITS  # noqa: E402
from bench.notices import notices  # noqa: E402
from bench.simulate import call, compare  # noqa: E402
from verilog2lean.automatic import automatic  # noqa: E402
from verilog2lean.expr import Unsupported  # noqa: E402
from verilog2lean.frontend import Options  # noqa: E402

TIMEOUT = 45
# Held-out sets whose numbers are published. They are development data now, so details are saved.
SPENT = {"heldout", "heldout-2", "heldout-3"}


def sealed(split):
    return split.startswith("heldout") and split not in SPENT


def reference(d, cache):
    """Does an ordinary flow elaborate this module with default parameters?"""
    key = hashlib.sha256(json.dumps([d["id"], d["file"], d["files"], d["incdirs"]]).encode()).hexdigest()[:24]
    path = cache / f"{key}.json"
    result = json.loads(path.read_text()) if path.exists() else dict(front_end=None, errors={})
    if result["front_end"]:
        return result
    include, files = " ".join("-I"+x for x in d["incdirs"]), " ".join(d["files"])
    # Loop variables shared by processes drive nothing, so they are no conflict.
    finish = f"hierarchy -check -top {d['top']}; proc; flatten; opt_clean; tribuf; check"
    attempts = [("yosys", [os.environ.get("YOSYS", "yosys"), "-q", "-p", f"read_verilog -sv {include} {files}; {finish}"]),
                ("slang", [os.environ.get("YOSYS_SLANG", "yowasp-yosys"), "-q", "-p",
                           f"read_slang -j 1 --unroll-limit 65536 --top {d['top']} -D SYNTHESIS=1 {include} {files}; {finish}"])]
    attempts.append(("slang (single unit)", [x.replace("-j 1", "-j 1 --single-unit") for x in attempts[1][1]]))
    for name, command in attempts:
        if name in result["errors"]:
            continue
        code, log = run_with_stderr(command)
        if code == 0 and re.search(r"Identifier `\\[^']*[.\[][^']*' is implicitly declared", log):
            # The parser took a struct or interface member for a new wire.
            code, log = 1, "misread member: " + log
        if code == 0:
            result.update(front_end=name, conflict="conflicting" in log or "Driver-driver" in log)
            break
        result["errors"][name] = log[-300:]
    path.write_text(json.dumps(result))
    return result


def observable(d, ref):
    """Does the reference see an output, or an assertion? Otherwise no behavior exists to model."""
    include, files = " ".join("-I"+x for x in d["incdirs"]), " ".join(d["files"])
    if ref["front_end"] == "yosys":
        tool, read = os.environ.get("YOSYS", "yosys"), f"read_verilog -sv {include} {files}"
    else:
        tool, read = os.environ.get("YOSYS_SLANG", "yowasp-yosys"), (
            f"read_slang -j 1 --unroll-limit 65536{' --single-unit' if 'unit' in ref['front_end'] else ''} --top {d['top']} -D SYNTHESIS=1 {include} {files}")
    code, _ = run_with_stderr([tool, "-q", "-p", f"{read}; hierarchy -check -top {d['top']}; proc; flatten; "
                               f"cd {d['top']}; select -assert-min 1 o:* t:$check t:$assert"])
    return code == 0


def run_with_stderr(command):
    try:
        p = subprocess.run(command, capture_output=True, text=True, timeout=TIMEOUT, errors="replace")
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return -9, "timeout"


def grade(job):
    d, n, args = job
    started = time.time()
    row = dict(id=d["id"], file=d["file"], repo=d["repo"], lines=d["lines"], reference=reference(d, args["cache"]))
    ref = row["reference"]
    if ref["front_end"] is None:
        return dict(row, grade="not elaborated by the reference")
    try:
        c, meta = automatic(d["files"], d["top"], {}, [], options=Options(incdirs=tuple(d["incdirs"])), timeout=TIMEOUT)
        row.update(front_end=meta["front_end"], relaxations=[r["option"] for r in meta["relaxations"]],
                   gates=len(c.info["gates"]), registers=len(c.info["registers"]), choices=len(c.info["choices"]))
    except Exception as e:  # A crash is a refusal too, and must not end the run.
        row["error"] = f"{type(e).__name__}: {e}"[-1500:]
        grade_name = "refused as required" if ref["conflict"] else "refused" if observable(d, ref) else "nothing to observe"
        return dict(row, grade=grade_name, seconds=round(time.time()-started, 1))
    # The reference also reports a net with several tri-state drivers. The translator reads those,
    # and refuses such a net if another driver is always on.
    shared = ref["conflict"] and "tristate" in row["relaxations"]
    row["grade"] = "accepted with a shared tri-state net" if shared else "accepted despite a conflict" if ref["conflict"] else "accepted"
    if args["simulate"] and n % args["simulate"] == 0:
        work = args["work"] / hashlib.sha256((d["id"]+d["file"]).encode()).hexdigest()[:16]
        try:
            row["simulation"] = compare(d, c, work, meta["dependencies"], meta["readings"])
            if row["simulation"]["status"] == "mismatch" and "pragmas" in row["relaxations"]:
                # The simulators also run text between translate_off and translate_on.
                row["simulation"]["status"] = "differs under a declared reading"
        except (ValueError, OSError, KeyError) as e:
            row["simulation"] = dict(status="harness error", detail=repr(e)[:300])
        if row["simulation"]["status"] .startswith(("agree", "skipped")):
            shutil.rmtree(work, ignore_errors=True)
    return dict(row, seconds=round(time.time()-started, 1))


def totals(rows):
    grades = Counter(r["grade"] for r in rows)
    sims = Counter(r["simulation"]["status"] for r in rows if "simulation" in r)
    judged = [r for r in rows if r["grade"] in ("accepted", "refused")]
    accepted = grades["accepted"]
    return dict(modules=len(rows), grades=dict(grades), eligible=len(judged), accepted=accepted,
                acceptance=round(accepted/len(judged), 4) if judged else None,
                front_ends=dict(Counter(r["front_end"] for r in judged if "front_end" in r)),
                strict=sum(r["grade"] == "accepted" and not r["relaxations"] for r in judged),
                simulated=sum(sims.values()), simulation=dict(sims))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--split", choices=SPLITS, required=True)
    parser.add_argument("--corpus", type=Path, default=Path("build/bench/corpus.json"))
    parser.add_argument("--simulate", type=int, default=0, metavar="N", help="simulate every Nth module, 0 for none")
    parser.add_argument("--every", type=int, default=1, help="development only: grade every Nth module")
    parser.add_argument("--only", help="development only: regular expression on module ids")
    parser.add_argument("--shard", default="0/1", metavar="K/N", help="spent sets only: grade part K of N, counted from 0")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    shard, shards = map(int, args.shard.split("/"))
    if sealed(args.split) and (args.only or args.every != 1 or shards != 1):
        parser.error("the held-out split is graded whole")
    designs = [d for d in json.loads(args.corpus.read_text()) if d["split"] == args.split]
    if args.only:
        designs = [d for d in designs if re.search(args.only, d["id"])]
    out = (args.corpus.parent).resolve()
    cache = out / "reference"
    cache.mkdir(exist_ok=True)
    jobs = [(d, n, dict(simulate=args.simulate, cache=cache, work=out / "work")) for n, d in enumerate(designs)][shard::shards][::args.every]
    os.chdir(args.root)
    rows, started = [], time.time()
    detail = out / f"{args.split}.jsonl"
    with Pool(args.workers, maxtasksperchild=40) as pool:
        for row in pool.imap_unordered(grade, jobs):
            rows.append(row)
            if not sealed(args.split):
                with detail.open("w" if len(rows) == 1 else "a") as f:
                    f.write(json.dumps(row) + "\n")
            if len(rows) % 50 == 0:
                print(f"{len(rows)}/{len(jobs)} after {time.time()-started:.0f} s", flush=True)
    summary = dict(split=args.split, **totals(rows), seconds=round(time.time()-started))
    (out / f"{args.split}-summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    if sealed(args.split):
        shutil.rmtree(out / "work", ignore_errors=True)
    print(json.dumps(summary, indent=1))
    notices("Totals", [json.dumps(summary)])
    if not sealed(args.split):
        notices("To explain", [brief(r) for r in rows if brief(r)])


def brief(row):
    """One line for a design that needs a look."""
    sim = row.get("simulation", {})
    if row["grade"] == "refused":
        return f"{row['id']} refused {row['error'][-160:]!r}"
    if row["grade"] == "accepted despite a conflict" or sim.get("status", "agree") not in ("agree", "agree up to open bits", "skipped"):
        return " ".join([row["id"], row["grade"], row["front_end"], sim.get("status", ""), *map(str, (sim.get("ports", ""), sim.get("first", ""), sim.get("detail", "")[-120:]))])
    return None


if __name__ == "__main__":
    main()

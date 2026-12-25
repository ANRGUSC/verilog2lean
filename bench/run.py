"""Grade the translator on one split.

  python3 -m bench.run --root DIR --split development --simulate 4
  python3 -m bench.run --root DIR --split heldout-3 --simulate 1 --shard 2/8

Each module first passes through reference front ends, independently of the
translator's own checks. Modules that none of them elaborate leave the
denominator. A net with conflicting drivers must be refused.

Results of a sealed split are reduced to totals before anything is printed or saved."""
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
from tempfile import gettempdir
import time
import traceback

from bench.corpus import SEALED, SPLITS, TOOL
from bench.shards import arguments, discretion, guard, rates, stamp, suffix

sys.path.insert(0, str(TOOL))
sys.setrecursionlimit(20000)
from bench.simulate import call, compare  # noqa: E402
from verilog2lean.automatic import automatic  # noqa: E402
from verilog2lean.expr import Unsupported  # noqa: E402
from verilog2lean.frontend import Options  # noqa: E402

TIMEOUT = 45


def reference(d, cache):
    """Does an ordinary flow elaborate this module with default parameters?"""
    key = hashlib.sha256(json.dumps([d["id"], d["file"], d["files"], d["incdirs"]]).encode()).hexdigest()[:24]
    path = cache / f"{key}.json" if cache else None
    result = json.loads(path.read_text()) if path and path.exists() else dict(front_end=None, errors={})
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
    if path:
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


def guarded(job):
    try:
        return grade(job)
    except Exception:  # An error of the benchmark itself counts, and must not end the run.
        d = job[0]
        return dict(id=d["id"], file=d["file"], repo=d["repo"], lines=d["lines"], grade="harness error", error=traceback.format_exc()[-1500:])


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
        if row["simulation"]["status"].startswith(("agree", "skipped")):
            shutil.rmtree(work, ignore_errors=True)
    return dict(row, seconds=round(time.time()-started, 1))


def totals(rows):
    grades = Counter(r["grade"] for r in rows)
    sims = Counter(r["simulation"]["status"] for r in rows if "simulation" in r)
    judged = [r for r in rows if r["grade"] in ("accepted", "refused")]
    accepted = grades["accepted"]
    return dict(modules=len(rows), grades=dict(grades), eligible=len(judged), accepted=accepted,
                front_ends=dict(Counter(r["front_end"] for r in judged if "front_end" in r)),
                strict=sum(r["grade"] == "accepted" and not r["relaxations"] for r in judged),
                simulated=sum(sims.values()), simulation=dict(sims))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--split", choices=SPLITS, required=True)
    parser.add_argument("--corpus", type=Path, default=Path("build/bench/corpus.json"))
    parser.add_argument("--simulate", type=int, default=0, metavar="N", help="simulate every Nth module, 0 for none")
    arguments(parser)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    guard(parser, args)
    sealed = args.split in SEALED
    designs = [d for d in json.loads(args.corpus.read_text()) if d["split"] == args.split]
    if args.only:
        designs = [d for d in designs if re.search(args.only, d["id"])]
    out = (args.corpus.parent).resolve()
    cache = None if sealed else out / "reference"
    if cache:
        cache.mkdir(exist_ok=True)
    # Numbered before any cut, so shards simulate the designs that a whole run does.
    jobs = [(d, n, dict(simulate=args.simulate, cache=cache)) for n, d in enumerate(designs)][::args.every]
    run = stamp(args, "translate", len(jobs))
    jobs = jobs[args.shard[0]-1::args.shard[1]]
    os.chdir(args.root)
    rows, started, detail = [], time.time(), out / f"{args.split}{suffix(args.shard)}.jsonl"
    if not sealed:
        detail.write_text("")
    with discretion(args.split) as say:
        work = Path(gettempdir()) / "work" if sealed else out / "work"
        with Pool(args.workers, maxtasksperchild=40) as pool:
            for row in pool.imap_unordered(guarded, [(d, n, dict(a, work=work)) for d, n, a in jobs]):
                rows.append(row)
                if not sealed:
                    with detail.open("a") as f:
                        f.write(json.dumps(row) + "\n")
                if len(rows) % 50 == 0:
                    say(f"{len(rows)}/{len(jobs)} after {time.time()-started:.0f} s")
        summary = rates(dict(split=args.split, run=run, **totals(rows), seconds=round(time.time()-started)))
        (out / f"{args.split}-summary{suffix(args.shard)}.json").write_text(json.dumps(summary, indent=1) + "\n")
        say(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()

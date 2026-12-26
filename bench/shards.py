"""Cut a benchmark run into shards, and add up the totals of its shards.

  python3 -m bench.run --root DIR --split development --shard 2/8
  python3 -m bench.shards build/bench/parts --out build/bench

Each shard takes every Nth design of the run, so together they cover each design
once. The merge refuses missing, repeated or unlike shards. This module also
holds the rules for a sealed split: graded whole, on purpose, and in silence."""
import argparse
from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from bench.corpus import PROJECTS, SEALED, TOOL, sha

ROOT = Path(__file__).resolve().parents[1]
# Shares that follow from the counts: the parts of the numerator, and the denominator.
RATES = {"acceptance": (("accepted",), "eligible"), "proved_rate": (("proved",), "sequential"),
         "visible_caught_rate": (("visible_caught",), "visible"),
         "rules_decided_rate": (("rules_proved", "rules_checked"), "rules"),
         "assertions_decided_rate": (("assertions", "false_assertions"), "all_assertions")}


def part(text):
    m = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", text)
    if not m or int(m[1]) > int(m[2]):
        raise argparse.ArgumentTypeError("a shard is I/N with I from 1 to N")
    return int(m[1]), int(m[2])


def arguments(parser):
    parser.add_argument("--only", help="regular expression on module ids")
    parser.add_argument("--every", type=int, default=1, help="take every Nth module")
    parser.add_argument("--shard", type=part, default=(1, 1), metavar="I/N", help="take part I of N")
    parser.add_argument("--confirm", help="a sealed split needs score- and its name here")


def guard(parser, args):
    """A sealed split is graded whole, and only by someone who says so."""
    if args.split in SEALED:
        if args.only or args.every != 1 or getattr(args, "offset", 0) or getattr(args, "simulate", 1) != 1:
            parser.error("a sealed split is graded whole, with --simulate 1 in bench.run")
        if args.confirm != f"score-{args.split}":
            parser.error(f"{args.split} is sealed and scored once: --confirm score-{args.split}")
        if args.shard[1] > 40:
            parser.error("a sealed split has at most 40 shards, since a small one would show single designs")


def commit(where):
    p = subprocess.run(["git", "-c", "safe.directory=*", "-C", where, "rev-parse", "HEAD"], capture_output=True, text=True)
    return p.stdout.strip() or None


def stamp(args, track, designs):
    """What the shards of one run have in common, and which one this is."""
    return dict(track=track, shard=args.shard[0], shards=args.shard[1], designs=designs, only=args.only, every=args.every,
                offset=getattr(args, "offset", 0), half=getattr(args, "half", None), simulate=getattr(args, "simulate", 0), bench=commit(ROOT), tool=commit(TOOL),
                projects=sha(PROJECTS.read_text()))


def plan(env):
    """Check the inputs of the benchmark workflow, and name its shards and its cache."""
    n, split = int(env["SHARDS"]), env["SPLIT"]
    if not 1 <= n <= 40:
        raise SystemExit("take 1 to 40 shards")
    parser = argparse.ArgumentParser()
    parser.add_argument("--split")
    parser.add_argument("--simulate", type=int)
    arguments(parser)
    simulate = env["SIMULATE"] if env["TRACK"] == "translate" else "1"
    guard(parser, parser.parse_args(["--split", split, "--every", env["EVERY"], "--simulate", simulate, "--confirm", env["CONFIRM"]]))
    return dict(shards=json.dumps(list(range(1, n+1))), sealed="--sealed" if split in SEALED else "",
                key=f"rtl-{split}-{sha(PROJECTS.read_text() + (PROJECTS.parent/'corpus.py').read_text())[:20]}")


def suffix(shard):
    return "" if shard[1] == 1 else f"-{shard[0]}of{shard[1]}"


def rates(summary):
    """The summary with its shares, computed anew from the counts."""
    out = {k: v for k, v in summary.items() if k not in RATES}
    for name, (parts, whole) in RATES.items():
        if whole in out and all(k in out for k in parts):
            out[name] = round(sum(out[k] for k in parts)/out[whole], 4) if out[whole] else None
    return out


def add(a, b):
    if isinstance(a, dict):
        return {k: add(a[k], b[k]) if k in a and k in b else a.get(k, b.get(k)) for k in [*a, *(k for k in b if k not in a)]}
    return a + b


def merge(summaries):
    """The totals of a whole run. Seconds become the sum over machines."""
    fixed = lambda s: (s["split"], {k: v for k, v in s["run"].items() if k != "shard"})
    if any(fixed(s) != fixed(summaries[0]) for s in summaries):
        raise ValueError("the shards belong to different runs")
    run = summaries[0]["run"]
    if sorted(s["run"]["shard"] for s in summaries) != list(range(1, run["shards"]+1)):
        raise ValueError("a shard is missing or given twice")
    total = {}
    for s in summaries:
        total = add(total, {k: v for k, v in s.items() if k not in ("split", "run", *RATES)})
    if total["modules"] != run["designs"]:
        raise ValueError("the shards do not cover every design")
    return rates(dict(split=summaries[0]["split"], run=dict(run, shard=None), **total))


@contextmanager
def discretion(split):
    """Yield a print function. On a sealed split, and wherever others can read the output, nothing else of this process or its children
    is shown, temporary files disappear, and an error shows only its type."""
    if split not in SEALED and not os.environ.get("V2L_PUBLIC"):
        yield lambda *a: print(*a, flush=True)
        return
    sys.stdout.flush()
    sys.stderr.flush()
    saved, tmp, old = [os.dup(1), os.dup(2)], tempfile.tempdir, os.environ.get("TMPDIR")
    voice, null = os.fdopen(os.dup(1), "w"), os.open(os.devnull, os.O_WRONLY)
    failure = None
    try:
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as directory:
            os.dup2(null, 1)
            os.dup2(null, 2)
            os.environ["TMPDIR"] = tempfile.tempdir = directory
            yield lambda *a: print(*a, file=voice, flush=True)
    except Exception as e:
        failure = type(e).__name__
    finally:
        sys.stdout.flush()
        sys.stderr.flush()
        for fd, copy in zip((1, 2), saved):
            os.dup2(copy, fd)
            os.close(copy)
        os.close(null)
        voice.close()
        tempfile.tempdir = tmp
        os.environ.pop("TMPDIR") if old is None else os.environ.update(TMPDIR=old)
    if failure:
        raise SystemExit(f"stopped by {failure}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("parts", type=Path, nargs="?", help="folder with the output of all shards of one run")
    parser.add_argument("--out", type=Path, default=Path("build/bench"))
    parser.add_argument("--plan", action="store_true", help="for the workflow: check its inputs in the environment")
    args = parser.parse_args()
    if args.plan:
        return print(*(f"{k}={v}" for k, v in plan(os.environ).items()), sep="\n")
    if not args.parts:
        parser.error("name the folder of the shards")
    files = sorted(args.parts.rglob("*.json"))
    if not files:
        raise SystemExit("no totals found")
    try:
        summary = merge([json.loads(f.read_text()) for f in files])
    except ValueError as e:
        raise SystemExit(str(e))
    args.out.mkdir(parents=True, exist_ok=True)
    name = re.sub(r"-\d+of\d+$", "", files[0].stem)
    (args.out / f"{name}.json").write_text(json.dumps(summary, indent=1) + "\n")
    rows = sorted(args.parts.rglob("*.jsonl"))
    if rows and summary["split"] not in SEALED:
        (args.out / (re.sub(r"-\d+of\d+$", "", rows[0].stem) + ".jsonl")).write_text("".join(f.read_text() for f in rows))
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()

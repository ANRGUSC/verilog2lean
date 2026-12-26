"""Measure automatic proofs on accepted designs, with injected faults.

  python3 -m bench.proofs --root DIR --split development --every 10

A design counts as proved when Lean's kernel accepts at least one nontrivial
register invariant or RTL assertion. A design with proved transitions or output
facts but no invariant counts as "behaviour only", and one where only the reset
values are proved as "reset only".

Each fault changes one cell of the netlist. A fault is visible if some random
run after the same start shows a different output. It is caught when some proved
claim fails on the changed circuit: a run violates it, or its proof has a gap.
The catch rate counts visible faults, because no fact about the behaviour can
catch a fault that changes nothing. The rate over all faults is reported too."""
import argparse
from collections import Counter
import copy
import fcntl
import json
from multiprocessing import Pipe, Process
import os
from pathlib import Path
import random
import re
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, gettempdir
import time

from bench.corpus import RETIRED, SEALED, SPLITS, TOOL, half
from bench.shards import arguments, discretion, guard, rates, stamp, suffix

sys.path.insert(0, str(TOOL))
sys.setrecursionlimit(20000)
from bench.run import TIMEOUT  # noqa: E402
from verilog2lean.automatic import automatic  # noqa: E402
from verilog2lean.expr import Unsupported  # noqa: E402
from verilog2lean.frontend import Options  # noqa: E402
from verilog2lean.confirm import confirm  # noqa: E402
from verilog2lean.falsify import falsify, told  # noqa: E402
from verilog2lean.induct import Prover, broken, observable, refuted, transfer  # noqa: E402
from verilog2lean.interfaces import build  # noqa: E402
from verilog2lean import invariants as tool  # noqa: E402
from verilog2lean.invariants import Explorer, Findings, document, read  # noqa: E402
from verilog2lean.known import audit_names  # noqa: E402
from verilog2lean.lower import Circuit  # noqa: E402
from verilog2lean.refute import Limit  # noqa: E402
from verilog2lean.sweep import settled  # noqa: E402

FAULTS = 12
CHECKED = ("proved", "behaviour only", "reset only", "only failures")
LIMIT = 600         # Seconds for one design with all its faults.
AFTER = 120         # Of these, what the work after Lean may need.
MEMORY = 3500 << 10  # KiB for one design with its tools.
LARGE = 6000 << 10  # The same for assertion suites, which need longer proofs.
SWAP = {"$eq": "$ne", "$ne": "$eq", "$add": "$sub", "$sub": "$add", "$and": "$or", "$or": "$and",
        "$lt": "$le", "$le": "$lt", "$gt": "$ge", "$ge": "$gt", "$logic_and": "$logic_or", "$logic_or": "$logic_and"}


def fault(module, rng, inside=""):
    """One changed cell: an operator, a branch order, a constant bit or a reset."""
    m = copy.deepcopy(module)
    names = [n for n, c in m["cells"].items() if inside in n and
             (c["type"] in SWAP or c["type"] == "$mux" or "SRST" in c["connections"])]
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


def described(module, changed):
    """The changed cell in words: its type, its name with the place in the source, and the nets that it drives."""
    name = next(n for n, c in module["cells"].items() if c != changed["cells"][n])
    cell, new = module["cells"][name], changed["cells"][name]
    drives = {b for p in ("Y", "Q") for b in cell["connections"].get(p, ())}
    nets = [n for n, w in module["netnames"].items() if not w["hide_name"] and drives & set(w["bits"])]
    return " ".join([cell["type"], *([new["type"]] if new["type"] != cell["type"] else []), cell["attributes"].get("src", name), *nets[:3]])


def tree(pid):
    """A process and its descendants, with their resident memory in KiB."""
    out, todo = {}, [pid]
    while todo:
        p = todo.pop()
        try:
            status = Path(f"/proc/{p}/status").read_text()
            out[p] = int(next((l.split()[1] for l in status.splitlines() if l.startswith("VmRSS")), 0))
            todo += map(int, Path(f"/proc/{p}/task/{p}/children").read_text().split())
        except (OSError, ValueError):
            continue
    return out


def work(pipe, job):
    os.setpgid(0, 0)
    pipe.send(measure(job))


def supervise(jobs, workers):
    """Results of all jobs. Each has its own process group, a time limit and a memory limit,
    so one large design cannot take the others down. If all together need too much
    memory, the largest one starts again later, on its own."""
    todo, alone, running = list(jobs)[::-1], [], []
    def start(job):
        ours, theirs = Pipe(duplex=False)
        p = Process(target=work, args=(theirs, job))
        p.start()
        theirs.close()
        running.append((p, ours, job, time.time()))
    def stop(entry, members):
        for pid in members:
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass
        entry[0].join()
        running.remove(entry)
    while todo or running or alone:
        while todo and len(running) < workers:
            start(todo.pop())
        if alone and not running:
            start(alone.pop())
        time.sleep(.2)
        sizes = {}
        for entry in list(running):
            p, pipe, job, since = entry
            d, row = job[0], None
            try:
                if pipe.poll():
                    row = pipe.recv()
            except EOFError:
                row = dict(id=d["id"], file=d["file"], grade="crashed")
            members = tree(p.pid)
            if row is None and time.time()-since > (LIMIT if job[1] != "formal" else 4*LIMIT):
                row = dict(id=d["id"], file=d["file"], grade="time limit")
            if row is None and sum(members.values()) > (MEMORY if job[1] != "formal" else LARGE):
                row = dict(id=d["id"], file=d["file"], grade="memory limit")
            if row is not None:
                stop(entry, members)
                yield row
            else:
                sizes[id(entry)] = (sum(members.values()), entry, members)
        if len(sizes) > 1 and sum(s for s, _, _ in sizes.values()) > LARGE:
            _, entry, members = max(sizes.values(), key=lambda x: x[0])
            alone.append(entry[2])
            stop(entry, members)


def suite(d):
    """Whether the module has a section with its authors' own assertions."""
    text = Path(d["file"]).read_text(errors="ignore")
    return re.search(r"`ifdef\s+FORMAL\b", text) is not None


def counted(found):
    """How many facts of each kind there are."""
    b, reset = found.behaviour, found.reset
    return dict(invariants=(len(b.invariant) if b else 0) + len(found.exact), transitions=sum(f.step for f in b.relations) if b else 0,
                samples=sum(not f.step for f in b.relations) if b else 0, queues=len(b.queues) if b else 0,
                assertions=len(found.assertions()), open_assertions=len(found.open),
                failures=len(found.failures), checked_failures=sum(proof is not None for _, proof in found.failures),
                reset_registers=len(reset["values"]) if reset else 0)


def measure(job):
    d, track = job
    mutate = track == "faults"
    started, row = time.time(), dict(id=d["id"], file=d["file"])
    # By a common convention the module name selects assumptions on its inputs.
    defines = ["FORMAL", d["top"].upper()] if track == "formal" else []
    options, checker = Options(incdirs=tuple(d["incdirs"])), None
    try:
        if track == "rules":
            with TemporaryDirectory() as directory:
                c, meta, checker = build(d["files"], d["top"], {}, [], Path(directory)/"rules.sv", options, TIMEOUT)
            row.update(interfaces=sorted({kind for kind, _, _ in checker.found}), rules_written=sum(r.design for r in checker.rules))
            if c is None:
                return dict(row, grade="no rule")
        else:
            c, meta = automatic(d["files"], d["top"], {}, defines, options=options, timeout=TIMEOUT)
    except (Unsupported, subprocess.TimeoutExpired, ValueError, KeyError, RecursionError):
        return dict(row, grade="not translated")
    if track == "formal" and not any(x["flavor"] == "assert" for x in c.info["checks"]):
        return dict(row, grade="no assertion")
    if not c.info["registers"]:
        return dict(row, grade="combinational")
    found = Findings(c, seconds=120 if track == "formal" else 60, exact=12 if mutate else 0)
    row.update(gates=len(c.info["gates"]), registers=len(c.info["registers"]), **counted(found), search=round(time.time()-started, 1),
               proof_hints={k: v.work if hasattr(v, "work") else v[3] for k, v in found.proofs.items()})
    if found.trouble:
        row["trouble"] = found.trouble
    if not found:
        return dict(row, grade="nothing found")
    text, expected, claims = document(found)
    row["claims"] = [x["fact"] for x in claims]
    with TemporaryDirectory() as directory:
        path, whole = Path(directory)/"Proof.lean", True
        path.write_text(text)
        env = dict(os.environ, LEAN_PATH=str(TOOL/".lake/build/lib/lean"), LEAN_NUM_THREADS="1")
        try:
            # Long proofs need much memory, so those of the suites run one at a time.
            with open(Path(gettempdir())/"verilog2lean-bench.lock", "w") as lock:
                if track == "formal":
                    fcntl.flock(lock, fcntl.LOCK_EX)
                seconds = 200 if mutate else 900
                if hasattr(tool, "verify"):     # This tool keeps what Lean has finished when the time is up.
                    room = seconds if track == "formal" else min(seconds, max(30, LIMIT-AFTER-(time.time()-started)))
                    names, _, whole, log = tool.verify(path, text, expected, env, room)
                    p = subprocess.CompletedProcess([], 0 if names else 1, log, "")
                else:
                    p = subprocess.run(["lean", "-DwarningAsError=true", "-s", "64000", str(path)], env=env,
                                       capture_output=True, text=True, timeout=seconds)
        except subprocess.TimeoutExpired:
            return dict(row, grade="Lean timeout")
    if not whole and not p.returncode:
        claims = found.keep(names, claims)
        row.update(counted(found), claims=[x["fact"] for x in claims], cut=True)
        expected = audit_names(p.stdout)[0]
        if not claims:
            return dict(row, grade="Lean timeout")
    reset, b = found.reset, found.behaviour
    names, extra = audit_names(p.stdout)
    if p.returncode < 0 or "memory" in p.stdout[-400:] + p.stderr[-400:]:
        return dict(row, grade="Lean out of resources")
    if p.returncode or extra or sorted(names) != sorted(expected):
        # A claim that the kernel evaluates to false would mean a wrong search.
        false = "evaluated" in p.stdout and "false" in p.stdout
        return dict(row, grade="claim false in Lean" if false else "other Lean error", detail=p.stdout[:600])
    row["grade"] = "proved" if row["invariants"] or row["assertions"] else "behaviour only" if b else "reset only" if reset else "only failures"
    if mutate:
        row.update(inject(d["id"], c, found))
    if checker:
        proved, failed = set(found.assertions()), {r.name for r, _ in found.failures}
        checked = {r.name for r, proof in found.failures if proof is not None}
        # An older tool loses the names of rules that went through sv2v, and reports them as open.
        rules = [(getattr(r, "check", f"assert:{r.name}"), r.standard) for r in checker.rules if r.design]
        row.update(rules=len(rules), rules_proved=sum(n in proved for n, _ in rules), rules_failed=sum(n in failed for n, _ in rules),
                   rules_checked=sum(n in checked for n, _ in rules),
                   standard=sum(s for _, s in rules), standard_proved=sum(s and n in proved for n, s in rules),
                   standard_failed=sum(s and n in failed for n, s in rules), failed=sorted(failed),
                   **confirmations(d, c, found, checker), **violate(d["id"], c, proved))
    return dict(row, seconds=round(time.time()-started, 1))


def caught(c, found, bad):
    """Whether a proved claim fails on the changed circuit."""
    explorer, reset = found.explorer, found.reset
    if found.behaviour:
        moved = transfer(found.behaviour, bad.c)
        try:
            if moved and (refuted(moved) or broken(moved)):
                return True
        except Limit:
            pass
    ids = {r["name"]: i for i, r in bad.reg.items()}
    names = {i: x["name"] for i, x in explorer.reg.items()}
    if reset and all(i in bad.inputs for i, _ in reset["start"]):
        new = settled(bad.c, reset["start"], bad.next)[0]
        if any(ids.get(names[i]) is not None and new.get(ids[names[i]]) != v for i, v in reset["values"].items()):
            return True
    for r in found.exact:
        group = [ids.get(names[i]) for i in r["group"]]
        if None in group or (r["kind"] == "start" and any(i not in bad.inputs for i, _ in r["start"])):
            continue
        if bad.holds(group, r["values"], r["kind"], r["start"]) is False:
            return True
    return False


def inject(seed, c, found):
    rng, counts, missed = random.Random(seed), Counter(), []
    begin = (found.behaviour.start, found.behaviour.initial) if found.behaviour else \
        (found.reset["start"] if found.reset else (), None)
    for _ in range(FAULTS):
        m = fault(c.module, rng)
        if m is None:
            break
        try:
            changed = Circuit(m, True, events=c.events, ports_only=c.ports_only, features=c.features).build()
        except (Unsupported, KeyError):
            continue
        counts["faults"] += 1
        hit, seen = caught(c, found, Explorer(changed)), observable(c, changed, *begin)
        counts["caught"] += hit
        counts["visible"] += seen
        counts["visible_caught"] += hit and seen
        if seen and not hit:
            missed.append(described(c.module, m))
    return dict(faults=counts["faults"], caught=counts["caught"], visible=counts["visible"],
                visible_caught=counts["visible_caught"], missed=missed)


def confirmations(d, c, found, checker):
    """Failures that Icarus Verilog shows on the source, and failures that read inputs without any rule."""
    counts = Counter()
    with TemporaryDirectory() as directory:
        rules = Path(directory)/"rules.sv"      # The name that the messages of the run carry.
        rules.write_text(checker.source())
        for run, proof in found.failures:
            says = confirm(c.info, [*d["files"], str(rules)], f"{d['top']}_rules", {}, [], d["incdirs"], told(found.searcher.sim, run))["status"]
            counts["simulated"] += says in ("confirmed", "not confirmed")
            counts["confirmed"] += says == "confirmed"
            counts["unruled"] += bool(checker.unruled(read(c, proof)))
    return dict(simulated=counts["simulated"], confirmed=counts["confirmed"], unruled=counts["unruled"])


def violate(seed, c, proved):
    """How many faults inside the design make a proved rule fail on some run."""
    rng, counts = random.Random(seed), Counter()
    begin = [s for s in Explorer(c).starts][:1]
    for _ in range(FAULTS if proved else 0):
        m = fault(c.module, rng, "dut")
        if m is None:
            break
        try:
            changed = Circuit(m, True, events=c.events, ports_only=c.ports_only, features=c.features).build()
            counts["faults"] += 1
            _, runs, _ = falsify(changed, Prover(changed), Explorer(changed).starts, proved, 6, certify=False)
        except (Unsupported, KeyError, Limit):
            continue
        seen = observable(c, changed, begin[0] if begin else (), None)
        counts["caught"] += bool(runs)
        counts["visible"] += seen
        counts["visible_caught"] += bool(runs) and seen
    return dict(faults=counts["faults"], caught=counts["caught"], visible=counts["visible"], visible_caught=counts["visible_caught"])


def totals(rows, track):
    sequential = [r for r in rows if r["grade"] not in ("not translated", "combinational", "no assertion", "no rule")]
    for r in sequential:
        for k in ("invariants", "transitions", "samples", "queues", "assertions", "open_assertions", "failures", "checked_failures", "reset_registers"):
            r.setdefault(k, 0)
    summary = dict(modules=len(rows), grades=dict(Counter(r["grade"] for r in rows)),
                   sequential=len(sequential), proved=sum(r["grade"] == "proved" for r in sequential),
                   behaviour=sum(r["grade"] in ("proved", "behaviour only") for r in sequential),
                   invariants=sum(r["invariants"] for r in sequential if r["grade"] == "proved"),
                   transitions=sum(r["transitions"] for r in sequential if r["grade"] in ("proved", "behaviour only")),
                   sample_facts=sum(r["samples"] for r in sequential if r["grade"] in ("proved", "behaviour only")),
                   queues=sum(r["queues"] for r in sequential if r["grade"] == "proved"),
                   queue_designs=sum(r["queues"] > 0 for r in sequential if r["grade"] == "proved"),
                   reset_theorems=sum(r["reset_registers"] > 0 for r in sequential if r["grade"] in ("proved", "behaviour only", "reset only")),
                   assertions=sum(r["assertions"] for r in sequential if r["grade"] == "proved"),
                   open_assertions=sum(r["open_assertions"] for r in sequential if r["grade"] == "proved"),
                   false_assertions=sum(r["checked_failures"] for r in sequential if r["grade"] in CHECKED),
                   false_unchecked=sum(r["failures"] - r["checked_failures"]*(r["grade"] in CHECKED) for r in sequential),
                   all_assertions=sum(r["assertions"] + r["open_assertions"] + r["failures"] for r in sequential),
                   cut_short=sum(r.get("cut", False) for r in sequential),
                   complete=sum(r["grade"] == "proved" and r["assertions"] > 0 and not r["open_assertions"] for r in sequential),
                   **{k: sum(r.get(k, 0) for r in rows) for k in ("faults", "caught", "visible", "visible_caught")})
    if track == "rules":
        summary.update({k: sum(r.get(k, 0) for r in rows) for k in ("rules_written", "rules", "rules_proved", "rules_failed", "rules_checked", "standard", "standard_proved", "standard_failed", "simulated", "confirmed", "unruled")},
                       recognized=sum(bool(r.get("interfaces")) for r in rows), checked_designs=sum(r["grade"] in CHECKED for r in sequential),
                       designs_with_a_failure=sum(r.get("rules_failed", 0) > 0 for r in rows),
                       interfaces=dict(Counter(k for r in rows for k in r.get("interfaces", ()))))
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--split", choices=[*SPLITS, "retired"], required=True)
    parser.add_argument("--half", choices=["tune", "check"], help="this half of the retired sets. The check half gives totals only")
    parser.add_argument("--corpus", type=Path, default=Path("build/bench/corpus.json"))
    parser.add_argument("--formal", action="store_true",
                        help="only modules with a FORMAL section: prove the authors' assertions, without faults")
    parser.add_argument("--rules", action="store_true",
                        help="check the rules of recognized interfaces, with faults that break them")
    arguments(parser)
    parser.add_argument("--offset", type=int, default=0, help="first module to take with --every")
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    guard(parser, args)
    if (args.split == "retired") != (args.half is not None):
        parser.error("name a half of the retired sets")
    sealed = args.split in SEALED or args.half == "check"
    splits = RETIRED if args.half else (args.split,)
    designs = [d for d in json.loads(args.corpus.read_text()) if d["split"] in splits and (args.half is None or args.half == half(d))][args.offset::args.every]
    if args.only:
        designs = [d for d in designs if re.search(args.only, d["id"])]
    out = args.corpus.parent.resolve()
    os.chdir(args.root)
    track = "formal" if args.formal else "rules" if args.rules else "faults"
    name = {"faults": "proofs"}.get(track, track)
    rows, detail = [], out/f"{name}{suffix(args.shard)}.jsonl"
    with discretion(args.split) as say:
        if args.formal:
            designs = [d for d in designs if suite(d)]
        run = stamp(args, name, len(designs))
        designs = designs[args.shard[0]-1::args.shard[1]]
        if not sealed:
            detail.write_text("")
        for row in supervise([(d, track) for d in designs], args.workers):
            rows.append(row)
            if not sealed:
                with detail.open("a") as f:
                    f.write(json.dumps(row) + "\n")
        summary = rates(dict(split=args.split, run=run, **totals(rows, track)))
        (out/f"{args.split}-{name}{suffix(args.shard)}.json").write_text(json.dumps(summary, indent=1) + "\n")
        say(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()

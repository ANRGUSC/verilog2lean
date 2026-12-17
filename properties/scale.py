"""Measure inferred register-bank properties across a fixed width sweep (Linux)."""
import argparse
import json
import math
import os
from pathlib import Path
import platform
import re
from statistics import median
import subprocess
import sys
import time

from verilog2lean.frontend import digest
from verilog2lean.prove import contract_object

SOURCE = Path("properties/bank.sv")
WIDTHS = (8, 16, 32, 64, 128, 256)
LABELS = ["reset_q", "hold_q", "capture_q"]
THEOREMS = ["compiled_trace", "always_1", "canEnable_1", "always_2", "canEnable_2",
            "always_3", "canEnable_3"]


def schedule(trials):
    if trials < 1:
        raise ValueError("trials must be positive")
    # Williams design. A row and its reverse are adjacent so even short
    # runs of two or four trials give every width the same mean position.
    return [[WIDTHS[(offset + (0, 3, 1, 4, 2, 5)[t % 6]) % 6]
             for offset in (0, 1, 5, 2, 4, 3)] for t in range(trials)]


def expected_sva(width):
    # Independent of the inference code. Reject changes to guards, timing,
    # history operators and reset values even if the new assertions prove.
    return (f"reset_q: assert property (@(posedge clk) rst_n == 1'd0 |=> q == {width}'d0);\n"
            "hold_q: assert property (@(posedge clk) rst_n == 1'd1 && load == 1'd0 |=> $stable(q));\n"
            "capture_q: assert property (@(posedge clk) rst_n == 1'd1 && load == 1'd1 |=> q == $past(d));\n")


def validate(width, source_hash, report, sat):
    """Require all six Lean obligations, trace agreement and all six SAT answers."""
    meta = report["frontend"]
    if (meta["top"] != "bank" or meta["parameters"] != {"W": width}
            or meta["sources"] != [{"path": str(SOURCE), "sha256": source_hash}]
            or sat["top"] != "bank" or sat["yosys"] != meta["creator"]):
        raise ValueError("source, width, top or tool mismatch")
    if (report["status"] != "checked" or report["language"] != "inferred"
            or report["discovery_skips"] != [] or report["lean_exit"] != 0
            or report["audit_pass"] is not True or report["unexpected_axioms"] != []
            or [a["label"] for a in report["assertions"]] != LABELS
            or report["expected"] != THEOREMS or report["audited"] != THEOREMS
            or report["normalized_sha256"] != digest(expected_sva(width).encode())):
        raise ValueError("missing or changed inferred properties, proofs or guard witnesses")
    if (sat["status"] != "checked" or len(sat["results"]) != 3
            or any(r["rule"] != i or r["holds"] is not True or r["enabled"] is not True
                   for i, r in enumerate(sat["results"], 1))):
        raise ValueError("missing, disabled or failed SAT check")
    hashes = {"source": source_hash, "netlist": meta["netlist_sha256"],
              "model": report["model_sha256"], "proof": report["proof_sha256"],
              "sva": report["normalized_sha256"], "english": report["english_sha256"],
              "observer": sat["observer_sha256"]}
    if (not all(re.fullmatch("[0-9a-f]{64}", h) for h in hashes.values())
            or sat["netlist_sha256"] != hashes["netlist"]
            or sat["proof_sha256"] != hashes["proof"]
            or sat["normalized_sha256"] != hashes["sva"]
            or sat["lean_seconds"] != report["seconds"]
            or sat["lean_peak_child_rss_kib"] != report["peak_child_rss_kib"]):
        raise ValueError("unmatched SAT and Lean evidence")
    return hashes


def run_pair(directory, width, source_hash, timeout):
    directory.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")

    def timed(args):
        start = time.monotonic()
        result = subprocess.run([sys.executable, "-m", *args, "--timeout", str(timeout)],
                                env=env, check=True, stdout=subprocess.PIPE, text=True)
        return time.monotonic() - start, result.stdout

    lean_wall, _ = timed(["properties.check", str(SOURCE), "--top", "bank", "-P", f"W={width}",
                          "--out", str(directory)])
    sat_wall, raw = timed(["properties.sat_compare", str(directory)])
    (directory / "sat.json").write_text(raw)
    sat = json.loads(raw, object_pairs_hook=contract_object)
    report = json.loads((directory / "report.json").read_text(), object_pairs_hook=contract_object)
    hashes = validate(width, source_hash, report, sat)
    return dict(width=width, sha256=hashes, yosys=sat["yosys"],
                proof_bytes=(directory / "Check.lean").stat().st_size,
                lean_seconds=sat["lean_seconds"], sat_seconds=sat["sat_seconds"],
                sat_setup_seconds=sat["sat_setup_seconds"],
                lean_process_seconds=lean_wall, sat_process_seconds=sat_wall,
                lean_peak_child_rss_kib=sat["lean_peak_child_rss_kib"],
                sat_peak_child_rss_kib=sat["sat_peak_child_rss_kib"])


def stats(values):
    if not values or any(type(x) not in (float, int) or not math.isfinite(x) or x <= 0
                         for x in values):
        raise ValueError("missing or invalid measurement")
    center = median(values)
    return {"median": center, "mad": median(abs(x - center) for x in values), "max": max(values)}


def summarize(trials, rows):
    if [(t, w) for t, order in enumerate(schedule(trials), 1) for w in order] != [
            (r["trial"], r["width"]) for r in rows]:
        raise ValueError("incomplete or reordered width sweep")
    if len({r["yosys"] for r in rows}) != 1:
        raise ValueError("Yosys version changed")
    metrics = ("lean_seconds", "sat_seconds", "sat_setup_seconds", "lean_process_seconds",
               "sat_process_seconds", "lean_peak_child_rss_kib", "sat_peak_child_rss_kib")
    summary = []
    for width in WIDTHS:
        series = [r for r in rows if r["width"] == width]
        first = series[0]
        if any(r["sha256"] != first["sha256"] or r["proof_bytes"] != first["proof_bytes"]
               for r in series):
            raise ValueError(f"artifact drift at W={width}")
        summary.append(dict(width=width, trials=len(series), proof_bytes=first["proof_bytes"],
                            metrics={k: stats([r[k] for r in series]) for k in metrics}))
    return summary


def markdown(summary):
    n = summary[0]["trials"]
    repeats = "One trial" if n == 1 else f"{n} trials"
    lines = ["# Register-bank width sweep", "",
             f"{repeats} per width. Every pair checked reset, hold and capture, "
             "all three guards and compiled trace agreement in Lean. Yosys SAT checked "
             "the same three implications and guard satisfiability.", "",
             "Times are median seconds with raw MAD in parentheses, measured inside "
             "each fresh process. RSS is the largest child peak in KiB across trials.", "",
             "| Width | Lean seconds | SAT seconds | Lean RSS | SAT RSS | Lean source bytes |",
             "| ---: | ---: | ---: | ---: | ---: | ---: |"]
    if n % 6:
        lines[2:2] = ["This is a partial block. Position and predecessor balance require "
                      "a multiple of six trials.", ""]
    for row in summary:
        metrics = row["metrics"]
        values = [str(row["width"])]
        for key in ("lean_seconds", "sat_seconds"):
            s = metrics[key]
            values.append(f"{s['median']:.4f} ({s['mad']:.4f})")
        for key in ("lean_peak_child_rss_kib", "sat_peak_child_rss_kib"):
            values.append(str(metrics[key]["max"]))
        values.append(str(row["proof_bytes"]))
        lines.append("| " + " | ".join(values) + " |")
    return "\n".join(lines) + "\n"


def experiment(out, trials, timeout):
    plan = schedule(trials)
    if timeout <= 0 or sys.platform != "linux":
        raise ValueError("requires a positive timeout and Linux child RSS accounting")
    # Require a fresh destination to prevent reusing any previous measurement.
    out.mkdir(parents=True)
    data = dict(status="incomplete", schedule=plan, trials=trials, balanced=trials % 6 == 0,
                labels=LABELS, required_audits=THEOREMS, tokens=None, lean_threads=1, timeout=timeout,
                python=platform.python_version(), platform=platform.platform(), rows=[])

    def save():
        tmp = out / "report.tmp"
        tmp.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
        tmp.replace(out / "report.json")

    save()
    data["lean"] = subprocess.check_output(["lean", "--version"], text=True).strip()
    source_hash = digest(SOURCE.read_bytes())
    for t, order in enumerate(plan, 1):
        for width in order:
            case = f"trial-{t}/w{width}"
            print(f"Trial {t}/{trials}, W={width}", flush=True)
            row = run_pair(out / case, width, source_hash, timeout)
            data["rows"].append(dict(trial=t, directory=case, **row))
            save()
    summary = summarize(trials, data["rows"])
    text = markdown(summary)
    (out / "summary.md").write_text(text)
    checked = len(data["rows"]) * len(LABELS)
    data.update(summary=summary, status="checked", coverage={
        "distinct_width_property_pairs": len(summary) * len(LABELS),
        "expected_per_check_kind": trials * len(WIDTHS) * len(LABELS),
        "lean_assertions": checked, "lean_guard_witnesses": checked,
        "sat_implications": checked, "sat_enabled_guards": checked,
        "compiled_trace_agreements": len(data["rows"])})
    save()
    print(text)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=Path("build/sampled/scale"),
                     help="new output directory (must not exist)")
    cli.add_argument("--trials", type=int, default=6, help="full sweeps of the six widths")
    cli.add_argument("--timeout", type=int, default=180, help="seconds per Lean and SAT subprocess")
    args = cli.parse_args()
    try:
        experiment(args.out, args.trials, args.timeout)
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as exc:
        cli.exit(1, f"Scaling run failed: {exc}\n")

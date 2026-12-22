"""Prove netlist validator success and four-state agreement on all known traces."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

from .expr import Unsupported
from .frontend import digest
from .replay import rebuild


def reconstruct(model):
    return rebuild(model)


def certificate(c):
    rows = c.info["inputs"] + c.info["choices"] + c.info["events"]
    ports = ", ".join(f"({r['width']}, {r['id']})" for r in rows)
    return "import Verilog2Lean.Certificate\nimport Verilog2Lean.Logic\n" + c.emit() + f"""
namespace Generated
open Verilog2Lean.Logic
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem port_valid : design.valid [{ports}] = true := by
  rw [← Certificate.equivalent]
  decide +kernel

theorem known_trace (s : Env) (u : Nat → Env) (k : Nat) :
    stateAt design (liftEnv s) (liftEnv ∘ u) k = liftEnv (design.compiledStateAt s u k) ∧
    (tick design (stateAt design (liftEnv s) (liftEnv ∘ u) k) (liftEnv (u k))).2 =
      liftEnv (design.compiledObserve (design.compiledStateAt s u k) (u k)) :=
  trace_known design port_valid s u k

#print axioms port_valid
#print axioms known_trace
end Generated
"""


def audit_names(log):
    """Audited theorem names and any dependency outside the standard three."""
    matches = re.findall(r"^'Generated\.(\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$",
                         log, re.MULTILINE)
    deps = {a.strip() for _, axioms in matches for a in axioms.split(",") if a.strip()}
    return [name for name, _ in matches], sorted(deps - {"propext", "Classical.choice", "Quot.sound"})


def audit(log):
    names, extra = audit_names(log)
    return sorted(names) == ["compiled_trace", "known_trace", "port_valid"], extra


def check(model, dest, timeout=180):
    if model.suffix != ".lean" or dest.suffix != ".lean" or model.resolve() == dest.resolve():
        raise Unsupported("choose separate .lean model and certificate paths")
    dest.parent.mkdir(parents=True, exist_ok=True)
    report = dest.with_suffix(".json")
    log = dest.with_suffix(".log")
    start = time.monotonic()
    result = dict(status="unresolved", tokens=None)
    report.write_text(json.dumps(result) + "\n")
    try:
        c, meta = reconstruct(model)
        code = certificate(c)
        dest.write_text(code)
        result.update(proof_sha256=digest(code.encode()), model_sha256=meta["lean_sha256"],
                      netlist_sha256=meta["netlist_sha256"])
        env = dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute()))
        p = subprocess.run(["lean", "-DwarningAsError=true", "-s", "64000", str(dest)], env=env,
                           text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        result["lean_exit"] = p.returncode
        log.write_text(p.stdout)
        complete, extra = audit(p.stdout)
        result["unexpected_axioms"] = extra
        if p.returncode or not complete or extra:
            raise Unsupported(f"unresolved obligations (Lean exit {p.returncode}), see {log}")
        result["status"] = "checked"
    finally:
        result["peak_child_rss_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        result["seconds"] = time.monotonic() - start
        report.write_text(json.dumps(result, indent=2) + "\n")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=180)
    args = parser.parse_args()
    try:
        print(json.dumps(check(args.model, args.out, args.timeout), indent=2))
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as e:
        parser.exit(1, f"Known-trace certificate failed: {e}\n")


if __name__ == "__main__":
    main()

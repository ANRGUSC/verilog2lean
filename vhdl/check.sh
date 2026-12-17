#!/usr/bin/env bash
# Each job has a new directory. A previous certificate cannot satisfy a new run.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lake build Verilog2Lean.Validate Verilog2Lean.Certificate Verilog2Lean.Logic Verilog2Lean.Register
mkdir -p vhdl/build
run=$(mktemp -d vhdl/build/check.XXXXXXXX)
python3 -m unittest vhdl.test_frontend -v
python3 -m vhdl.differential
for design in combine pipeadder accumulator; do
  python3 -m vhdl "vhdl/examples/$design.vhd" --top "$design" --mode canonical --out "$run/$design"
done
for width in 4 17 32; do
  python3 -m vhdl vhdl/examples/addword.vhd vhdl/examples/word_sum.vhd --top word_sum \
    --mode synthesis -g width="$width" --contract vhdl/examples/word_sum.json --out "$run/sum$width"
done

# Independent mutation controls. The first keeps the proposed tree and circuit
# unchanged. The others change the data operation or misroute the synchronous reset.
python3 - "$run" <<'PY'
from pathlib import Path
import json
import os
import subprocess
import sys

run = Path(sys.argv[1])
model = json.loads((run / "accumulator" / "Model.json").read_text())
mux = {p["name"]: f".mux (.input {p['id']} : Expr 1)" for p in model["inputs"]}
for design, name, old, new, goal in [
    ("pipeadder", "Text", "y <= (a + b);", "y <= (a - b);", "source_exact"),
    ("pipeadder", "Net", ".bin .add (.input", ".bin .sub (.input", "source_trace"),
    ("accumulator", "Reset", mux["rst"], mux["en"], "source_step"),
]:
    base = (run / design / "Certificate.lean").read_text()
    if base.count(old) != 1:
        raise SystemExit(f"{name} mutation site did not match exactly")
    code = base.replace(old, new)
    mutated = run / (name + ".lean")
    mutated.write_text(code)
    p = subprocess.run(["lean", "-DwarningAsError=true", "-s", "64000", str(mutated)],
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       env=dict(os.environ, LEAN_PATH=str(Path(".lake/build/lib/lean").absolute())),
                       timeout=180)
    mutated.with_suffix(".log").write_text(p.stdout)
    lines = code.splitlines()
    start = next(i for i, l in enumerate(lines, 1) if l.startswith("theorem " + goal + " "))
    end = next(i for i, l in enumerate(lines, 1) if i > start and not l)
    if p.returncode == 0 or not any(f"{mutated.name}:{i}:" in p.stdout for i in range(start, end)):
        raise SystemExit(f"{name} control must fail inside {goal}, see {mutated.with_suffix('.log')}")
    print(f"Rejected {name} mutation in {goal}")
PY
echo "VHDL test reports: $run"

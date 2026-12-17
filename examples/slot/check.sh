#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Verilog2Lean.Validate Verilog2Lean.Temporal
python3 -m verilog2lean solvers/slot.sv --top slot --out build/Slot.lean
python3 - <<'PY'
import json
from pathlib import Path

manifest = json.loads(Path("build/Slot.json").read_text())
for group, ports in {
    "inputs": [(1,"clk"),(2,"reset"),(3,"send"),(4,"data"),(5,"take")],
    "registers": [(6,"payload"),(7,"valid")],
    "outputs": [(11,"ready"),(12,"valid"),(13,"payload")],
}.items():
    actual = sorted((p["id"],p["name"],p["width"]) for p in manifest[group])
    if actual != [(i, name, 1) for i, name in ports]:
        raise SystemExit(f"slot interface mismatch for {group}: {actual!r}")
if manifest["choices"] or manifest["clock"] != {"name":"clk","edge":"rising"}:
    raise SystemExit("unexpected nondeterminism or clock")
PY
{
    echo 'import Verilog2Lean.Temporal'
    cat build/Slot.lean examples/slot/Proof.lean.txt
} > build/SlotChecked.lean
lake env lean -DwarningAsError=true build/SlotChecked.lean

#!/usr/bin/env bash
# Contracts of all blocks, five flat systems with exchanged blocks, and blocks that break their contract.
set -euo pipefail
cd "$(dirname "$0")/../.."
here=examples/compose out=build/compose
lake build
system() {
    python3 -m verilog2lean.compose $here/blocks.sv $here/systems.sv $here/views.sv --folder $out \
        --function scale_wires=scale_function --function scale_steps=scale_function "$@"
}
system --top pipeline
system --top pipeline -P FIFO=1 --name PipelineFifo
system --top pipeline -P FIFO=1 -P SCALE=1 -P SLOT=1 --name PipelineSwapped
system --top funnel
system --top funnel -P MERGE=1 --name FunnelSwapped
cp $here/Swap.lean $out/Swap.lean
python3 - <<'PY'
from pathlib import Path
from verilog2lean.contract import compile_lean
names = "scale first second third fourth fifth safe live".split()
compile_lean(Path("build/compose/Swap.lean"), [f"Swap.{n}" for n in names])
print(f"Swap: {len(names)} theorems checked")
PY
broken() {
    if text=$(python3 -m verilog2lean.contract $here/broken.sv --top "$1" --seconds 10 --out "$out/$2.lean" 2>&1); then
        echo "a broken block passed: $1" >&2; exit 1
    fi
    echo "$text"
    grep -q "$3" <<< "$text" || { echo "unexpected outcome for $1" >&2; exit 1; }
}
checked="Lean checked the run.*Icarus Verilog on the source: confirmed"
broken fifo_loses FifoLoses "$checked"
broken slot_hurries SlotHurries "$checked"
broken merge_forgets MergeForgets "$checked"
broken merge_unfair MergeUnfair "no contract proved, and no run found"

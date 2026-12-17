#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Verilog2Lean.Logic Verilog2Lean.Certificate
export LEAN_PATH=".lake/build/lib/lean:source"
for m in Nonblocking Reader KnownTrace; do
  lean -DwarningAsError=true -R source -o "source/$m.olean" "source/$m.lean"
done

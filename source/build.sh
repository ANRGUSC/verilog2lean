#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Verilog2Lean.Netlist
export LEAN_PATH=".lake/build/lib/lean:source"
for m in Nonblocking Reader; do
  lean -DwarningAsError=true -R source -o "source/$m.olean" "source/$m.lean"
done

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lake build
lake env lean -DwarningAsError=true tests/Audit.lean
lake env lean -DwarningAsError=true tests/Compiler.lean
lake env lean -DwarningAsError=true tests/Compose.lean
python3 -m unittest discover -s tests -v
python3 -m unittest differential.test_runner
python3 -m verilog2lean examples/packing.sv --top packing --nondet --check --out build/Packing.lean
python3 -m verilog2lean examples/domains.sv --events --top domains --check --out build/Domains.lean
python3 -m verilog2lean.registers build/Domains.lean --out build/Edges.lean
python3 -m verilog2lean.known build/Domains.lean --out build/DomainsKnown.lean
python3 -m verilog2lean examples/counter.sv --top counter --out build/Counter.lean
python3 -m verilog2lean.registers build/Counter.lean --out build/CountBank.lean
python3 -m verilog2lean.known build/Counter.lean --out build/CounterKnown.lean
python3 -m verilog2lean.prove build/Counter.lean --out build/CountProof.lean
bash examples/slot/check.sh
bash examples/compose/check.sh
python3 differential/run.py --report build/differential.json
python3 differential/hardware.py
python3 -m differential.independent
if command -v verilator >/dev/null; then
  python3 -m differential.fuzz --count 40 --batch 10 --workers 2 --report build/fuzz-short.json
else
  echo "Verilator is not installed: random programs are not compared"
fi
python3 -m verilog2lean examples/arbiter.sv --top arbiter --auto --check --out build/Arbiter.lean
python3 -m verilog2lean.invariants build/Arbiter.lean --out build/ArbiterProof.lean

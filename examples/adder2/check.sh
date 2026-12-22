#!/usr/bin/env bash
set -euo pipefail
d=examples/adder2
lake build
lake env lean "$d/Adder.lean"
python3 -m verilog2lean "$d/wrap.sv" --top wrap --out build/Wrap.lean
python3 -m verilog2lean.prove build/Wrap.lean --contract "$d/wrap.json" --out build/WrapProof.lean
python3 -m verilog2lean "$d/full.sv" --top full --out build/Full.lean
python3 "$d/full.py" > build/FullProof.lean
lake env lean -DwarningAsError=true build/FullProof.lean

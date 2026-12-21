#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rv=$(realpath "${1:?RV2Lean checkout}")
rtl=$(realpath "${2:?PicoRV32 source}")
mkdir "${3:?new proof directory}"
cd "$3"
unset LEAN_PATH PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1
lean --version
yosys -V
python3 "$here/harness.py" "$rv/artifacts/c_bigger.elf" "$rtl"
(cd "$rv" && lake build Generated.CBigger)
yosys -ql export.log "$here/export.ys"
python3 "$here/generate.py"
python3 "$here/audit.py"
cp "$here"/{Max,Base,Compare,Replay,Check}.lean .
export LEAN_PATH="$PWD:$rv/.lake/build/lib/lean"
ulimit -s 262144
{
    for mod in Max Base Compare Replay; do
        lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
    lean -j1 -s131072 -DwarningAsError=true Check.lean
} | tee proof.log
python3 - <<'PY'
from pathlib import Path
import re
expected = set("""
PicoMax.boot PicoMax.store_spec PicoMax.rom PicoMax.unsigned_max PicoMax.retirement_path
KernelAIG.checkedList KernelAIG.observed_any KernelAIG.R_eq KernelAIG.observed Replay.execution
""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in Path("proof.log").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if m and set(m[2].split(", ")) <= allowed:
        expected.discard(m[1])
if expected:
    raise SystemExit(f"Missing or unexpected axiom report for {sorted(expected)}")
print("PASS: Replay.execution and all nine supporting axiom reports checked")
PY

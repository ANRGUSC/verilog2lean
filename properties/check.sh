#!/usr/bin/env bash
# Run the suite from any working directory.
set -eu -o pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lake build Verilog2Lean.Validate
python3 -m unittest -v properties.test_check properties.test_english
out=build/sampled
python3 -m properties.check properties/bank.sv --top bank --contract properties/bank.sva --out "$out/bank"
python3 -m properties.check properties/bank.sv --top bank --english properties/bank.english --out "$out/english"
cmp "$out/bank/Check.lean" "$out/english/Check.lean"
cmp "$out/bank/normalized.sva" "$out/english/normalized.sva"
cmp properties/bank.english "$out/bank/normalized.english"
python3 -m properties.check properties/bank.sv --top bank -P W=32 --out "$out/wide"
python3 -m properties.check properties/priority.sv --top priority_bank --out "$out/priority"
python3 -m properties.check examples/counter.sv --top counter --out "$out/counter"
if python3 -m properties.check properties/bank.sv --top bank --contract properties/incorrect.sva --out "$out/negative"; then
    echo "A false capture assertion was accepted" >&2
    exit 1
fi
python3 - <<'PY'
import json
from pathlib import Path
root = Path("build/sampled")
for name, count in [("bank", 5), ("wide", 3), ("priority", 3), ("counter", 2)]:
    d = json.loads((root/name/"report.json").read_text())
    assert d["status"] == "checked" and d["audit_pass"] and len(d["assertions"]) == count
    assert len(d["audited"]) == 2*count + 1
paired = json.loads((root/"english"/"report.json").read_text())
assert paired["status"] == "checked" and paired["language"] == "english"
assert all("canEnable_"+str(k) in paired["audited"] for k in range(1,6))
negative = json.loads((root/"negative"/"report.json").read_text())
assert negative["status"] == "unresolved" and negative["lean_exit"] != 0
assert "unsolved goals" in (root/"negative"/"lean.log").read_text()
print("Negative control: Lean rejected the assertion with missing reset guard.")
PY
python3 -m properties.check properties/bank.sv --top bank --contract properties/incorrect.sva \
  --refute properties/first-edge.json --out "$out/negation"
python3 - <<'PY'
import json
from pathlib import Path
d = json.loads(Path("build/sampled/negation/report.json").read_text())
assert d["status"] == "refuted" and d["audit_pass"] and "notAlways_1" in d["audited"]
PY

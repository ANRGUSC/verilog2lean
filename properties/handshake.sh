#!/usr/bin/env bash
# Check, reject, and prove a concrete counterexample separately.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Verilog2Lean.Validate
python3 -m unittest -v properties.test_handshake
python3 - <<'PY'
import json
from pathlib import Path
from properties.check import prove
from verilog2lean.lower import Unsupported

root = Path("build/handshake")
args = ([Path("properties/handshake.sv")], "handshake", Path("properties/handshake.sva"))
good = prove(*args, root/"good", params={"BUG": 0})
if good["status"] != "checked" or "canEnable_1" not in good["audited"]:
    raise SystemExit("Missing positive control or enable witness")
bad = root/"bad"
try:
    prove(*args, bad, params={"BUG": 1})
except Unsupported:
    report = json.loads((bad/"report.json").read_text())
    if (report["status"] != "unresolved" or report["lean_exit"] == 0
            or "unsolved goals" not in (bad/"lean.log").read_text()):
        raise
else:
    raise SystemExit("Stale capture was accepted")
negative = prove(*args, root/"witness", params={"BUG": 1},
                 refute=Path("properties/transfer.json"))
if negative["status"] != "refuted" or "notAlways_1" not in negative["audited"]:
    raise SystemExit("Missing audited counterexample")
print("Checked correct capture and refuted stale capture on an enabled transfer.")
PY

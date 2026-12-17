#!/usr/bin/env bash
# Run after check.sh. Fresh processes keep child RSS measurements separate.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -m unittest -v properties.test_sat
out=build/sampled
rm -f "$out/matched.jsonl"
for test in bank wide priority counter negation; do
    python3 -m properties.sat_compare "$out/$test" > "$out/$test/sat.json"
done
python3 - <<'PY'
import json
from pathlib import Path
root = Path("build/sampled")
rows = []
for test in ("bank", "wide", "priority", "counter", "negation"):
    row = json.loads((root/test/"sat.json").read_text())
    row["case"] = test
    rows.append(row)
    print(f"{test:10s} {len(row['results'])} {row['status']:10s} "
          f"Lean {row['lean_seconds']:.3f}s SAT {row['sat_seconds']:.3f}s")
(root/"matched.jsonl").write_text("".join(json.dumps(r)+"\n" for r in rows))
PY

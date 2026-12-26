#!/usr/bin/env bash
# The one entry point of the tests. docs/regression.md says what each part guards.
#   bash scripts/regress.sh quick      under 3 minutes: before each commit
#   bash scripts/regress.sh full       about 15 minutes: before a pull request
#   bash scripts/regress.sh corpus     hours: public designs, before a release
# A tier is a list of parts. Any part also runs alone, for example `scripts/regress.sh vhdl`.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
# The same choice as in the commands: a yosys that is new enough, else YoWASP Yosys.
export YOSYS=${YOSYS:-$(python3 -c "from verilog2lean.tools import yosys; print(yosys())")}

quick() {
    lake build
    lake env lean -DwarningAsError=true tests/Audit.lean > /dev/null
    lake env lean -DwarningAsError=true tests/Compiler.lean > /dev/null
    python3 scripts/release_check.py
    python3 -m unittest tests.test_install tests.test_docs tests.test_history tests.test_frontend tests.test_soundness \
        tests.test_known tests.test_sva differential.test_runner
    python3 -m verilog2lean examples/counter.sv --top counter --out build/Counter.lean
    python3 -m verilog2lean.invariants build/Counter.lean --out build/CounterFacts.lean
}
core() { bash scripts/check.sh; }
assertions() { bash properties/check.sh; bash properties/compare.sh; }
vhdl() { bash vhdl/check.sh; }
reader() {
    bash source/check.sh
    bash source/diff.sh
    local out; out=$(mktemp -d)
    bash source/import.sh source/guarded_pair.sv "$out/DirectExample"
    rm -r "$out"
}
widths() {
    python3 -m unittest properties.test_scale
    local out; out=$(mktemp -d)
    python3 -m properties.scale --out "$out/scale"
    rm -r "$out"
}
adder() { bash examples/adder2/check.sh; }
tutorials() {
    # The commands of the tutorials, from this checkout and without an installation.
    local bin; bin=$(mktemp -d)
    printf '#!/bin/sh\nPYTHONPATH="%s" exec python3 -m verilog2lean.cli "$@"\n' "$PWD" > "$bin/verilog2lean"
    chmod +x "$bin/verilog2lean"
    PATH="$bin:$PATH" python3 scripts/docs.py docs/tutorials/[1-6]-*.md
    rm -r "$bin"
}
picorv32() { bash examples/picorv32/run.sh; }        # Fetches two pinned public sources.
full() { quick; core; assertions; vhdl; reader; widths; adder; tutorials; picorv32; }
corpus() {
    # Downloads about 200 public projects. Development designs only: held-out sets are scored by the benchmark workflow.
    local root=${RTL_ROOT:-../rtl}
    python3 -m bench.corpus fetch --root "$root"
    python3 -m bench.corpus index --root "$root"
    python3 -m bench.run --root "$root" --split development --simulate "${SIMULATE:-4}" --workers "${WORKERS:-2}"
    python3 -m bench.proofs --root "$root" --split development --every "${EVERY:-8}"
}

parts="quick core assertions vhdl reader widths adder tutorials picorv32 full corpus"
[[ $# -gt 0 ]] || { echo "usage: bash scripts/regress.sh PART...    parts: $parts" >&2; exit 2; }
for part in "$@"; do
    [[ " $parts " == *" $part "* ]] || { echo "no part $part, choose from: $parts" >&2; exit 2; }
done
for part in "$@"; do
    start=$SECONDS
    "$part"
    echo "=== $part passed in $((SECONDS-start)) s"
done

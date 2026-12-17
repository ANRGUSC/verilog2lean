#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
iverilog -g2012 -s fixture -o "$dir/sim" source/{guarded_pair,fixture}.sv
vvp "$dir/sim" > "$dir/reference"
export LEAN_PATH=".lake/build/lib/lean:source"
lean -DwarningAsError=true -R source --run source/Compare.lean > "$dir/compiled"
test "$(wc -l <"$dir/compiled")" -eq 256
diff -u "$dir/reference" "$dir/compiled"
echo "256 pairs of registered outputs matched"

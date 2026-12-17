#!/usr/bin/env bash
# Emit a self-contained, source-bound Lean module using a fresh output path.
set -euo pipefail
if [[ $# -ne 2 || ! -f $1 ]]; then
    echo 'usage: bash source/import.sh input.sv new-output-directory' >&2
    exit 2
fi
src=$(realpath "$1")
mkdir -- "$2" || exit 1
dest=$(realpath "$2")
cd "$(dirname "$0")/.."
source/build.sh
export LEAN_PATH=".lake/build/lib/lean:source"
cp -- "$src" "$dest/input.sv"
cp source/Artifact.lean.in "$dest/Artifact.lean"
lean -DwarningAsError=true -s65536 -R "$dest" -o "$dest/Artifact.olean" "$dest/Artifact.lean"
cmp -- "$src" "$dest/input.sv"

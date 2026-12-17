#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source/build.sh
export LEAN_PATH=".lake/build/lib/lean:source"
lean -DwarningAsError=true -R source source/Controls.lean
lean -DwarningAsError=true -s65536 -R source source/Example.lean

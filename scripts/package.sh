#!/usr/bin/env bash
# Build the source archive, and the wheel from that archive, into a directory. Publishes nothing.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(realpath -m "${1:?usage: scripts/package.sh DIRECTORY}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$out" "$work/tree"
# Only files that git knows, so that nothing else can slip in.
git ls-files -z | xargs -0 cp --parents -t "$work/tree"
python3 -m venv "$work/venv"
"$work/venv/bin/pip" --disable-pip-version-check -q install "setuptools>=77"
(cd "$work/tree" && "$work/venv/bin/python" -c "import sys, setuptools.build_meta as b; b.build_sdist(sys.argv[1])" "$out" > "$work/log" 2>&1) || { cat "$work/log"; exit 1; }
version=$(python3 -c "import tomllib; print(tomllib.load(open('pyproject.toml', 'rb'))['project']['version'])")
"$work/venv/bin/pip" --disable-pip-version-check -q wheel --no-deps "$out/verilog2lean-$version.tar.gz" -w "$out"
# Every module and every Lean file must be inside.
python3 - "$out/verilog2lean-$version-py3-none-any.whl" <<'PY'
from pathlib import Path
import subprocess
import sys
import zipfile
inside = set(zipfile.ZipFile(sys.argv[1]).namelist())
files = subprocess.run(["git", "ls-files", "verilog2lean/", "Verilog2Lean", "Verilog2Lean.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json"],
                       capture_output=True, text=True, check=True).stdout.split()
missing = [f for f in files if (f if f.startswith("verilog2lean/") else "verilog2lean/leanlib/" + f) not in inside]
sys.exit(f"missing in the wheel: {missing}" if missing else 0)
PY
ls -l "$out"

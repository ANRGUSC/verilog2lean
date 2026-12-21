#!/usr/bin/env bash
# Fetch the two public inputs in a new directory, then replay with no cached proofs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
mkdir -p "$root/build"
work=$(mktemp -d "$root/build/picorv32.XXXXXXXX")
echo "Artifacts: $work"
rv=7a768c70f75a0354bc3080c6c80416d527bc37f6
pico=ef203c2b0a3fb793280f5114941416c425c5b461
git init -q "$work/rv2lean"
git -C "$work/rv2lean" fetch --depth=1 https://github.com/ANRGUSC/rv2lean.git "$rv"
git -C "$work/rv2lean" checkout -q --detach FETCH_HEAD
test "$(git -C "$work/rv2lean" rev-parse HEAD)" = "$rv"
cmp "$root/lean-toolchain" "$work/rv2lean/lean-toolchain"
curl --fail --silent --show-error --location --retry 3 \
    "https://raw.githubusercontent.com/YosysHQ/picorv32/$pico/picorv32.v" -o "$work/picorv32.v"
bash "$here/replay.sh" "$work/rv2lean" "$work/picorv32.v" "$work/proof"

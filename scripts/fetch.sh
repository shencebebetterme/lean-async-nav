#!/usr/bin/env bash
# Test-only upstream source. Solc reads the pinned Git objects, not the worktree.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=.work/lagoon
if [[ ! -e $dir ]]; then
  git clone --depth 1 --branch v0.5.2 \
    https://github.com/hopperlabsxyz/lagoon-v0.git "$dir"
fi
test "$(git -C "$dir" rev-parse HEAD)" = c39fe2ba60e78790558c271f38e01ed300144abd

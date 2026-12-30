#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if (( $# > 1 )) || [[ $# == 1 && $1 != --evm ]]; then
  echo "usage: $0 [--evm]" >&2
  exit 2
fi
lake build
lake env leanchecker --verbose AsyncNAV
lake env lean --trust=0 -DwarningAsError=true scripts/assumptions.lean
python3 -S scripts/test_offline.py
if (( $# )); then
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  python3 -S scripts/capture.py "$tmp/capture"
  diff -ru examples "$tmp/capture"
  echo "Three isolated EVM runs and four SQLite journal traces match byte for byte."
fi

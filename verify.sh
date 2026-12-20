#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1

echo "== checking pinned upstream definitions (scripts/check_upstream.py)"
python3 -I -B scripts/check_upstream.py

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== running Lean build, leanchecker kernel replay (20 modules), and out-of-band axiom audit"
python3 scripts/lean_gate.py \
  --root . \
  --module Erdos149.Six \
  --theorem Erdos149.degree_six \
  --theorem Erdos149.regular_reduction \
  --theorem Erdos149.six_irregular \
  --theorem Erdos149.six_girth \
  --theorem Erdos149.six_no_triangle \
  --theorem Erdos149.six_triangle_free \
  --theorem Erdos149.girth_component \
  --theorem Erdos149.triangle_component \
  --theorem Erdos149.spoke_complete \
  --theorem Erdos149.fan_exists

echo "== checking exact definitional equality of Erdos149.degree_six type"
lake env lean scripts/lean/CheckStatement.lean

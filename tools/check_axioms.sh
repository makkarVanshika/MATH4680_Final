#!/usr/bin/env bash
# Build the Lean project and print the axioms the main theorems depend on.
# A fully proved theorem depends only on propext, Classical.choice, Quot.sound (no sorryAx).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT/lean"
source "$HOME/.elan/env" 2>/dev/null || true
lake build
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
cat > "$TMP/Axioms.lean" <<'LEAN'
import Noether
#print axioms Noether.Paper.noether_paper
#print axioms Noether.Modern.noether_bound
#print axioms Noether.paper_iff_modern
LEAN
lake env lean "$TMP/Axioms.lean"

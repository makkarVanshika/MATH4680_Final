#!/usr/bin/env bash
# Install elan + the Lean toolchain pinned in lean/lean-toolchain, then fetch Mathlib
# and its prebuilt cache. Toolchains are downloaded from GitHub releases rather than
# release.lean-lang.org (the latter is not reachable from some sandboxed environments).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
TC="$(cat "$ROOT/lean/lean-toolchain")"          # e.g. leanprover/lean4:v4.37.0-rc2
V="${TC#leanprover/lean4:}"                       # v4.37.0-rc2
DIR="$HOME/lean-toolchains/lean-${V#v}-linux"

if ! command -v elan >/dev/null && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi
source "$HOME/.elan/env"

if [ ! -d "$DIR" ]; then
  mkdir -p "$HOME/lean-toolchains" && cd "$HOME/lean-toolchains"
  curl -sSfL -o lean.tar.zst \
    "https://github.com/leanprover/lean4/releases/download/$V/lean-${V#v}-linux.tar.zst"
  if command -v zstd >/dev/null; then tar --zstd -xf lean.tar.zst
  else
    python3 -m pip install -q zstandard
    python3 -c "import zstandard;zstandard.ZstdDecompressor().copy_stream(open('lean.tar.zst','rb'),open('lean.tar','wb'))"
    tar xf lean.tar && rm lean.tar
  fi
  rm lean.tar.zst
fi
elan toolchain link "$TC" "$DIR"

cd "$ROOT/lean"
lake exe cache get || echo "Mathlib cache (cache.mathlib.org) unreachable; building from source"
lake build

#!/usr/bin/env bash
# Make a fresh container able to build the Lean project. Safe to run again: it skips what is there.
# elan's own download host is not reachable from the cloud container, so Lean comes from GitHub.
set -euo pipefail
cd "$(dirname "$0")/../../formal"
export PATH="$HOME/.elan/bin:$PATH"
TC=$(tr -d '[:space:]' < lean-toolchain)          # leanprover/lean4:vX.Y.Z
V=${TC##*:v}
if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi
if ! elan toolchain list | grep -q "v$V"; then
  D=${LEAN_DIR:-/opt/lean}; mkdir -p "$D"
  curl -sSfL "https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-linux.tar.zst" -o "$D/lean.tar.zst"
  tar --zstd -xf "$D/lean.tar.zst" -C "$D" && rm "$D/lean.tar.zst"
  elan toolchain link "$TC" "$D/lean-$V-linux"
fi
lean --version
[ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ] || lake exe cache get
python3 -c "import z3" 2>/dev/null || pip install -q z3-solver
echo "bootstrap ok"

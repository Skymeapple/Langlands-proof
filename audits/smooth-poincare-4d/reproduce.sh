#!/usr/bin/env bash
# Reproduce the independent check of OpenAI's Lean proof that the smooth
# four-dimensional Poincaré conjecture is false (openai/math, family 381).
#
# Only the theorem's actual dependency closure is built (2545 OAI modules plus
# Mathlib at the commit pinned upstream), using the upstream Mathlib rather than
# any copy shipped in the OAI repository.
#
# Requirements: git, curl, python3, zstd (or the python `zstandard` module),
# ~25 GB disk, ~16 GB RAM. Full build took ~35 min on 4 cores; the
# `leanchecker --fresh` kernel replay is extra.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
WORK="${WORK:-$PWD/sp4-work}"
OAI_COMMIT=231fff3d84657fd4e36282e32c099d048bbe6b68   # openai/math, Dec 4 2026
LEAN_VER=4.34.1

mkdir -p "$WORK" && cd "$WORK"

# 1. Toolchain (from GitHub releases; release.lean-lang.org is not required).
if [ ! -x "tc/lean-$LEAN_VER-linux/bin/lean" ]; then
  curl -sSfL -o lean.tar.zst \
    "https://github.com/leanprover/lean4/releases/download/v$LEAN_VER/lean-$LEAN_VER-linux.tar.zst"
  mkdir -p tc && tar --zstd -xf lean.tar.zst -C tc
fi
if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o elan-init.sh
  bash elan-init.sh -y --default-toolchain none || true
  export PATH="$HOME/.elan/bin:$PATH"
fi
elan toolchain link "leanprover/lean4:v$LEAN_VER" "$PWD/tc/lean-$LEAN_VER-linux"

# 2. Source under audit, pinned.
if [ ! -d math ]; then
  git clone https://github.com/openai/math.git
fi
git -C math checkout -q "$OAI_COMMIT"

# 3. Minimal project: closure files only + pinned Mathlib.
mkdir -p build && cd build
cp "$HERE/check/lakefile.lean" "$HERE/check/lean-toolchain" .
mkdir -p Check && cp "$HERE"/check/Check/*.lean Check/
while read -r m; do
  f="${m//.//}.lean"; mkdir -p "$(dirname "$f")"; cp "../math/lean/$f" "$f"
done < "$HERE/closure-modules.txt"

lake update
lake exe cache get

# 4. Build (elaboration + kernel check of every declaration).
lake build OAI.Geometry.SmoothPoincare

# 5. Restate the Comparator challenge verbatim, prove it from the OAI theorem,
#    and print axioms. Expected: [propext, Classical.choice, Quot.sound].
lake build Check.Audit Check.Defs

# 6. Independent kernel replay of the entire environment (Mathlib + OAI).
lake env leanchecker --fresh OAI.Geometry.SmoothPoincare

# 7. Official Comparator (run in a FRESH project as an unprivileged user; see REPORT.md §2.2 step 7).
#    Tools: leanprover/comparator @ d03acab (last Lean 4.34 release; lean4export pinned via git to
#    076e8e57, lakefile in check/comparator/), leanprover/lean4export @ 076e8e57, Zouuup/landrun @ main.
#    With comparator, lean4export and landrun on PATH, from the fresh project root:
#      lake env comparator ComparatorChallenges/SmoothPoincare.json
#    Expected final lines: "Lean default kernel accepts the solution" / "Your solution is okay!"

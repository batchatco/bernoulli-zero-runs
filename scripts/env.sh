#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")"/.. && pwd)"
if [[ -z "${MATHLIB_PACKAGES_DIR:-}" ]]; then
  if [[ -d "$ROOT/.lake/packages/mathlib/.lake/build/lib/lean" ]]; then
    MATHLIB_PACKAGES_DIR="$ROOT/.lake/packages"
  else
    echo "Set MATHLIB_PACKAGES_DIR or populate the local pinned Mathlib cache first." >&2
    return 2
  fi
fi
MATHLIB_PACKAGES_DIR="$(cd "$MATHLIB_PACKAGES_DIR" && pwd -P)"
export MATHLIB_PACKAGES_DIR
cd "$ROOT"
export ELAN_TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=1
export LEAN_PATH="${OUT:-$ROOT/build}"
out="$LEAN_PATH"
mkdir -p "$out"
for dir in "$MATHLIB_PACKAGES_DIR"/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
flags=(-j1 -s65536 -DElab.async=false -DwarningAsError=true -DautoImplicit=false)
cd "$ROOT/lean"
compile_module () { lean "${flags[@]}" -o "$out/$1.olean" "$1.lean"; }

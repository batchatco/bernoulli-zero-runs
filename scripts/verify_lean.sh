#!/usr/bin/env bash
# Standalone verification script for bernoulli-zero-runs:
#   1. Verifies SHA-256 checksums of all 5 Lean source files and scans for
#      forbidden proof-bypass keywords.
#   2. Runs independent Python exact checks (scripts/check.py vs scripts/check.txt).
#   3. Builds all 4 proof modules cleanly (either via `lake build` or, if
#      MATHLIB_PACKAGES_DIR is set, via an isolated clean `lean` compile
#      against an existing prebuilt Mathlib packages directory).
#   4. Runs lean/AxiomAudit.lean (checks zero-definition-leakage examples,
#      defining modules, rejects unsafe/partial, checks exact declaration counts,
#      allows only standard axioms).
#   5. Replays all 4 local modules individually with `leanchecker --verbose`.
set -euo pipefail

# Resolve a caller-relative cache path before changing directories.
if [[ -n "${MATHLIB_PACKAGES_DIR:-}" ]]; then
  MATHLIB_PACKAGES_DIR="$(cd -- "$MATHLIB_PACKAGES_DIR" && pwd -P)"
fi

REPO_ROOT="$(cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$REPO_ROOT"

MODULES=(Graded BernoulliHankel MomentIdentity MainBounds)

echo "==> Step 1: Checking Lean source checksums and forbidden keywords"
(cd lean && sha256sum -c SHA256SUMS)
for m in "${MODULES[@]}"; do
  if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|partial|set_option)\b' "lean/$m.lean"; then
    echo "FAIL: Forbidden keyword found in lean/$m.lean" >&2
    exit 1
  fi
done

echo "==> Step 2: Running independent Python exact checks"
python3 -I -B scripts/check.py | diff -u scripts/check.txt -
echo "Independent coefficient, support, and matrix checks passed."

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export MALLOC_ARENA_MAX="${MALLOC_ARENA_MAX:-1}"

if [[ -n "${MATHLIB_PACKAGES_DIR:-}" ]]; then
  echo "==> Step 3: Isolated clean rebuild using prebuilt Mathlib packages ($MATHLIB_PACKAGES_DIR)"
  scratch="$(mktemp -d)"
  trap 'rm -rf -- "$scratch"' EXIT
  export ELAN_TOOLCHAIN="${ELAN_TOOLCHAIN:-$(tr -d '[:space:]' < lean-toolchain)}"
  export LEAN_PATH="$scratch"
  for p in "$MATHLIB_PACKAGES_DIR"/*/.lake/build/lib/lean; do
    if [[ -d "$p" ]]; then
      LEAN_PATH="$LEAN_PATH:$p"
    fi
  done
  lean --version
  flags=(-j1 -s65536 -DElab.async=false -DwarningAsError=true -DautoImplicit=false)
  (
    cd lean
    for m in "${MODULES[@]}"; do
      echo "Compiling $m"
      lean "${flags[@]}" -o "$scratch/$m.olean" "$m.lean"
    done
    echo "==> Step 4: Running AxiomAudit.lean"
    lean "${flags[@]}" AxiomAudit.lean
  )
  echo "==> Step 5: Replaying all ${#MODULES[@]} modules with leanchecker"
  for m in "${MODULES[@]}"; do
    output=$(leanchecker --verbose "$m")
    printf '%s\n' "$output"
    [[ $output == "replaying $m" ]]
  done
else
  echo "==> Step 3: Building all ${#MODULES[@]} modules via Lake"
  lake --version
  lean --version
  lake build
  echo "==> Step 4: Running AxiomAudit.lean"
  lake env lean -j1 -s65536 -DElab.async=false -DwarningAsError=true -DautoImplicit=false lean/AxiomAudit.lean
  echo "==> Step 5: Replaying all ${#MODULES[@]} modules with leanchecker"
  for m in "${MODULES[@]}"; do
    output=$(lake env leanchecker --verbose "$m")
    printf '%s\n' "$output"
    [[ $output == "replaying $m" ]]
  done
fi

echo "PASS: Checksums, Python checks, ${#MODULES[@]}-module build, AxiomAudit, and leanchecker replay succeeded."

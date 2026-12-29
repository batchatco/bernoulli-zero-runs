#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
export OUT="$scratch"
source scripts/env.sh
cd "$ROOT"
expected=56a005855ea17e0b0958f73ec801ae140b0a1679
echo "Mathlib revision $expected"
test "$(git -C "$MATHLIB_PACKAGES_DIR/mathlib" rev-parse HEAD)" = "$expected"
lean --version
mapfile -t modules < scripts/core.modules
if [[ "${1:-}" != --core ]]; then
  mapfile -t more < scripts/terminal.modules
  modules+=("${more[@]}")
  (cd lean && sha256sum -c SHA256SUMS)
fi
cd lean
for m in "${modules[@]}"; do
  echo "Compiling $m"
  if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|partial|set_option)\b' "$m.lean"; then
    echo "Review flagged text in $m" >&2
    exit 1
  fi
  compile_module "$m"
done
if [[ "${1:-}" != --core ]]; then
  lean "${flags[@]}" AxiomAudit.lean
fi
for m in "${modules[@]}"; do
  output="$(leanchecker --verbose "$m")"
  echo "$output"
  [[ "$output" == "replaying $m" ]]
done
echo "PASS: clean build and individual kernel replay of ${#modules[@]} modules"

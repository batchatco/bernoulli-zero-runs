#!/usr/bin/env bash
# Recheck the integrated dependency-closed proof export. With an argument,
# read the compressed export and require neither Lake nor a Mathlib cache.
set -euo pipefail
root="$(cd "$(dirname "$0")"/.. && pwd)"
case $# in
  0) out="${OUT:-$root/build}" ;;
  1) out="$(mktemp -d)"
     trap 'rm -rf -- "$out"' EXIT
     gzip -dc -- "$1" > "$out/statements.jsonl" ;;
  *) echo 'usage: bash scripts/external.sh [statements.jsonl.gz]' >&2; exit 2 ;;
esac
out="$(cd "$out" && pwd)"
cd "$root"
export ELAN_TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"
toolsdir="$(lean --print-prefix)/bin"
file="$out/statements.jsonl"
test -s "$file"
grep '  statements\.jsonl$' verification/exports.sha256 | (cd "$out" && sha256sum -c -)
python3 -I -B scripts/check_export.py "$file"
mapfile -t names < scripts/headlines.txt
printf 'Checking %s exported statements\n' "${#names[@]}"
printf '%s\n' "${names[@]}"
(cd "$out" && sha256sum statements.jsonl)
echo "Lean4Lean"
"$toolsdir/lean4lean" --import "$file"
echo "Nanoda"
"$toolsdir/nanoda_bin" scripts/nanoda.json < "$file"
echo "PASS: Lean4Lean and Nanoda checked the exported proof dependencies"

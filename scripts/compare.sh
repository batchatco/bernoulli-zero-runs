#!/usr/bin/env bash
# Recreate the two reviewed exports separately from the integrated sources.
set -euo pipefail
cd "$(dirname "$0")"/..
source scripts/env.sh
mapfile -t names < "$ROOT/scripts/headlines.txt"
[[ "${#names[@]}" == 13 ]]
toolsdir="$(lean --print-prefix)/bin"
{
  echo 'import DepthTwoGrid'
  echo 'open Polynomial'
  printf '#check @%s\n' "${names[@]}"
} | lean "${flags[@]}" --stdin > "$out/statements.txt"
diff -u "$ROOT/verification/statements.txt" "$out/statements.txt"
echo 'PASS: all 13 integrated signatures match the statement log'
"$toolsdir/leanexport" Appell -- "${names[@]:0:12}" > "$out/original.jsonl"
"$toolsdir/leanexport" DepthTwoGrid -- "${names[12]}" > "$out/depth.jsonl"
cd "$out"
sha256sum -c "$ROOT/verification/exports.sha256"
echo 'PASS: original 12, depth-two and combined exports reproduced'

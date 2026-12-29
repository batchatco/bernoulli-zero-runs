#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
source scripts/env.sh
mapfile -t headlines < "$ROOT/scripts/headlines.txt"
toolsdir="$(lean --print-prefix)/bin"
echo "Exporting ${#headlines[@]} statements and their transitive dependencies"
echo "Export path $out/statements.jsonl"
"$toolsdir/leanexport" DepthTwoGrid -- "${headlines[@]}" > "$out/statements.jsonl"
(cd "$out" && sha256sum statements.jsonl && wc -lc statements.jsonl)

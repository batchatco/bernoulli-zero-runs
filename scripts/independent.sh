#!/usr/bin/env bash
# Independent rechecking makes a fresh build of all local Lean sources.
set -euo pipefail
cd "$(dirname "$0")"/..
scratch="$(mktemp -d)"
trap 'rm -rf -- "$scratch"' EXIT
export OUT="$scratch"
bash scripts/prebuild.sh
bash scripts/export.sh
bash scripts/compare.sh
bash scripts/external.sh
if [[ -n "${SAVE_EXPORT:-}" ]]; then
  gzip -n -c "$scratch/statements.jsonl" > "$SAVE_EXPORT"
fi

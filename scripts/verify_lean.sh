#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 -I -B scripts/check.py | diff -u scripts/check.txt -
echo "Matched the published exact arithmetic tests."
bash scripts/replay.sh

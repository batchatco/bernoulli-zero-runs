"""Check the identities of the requested theorems in a Lean JSONL format 3.1.0 export."""
import json
from pathlib import Path
import sys

roots = Path(__file__).with_name("headlines.txt").read_text().splitlines()
expected = set(roots)
if len(expected) != 13 or len(roots) != len(expected):
    raise SystemExit("Expected 13 distinct theorem names")
names = {0: ""}
seen = set()
axioms = set()
with Path(sys.argv[1]).open("rb") as stream:
    meta = json.loads(next(stream))["meta"]
    if meta["lean"]["version"] != "4.35.0" or meta["format"]["version"] != "3.1.0":
        raise SystemExit("Unexpected toolchain or export version")
    for line in stream:
        if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
            continue
        obj = json.loads(line)
        if "in" in obj:
            part = obj.get("str") or obj["num"]
            prefix = names[part["pre"]]
            atom = part["str"] if "str" in part else str(part["i"])
            names[obj["in"]] = prefix + "." + atom if prefix else atom
        elif "thm" in obj:
            body = obj["thm"]
            name = names[body["name"]]
            if name in expected:
                if name in seen or "value" not in body:
                    raise SystemExit(f"Invalid theorem record for {name}")
                seen.add(name)
        else:
            axioms.add(names[obj["axiom"]["name"]])
if expected != seen:
    raise SystemExit(f"Missing proofs {expected - seen}")
if axioms != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit(f"Unexpected axiom set {axioms}")
print(f"Found proof records for all {len(seen)} requested theorems")
print("Axioms", ", ".join(sorted(axioms)))

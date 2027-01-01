"""e2e_cells.py RESULTS_JSON -- the oracles as cells of the e2e grid
(tools/rev/e2e.sh): one line a check of run.py's results.json,
  e2e oracle:<protocol>/<kind>[/<k>] <target> PASS|FAIL <pass>/<cases> ...
in e2e.txt's form. A cell FAILs on an unclassified mismatch, or (on the
interpreter) a case that could not run: run.py's own gate, per check; a
classified mismatch (a known cause: DSL semantics, test model, oracle
limitation) is shown, not failing."""
import json
import sys

seen = {}
for d in json.load(open(sys.argv[1])):
    s = d["check"]
    t = s.get("target", "interp")
    name = f"oracle:{s['protocol']}/{s['kind']}"
    k = seen.get((name, t), 0)
    seen[(name, t)] = k + 1
    if k:
        name += f"/{k + 1}"
    unc = s["mismatches"].get("unclassified", 0)
    bad = unc + (s["skipped"] if t == "interp" else 0)
    known = ", ".join(f"{c}: {n}" for c, n in sorted(s["mismatches"].items()) if c != "unclassified")
    why = f"{s['passed']}/{s['cases']} ({s['oracle']})"
    if unc:
        why += f"; unclassified {unc}"
    if s["skipped"]:
        why += f"; not run {s['skipped']}"
    if known:
        why += f"; known: {known}"
    print(f"e2e {name} {t} {'FAIL' if bad else 'PASS'} {why}")

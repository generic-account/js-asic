"""The tables of docs/verification-oracles.md from a run's outputs:
OUT/results.json (run.py), OUT/<target>/sweep.json (sweep.py) and
OUT/<target>/mutants.json (test_mutants.py). Several OUT dirs may be
given (e.g. the interpreter's and the RTL's runs); rows are merged.

  python report.py OUT [OUT ...] > report.md
"""

import json
import os
import sys


def load(path):
    return json.load(open(path)) if os.path.exists(path) else []


def main():
    outs = sys.argv[1:] or [os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")]
    rows, sweeps, mutants = [], [], []
    for o in outs:
        rows += [d["check"] for d in load(os.path.join(o, "results.json"))]
        for t in ("interp", "rtl"):
            sweeps += [dict(s, target=t) for s in load(os.path.join(o, t, "sweep.json"))]
            mutants += [dict(m, target=t) for m in load(os.path.join(o, t, "mutants.json"))]
    rows.sort(key=lambda r: (r["protocol"], r.get("target", "interp"), r["kind"], r["oracle"]))
    print("| protocol | target | kind | oracle | direction | cases | pass | fail | not run | mismatch causes |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for r in rows:
        mm = ", ".join(f"{k} {v}" for k, v in sorted(r["mismatches"].items())) or "-"
        print(f"| {r['protocol']} | {r.get('target', 'interp')} | {r['kind']} | {r['oracle']} | {r['direction']} | {r['cases']} | "
              f"{r['passed']} | {r['failed']} | {r['skipped']} | {mm} |")
    if sweeps:
        print("\n| protocol | target | impairment | values: pass/cases | limit (all pass) | the standard | meets |")
        print("|---|---|---|---|---|---|---|")
        for s in sweeps:
            tried = ", ".join(f"{r['value']}: {r['pass']}/{r['of']}" for r in s["rows"]) or ("not on the RTL: " + s.get("no_rtl", "")[:120])
            print(f"| {s['protocol']} | {s['target']} | {s['impairment']} ({s['unit']}) | {tried} | {s['limit']} | {s['standard']} | "
                  f"{'-' if s.get('no_rtl') else 'yes' if s['meets'] else '**no**'} |")
    if mutants:
        print("\n| protocol | target | check | mutation | mutants | caught |")
        print("|---|---|---|---|---|---|")
        for m in mutants:
            if m["tried"]:
                print(f"| {m['protocol']} | {m['target']} | {m['kind']} {m['check']} | {m['mutation']} | {m['tried']} | {m['caught']} |")


if __name__ == "__main__":
    main()

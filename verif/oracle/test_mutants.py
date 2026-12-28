"""Do the checks have teeth? Take traces that pass (gen and board checks)
and mutate the waveform on the busiest net, in the middle of its
traffic, then run the check again: it should now report a mismatch.

  drop  remove one pulse (an edge and the next one)
  flip  invert the level for one bit time (the net's median edge gap)
        at a random point: a flipped bit

Prints the detection rate per check and mutation and writes
OUT/<target>/mutants.json; run after run.py (it reads OUT/<target>/gen
and OUT/<target>/capture). Exits 1 if a check with mutants catches fewer
than half of them (gen checks; board checks are reported only).

  python test_mutants.py [--target interp|rtl] [--out DIR] [--per N]
"""

import argparse
import copy
import glob
import json
import os
import random
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import otrace  # noqa: E402
import srd_shim  # noqa: E402
import run  # noqa: E402
from checks import CHECKS  # noqa: E402


def busiest(tr):
    best = None
    for bi, b in enumerate(tr.benches):
        for name, s in b.nets.items():
            if best is None or len(s.times) > best[0]:
                best = (len(s.times), bi, name)
    return best


def drop(tr, rng):
    tr = copy.deepcopy(tr)
    n, bi, name = busiest(tr)
    s = tr.benches[bi].nets[name]
    if n < 4:
        return None, ""
    i = rng.randrange(1, len(s.times) - 2)
    t0, t1 = s.times[i], s.times[i + 1]
    del s.times[i:i + 2]
    del s.vals[i:i + 2]
    return tr, f"{name}: pulse {t0}..{t1} removed"


def flip(tr, rng):
    tr = copy.deepcopy(tr)
    n, bi, name = busiest(tr)
    s = tr.benches[bi].nets[name]
    if n < 4:
        return None, ""
    gaps = [b - a for a, b in zip(s.times, s.times[1:]) if b > a]
    w = max(1, int(statistics.median(gaps)))
    lo, hi = s.times[1], s.times[-2]
    if hi - lo <= 2 * w:
        return None, ""
    t0 = rng.randrange(lo, hi - w)
    t1 = t0 + w
    # the level over [t0, t1) inverted; Signal drops the non-changes
    pts = sorted({t0, t1} | {t for t in s.times})
    lv = lambda t: s.at(t) ^ (1 if t0 <= t < t1 else 0)  # noqa: E731
    new = srd_shim.Signal(lv(0), [(t, lv(t)) for t in pts if t > 0])
    tr.benches[bi].nets[name] = new
    return tr, f"{name}: level inverted over {t0}..{t1}"


MUTATIONS = {"drop": drop, "flip": flip}


def traces_of(c, out):
    if c.kind == "gen":
        return sorted(glob.glob(os.path.join(out, "gen", c.scen, "*.json")))
    if c.kind == "board":
        return [p for t in c.tests for p in [os.path.join(out, "capture", t + ".json")] if os.path.exists(p)]
    return []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", default="interp")
    ap.add_argument("--out", default=os.path.join(HERE, "out"))
    ap.add_argument("--per", type=int, default=10)
    opts = ap.parse_args()
    out = os.path.join(opts.out, opts.target)
    run.load_checks()
    rng = random.Random(7)
    rows = []
    for c in CHECKS:
        if c.kind not in ("gen", "board"):
            continue
        for mname, mfn in MUTATIONS.items():
            tried = caught = 0
            missed = []
            for p in traces_of(c, out):
                if tried >= opts.per:
                    break
                tr = otrace.load(p)
                try:
                    if tr.status != "ok" or not c.fn(tr).ok:
                        continue
                except Exception:
                    continue
                for _ in range(max(1, opts.per // max(1, len(traces_of(c, out))))):
                    if tried >= opts.per:
                        break
                    m, what = mfn(tr, rng)
                    if m is None:
                        break
                    tried += 1
                    try:
                        ok = c.fn(m).ok
                    except Exception:
                        ok = False  # a crash on a bad waveform also counts as noticed
                    if not ok:
                        caught += 1
                    else:
                        missed.append(f"{tr.name} ({what})")
            rows.append({"protocol": c.protocol, "kind": c.kind, "check": c.scen or ",".join(c.tests), "oracle": c.oracle,
                         "mutation": mname, "tried": tried, "caught": caught, "missed": missed[:3]})
            print(f"{c.protocol:12s} {c.kind:5s} {(c.scen or ','.join(c.tests))[:28]:28s} {mname:4s} mutants {tried:3d} caught {caught:3d}"
                  + (f"  missed e.g. {missed[:1]}" if missed else ""), flush=True)
    os.makedirs(out, exist_ok=True)
    json.dump(rows, open(os.path.join(out, "mutants.json"), "w"), indent=1)
    # the gate: gen checks (randomised, one protocol net each); a board
    # test's busiest net may be one its check does not decode (listed,
    # docs/verification-oracles.md)
    bad = [r for r in rows if r["kind"] == "gen" and r["tried"] and r["caught"] < (r["tried"] + 1) // 2]
    for r in bad:
        print(f"WEAK: {r['protocol']} {r['check']} {r['mutation']}: {r['caught']}/{r['tried']}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

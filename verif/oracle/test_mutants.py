"""Do the checks have teeth? Take traces that pass (gen and board checks)
and mutate the waveform inside the traffic, then run the check again:
it should now report a mismatch.

  drop  remove one pulse (an edge and the next one) of the busiest net;
        on a clocked bus, near a change of its data line
  flip  invert one bit time: a clocked bus's data line at one of its
        changes, else the busiest net at one of its changes

Prints the detection rate per check and mutation and writes
OUT/<target>/mutants.json; run after run.py (it reads OUT/<target>/gen
and OUT/<target>/capture). Exits 1 if a check with mutants catches fewer
than half of them (gen checks; board checks are reported only).

  python test_mutants.py [--target interp|rtl] [--out DIR] [--per N]
"""

import argparse
import bisect
import copy
import glob
import json
import os
import random
import re
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import otrace  # noqa: E402
import srd_shim  # noqa: E402
import run  # noqa: E402
from checks import CHECKS  # noqa: E402


def nets_by_traffic(tr):
    """(edges, bench, net), busiest first; on a tie the net listed first
    (ethernet's a_td before b_rd, the same wire seen at the receiver)."""
    nets = [(len(s.times), bi, name) for bi, b in enumerate(tr.benches) for name, s in b.nets.items()]
    return sorted(nets, key=lambda x: -x[0])


CLOCK = re.compile(r"clk|sck|mdc|scl|tck|bclk", re.I)


def data_net(tr, bi, clock):
    """A clocked bus's data line: 'cmd' if there is one (SD's check decodes
    CMD), else the busiest other net."""
    nets = [(k, n) for k, b, n in nets_by_traffic(tr) if b == bi and n != clock and k >= 4 and not CLOCK.search(n)]
    for k, n in nets:
        if n.lower().endswith("cmd"):
            return n
    return nets[0][1] if nets else None


def anchor(tr, bi, name, rng):
    """A time inside the traffic. On a clocked bus (the busiest net a
    clock): a change of its data line, since the clock may idle between
    transfers (SD, MDIO), where a dropped pulse means nothing. Else
    anywhere in the net's span."""
    s = tr.benches[bi].nets[name]
    d = data_net(tr, bi, name) if CLOCK.search(name) else None
    if d:
        # a change with the clock running right after it (not a setup
        # change before a transfer, or one while deselected)
        w = 2 * bit_time(s)
        ts = [t for t in tr.benches[bi].nets[d].times[1:] if s.times[1] <= t <= s.times[-2]
              and any(t < c <= t + w for c in s.times[bisect.bisect_left(s.times, t):bisect.bisect_left(s.times, t) + 3])]
        if ts:
            return rng.choice(ts)
    return rng.randrange(s.times[1], s.times[-2])


CARRIER = re.compile(r"^ir$|led", re.I)  # NEC IR's 38 kHz-modulated line


def carrier(s, name):
    """The long gaps (the envelope's) if the net is a modulated carrier,
    else None. By name: a gap histogram cannot tell IR bursts from USB's
    packets with idles between them."""
    if not CARRIER.search(name):
        return None
    gaps = [b - a for a, b in zip(s.times, s.times[1:]) if b > a]
    long_ = [g for g in gaps if g > 3 * min(gaps)]
    return long_ or None


def bit_time(s, envelope=None):
    """The net's bit time: its median edge gap; with envelope (the net's
    name), on a carrier, the median of the longer gaps, the envelope's (a clocked
    bus's clock or data line is never a carrier: its few long gaps are
    the pauses between transfers)."""
    gaps = (envelope and carrier(s, envelope)) or [b - a for a, b in zip(s.times, s.times[1:]) if b > a]
    return max(1, int(statistics.median(gaps)))


def drop(tr, rng):
    """Remove one pulse (an edge and the next) of the busiest net, in its
    traffic."""
    tr = copy.deepcopy(tr)
    n, bi, name = nets_by_traffic(tr)[0]
    s = tr.benches[bi].nets[name]
    if n < 4:
        return None, ""
    t = anchor(tr, bi, name, rng)
    i = min(range(1, len(s.times) - 2), key=lambda k: abs(s.times[k] - t))
    t0, t1 = s.times[i], s.times[i + 1]
    del s.times[i:i + 2]
    del s.vals[i:i + 2]
    return tr, f"{name}: pulse {t0}..{t1} removed"


def flip(tr, rng):
    """Invert one bit time: on a clocked bus its data line (a bit = the
    clock's period) at one of its changes, else the busiest net at one of
    its changes (a bit = its bit_time)."""
    tr = copy.deepcopy(tr)
    n, bi, name = nets_by_traffic(tr)[0]
    if n < 4:
        return None, ""
    clk = tr.benches[bi].nets[name]
    d = data_net(tr, bi, name) if CLOCK.search(name) else None
    if d:
        w = 2 * bit_time(clk)
        t0 = anchor(tr, bi, name, rng)
        name = d
    else:
        w = bit_time(clk, envelope=name)
        if clk.times[-2] - clk.times[1] <= 2 * w:
            return None, ""
        # at one of its changes: a random point is mostly idle on a
        # sparse line (IR: 40 ms between frames), where a mark is noise
        t0 = rng.choice([t for t in clk.times[1:-1] if t < clk.times[-2] - w] or [clk.times[1]])
    s = tr.benches[bi].nets[name]
    t1 = t0 + w
    # the level over [t0, t1) inverted (on a carrier, where inverting
    # keeps the carrier: held at the idle level, a mark gone); Signal
    # drops the non-changes
    pts = sorted({t0, t1} | {t for t in s.times})
    if not d and carrier(s, name):
        idle = s.at(0)
        lv = lambda t: idle if t0 <= t < t1 else s.at(t)  # noqa: E731
        how = "held idle"
    else:
        lv = lambda t: s.at(t) ^ (1 if t0 <= t < t1 else 0)  # noqa: E731
        how = "level inverted"
    new = srd_shim.Signal(lv(0), [(t, lv(t)) for t in pts if t > 0])
    tr.benches[bi].nets[name] = new
    return tr, f"{name}: {how} over {t0}..{t1}"


# Mutants that change nothing the standard defines, so a check cannot
# catch them; reported, not gated.
EQUIVALENT = {
    ("spi_targets", "flip"): "about half the transfers are reads: spi_target ignores a read command's address bits "
                             "and MOSI during its data (it answers from read_data), so a flipped MOSI bit there is no error",
}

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
    bad = [r for r in rows if r["kind"] == "gen" and r["tried"] and r["caught"] < (r["tried"] + 1) // 2
           and (r["check"], r["mutation"]) not in EQUIVALENT]
    for (chk, mu), why in EQUIVALENT.items():
        print(f"not gated: {chk} {mu}: {why}")
    for r in bad:
        print(f"WEAK: {r['protocol']} {r['check']} {r['mutation']}: {r['caught']}/{r['tried']}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

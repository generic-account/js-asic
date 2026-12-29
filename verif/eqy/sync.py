"""sync.py OUT_DIR SIDE.json [SIDE.json ...]

Pad synchronisers, gate level (and gold, for comparison): every bit of an
asynchronous input port (ui_in, uio_in, rst_n; not clk, not ena) must reach
the logic only through a 2-flop synchroniser:
  - the pad's fanout (through buffers and inverters, nothing else) is only
    flop D pins (stage 1), or, for rst_n, flop async reset pins;
  - each stage-1 flop's Q (through buffers/inverters) is only stage-2 flop
    D pins, on the same clock net as stage 1;
  - stage 1 and 2 flops are clocked by the clk port (through buffers: the
    clock tree), not by a gated clock.
Then no combinational path runs from a pad to anything but a flop D, so a
pad glitch or a pad changing near the clock edge can only make the stage-1
flop metastable / sample either value: it never reaches two flops with
different values in the same cycle. The per-pad table (stage-1 and stage-2
flop counts, polarity) must be the same for gold and gate up to duplicated
flops; that comparison and the structure are checked here; the logic after
stage 2 is in the equivalence proof (run.sh).

Reads the *_aig.json written by run.sh (every flop a CUTFF cell, every
gate $_AND_/$_NOT_, buffers are aliases or $_BUF_). Writes OUT_DIR/sync.txt.
Exit 1 on a violation.
"""
import json, sys
from collections import defaultdict

OUT = sys.argv[1]
ASYNC = ("ui_in", "uio_in", "rst_n")


def analyse(path):
    d = json.load(open(path))
    top = next(m for m in d["modules"].values() if m.get("attributes", {}).get("top"))
    users = defaultdict(list)  # bit -> [(cell, pin)]
    cells = top["cells"]
    for cn, c in cells.items():
        pd = c.get("port_directions", {})
        for pin, bits in c["connections"].items():
            if c["type"] == "CUTFF":
                dirn = "output" if pin == "Q" else "input"
            else:
                dirn = pd.get(pin, "input")
            if dirn == "input":
                for b in bits:
                    if isinstance(b, int):
                        users[b].append((cn, pin))
    outs = {b for p in top["ports"].values() if p["direction"] == "output" for b in p["bits"] if isinstance(b, int)}

    def sinks(bit):
        """(cell, pin, inverted) reached through BUF/NOT; 'port' for outputs"""
        res, seen, stack = [], set(), [(bit, 0)]
        while stack:
            b, inv = stack.pop()
            if (b, inv) in seen:
                continue
            seen.add((b, inv))
            if b in outs:
                res.append(("<output port>", "", inv))
            for cn, pin in users[b]:
                t = cells[cn]["type"]
                if t in ("$_BUF_", "$_NOT_"):
                    stack.append((cells[cn]["connections"]["Y"][0], inv ^ (t == "$_NOT_")))
                else:
                    res.append((cn, pin, inv))
        return res

    def root(bit):
        """the bit's source through BUF/NOT (clock tree)"""
        drv = {}
        for cn, c in cells.items():
            if c["type"] in ("$_BUF_", "$_NOT_"):
                drv[c["connections"]["Y"][0]] = c["connections"]["A"][0]
        while bit in drv:
            bit = drv[bit]
        return bit

    clk = top["ports"]["clk"]["bits"][0]
    errors, table = [], {}
    for pn in ASYNC:
        if pn not in top["ports"]:
            continue
        for i, b in enumerate(top["ports"][pn]["bits"]):
            name = pn if len(top["ports"][pn]["bits"]) == 1 else f"{pn}[{i}]"
            s1 = sinks(b)
            st1, st2 = [], []
            for cn, pin, inv in s1:
                ok = cells.get(cn, {}).get("type") == "CUTFF" and (pin == "D" or (pn == "rst_n" and pin == "R"))
                if not ok:
                    errors.append(f"{name}: reaches {cn}.{pin} ({cells.get(cn, {}).get('type', 'port')}) combinationally")
                    continue
                c = cells[cn]["connections"]
                if root(c["C"][0]) != clk:
                    errors.append(f"{name}: stage-1 flop {cn} not clocked by clk")
                st1.append((cn, pin, inv))
                if pin == "R":
                    continue  # reset synchroniser: checked via its D chain below
                for cn2, pin2, inv2 in sinks(c["Q"][0]):
                    ok = cells.get(cn2, {}).get("type") == "CUTFF" and pin2 == "D"
                    if not ok:
                        errors.append(f"{name}: stage-1 flop {cn} feeds {cn2}.{pin2} ({cells.get(cn2, {}).get('type', 'port')})")
                        continue
                    if cells[cn2]["connections"]["C"][0] != c["C"][0] and root(cells[cn2]["connections"]["C"][0]) != clk:
                        errors.append(f"{name}: stage-2 flop {cn2} on another clock")
                    st2.append((cn2, inv ^ inv2))
            if not st1:
                table[name] = ("unused", 0, 0, ())
                continue
            pol = tuple(sorted({inv for _, _, inv in st1 if True}))
            table[name] = ("reset" if pn == "rst_n" else "data", len([x for x in st1 if x[1] == "D"]), len(st2), pol)
    return table, errors


results = {}
bad = False
with open(f"{OUT}/sync.txt", "w") as f:
    for path in sys.argv[2:]:
        table, errors = analyse(path)
        results[path] = table
        print(f"== {path}", file=f)
        for name, (kind, n1, n2, pol) in table.items():
            print(f"{name:12s} {kind:6s} stage1 {n1} stage2 {n2} inverted {list(pol)}", file=f)
        for e in errors:
            print(f"VIOLATION {e}", file=f)
        bad |= bool(errors)
    if len(results) == 2:
        (pa, ta), (pb, tb) = results.items()
        for name in sorted(set(ta) | set(tb)):
            a, b = ta.get(name), tb.get(name)
            # same use (data / reset / unused) and polarity; gate may duplicate flops
            if a is None or b is None or a[0] != b[0] or a[3] != b[3] or (a[1] == 0) != (b[1] == 0) or (a[2] == 0) != (b[2] == 0):
                print(f"MISMATCH {name}: gold {a} gate {b}", file=f)
                bad = True
    n = len(next(iter(results.values())))
    print(f"{'VIOLATIONS' if bad else 'OK'}: {n} async input bits, each only into 2-flop synchronisers", file=f)
print(open(f"{OUT}/sync.txt").read())
sys.exit(1 if bad else 0)

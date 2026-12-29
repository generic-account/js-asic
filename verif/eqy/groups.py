"""groups.py CUT.json BITS_PER_GROUP MIN_GROUPS

eqy [partition] merge lines for run.sh: the cut design's output ports
(every one a proof obligation) dealt round-robin into groups of about
BITS_PER_GROUP output bits (at least MIN_GROUPS groups), one eqy
partition each. eqy's own partitioning makes one partition per output bit
(thousands on the chip, each a yosys + sat process): grouping keeps the
process count small; every partition is still a complete combinational
proof of all its outputs."""
import json, re, sys
cut, per, mn = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
d = json.load(open(cut))
top = next(m for m in d["modules"].values() if m.get("attributes", {}).get("top")) if any(
    m.get("attributes", {}).get("top") for m in d["modules"].values()) else next(iter(d["modules"].values()))
outs = sorted(p for p, v in top["ports"].items() if v["direction"] == "output")
bits = sum(len(top["ports"][p]["bits"]) for p in outs)
ng = max(1, min(len(outs), max(mn, -(-bits // per))))
for k in range(ng):
    print("merge /(" + "|".join(re.escape(n) for n in outs[k::ng]) + r")(\.\d+)?/")
print(f"groups.py: {len(outs)} output ports, {bits} bits, {ng} groups", file=sys.stderr)

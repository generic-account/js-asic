"""diag.py RUN_DIR CORR.py [N] -- why corr.py reports signature mismatches:
for each mismatched pair, the unresolved (unpaired / merged / constant)
registers its next-state cones read, counted over the first N pairs."""
import sys, re
OUTD = sys.argv[1]
src = open(sys.argv[2]).read()
head = src[:src.index("# 1. names")]
sys.argv = ["corr.py", OUTD]
ns = {}
exec(head, ns)
G, S = ns["G"], ns["S"]
t = open(OUTD + "/corr.txt").read()
gbyname = {}
for g, f in G.ffs.items():
    gbyname[f["names"][0] if f["names"] else "~" + g] = g
pair = {}
for l in t.split("\n"):
    m = re.match(r"(ff_\d+) gold (\S+) gate (.*?) (INVERTED )?(\S+)$", l)
    if m:
        pair[gbyname[m.group(2)]] = (m.group(3), 1 if m.group(4) else 0)
rp = {s: g for g, (s, p) in pair.items()}
merged = {gbyname[a]: gbyname[b.replace("NOT ", "")] for a, b in re.findall(r"merged gold (\S+) -> (.+)", t)}
const = {gbyname[a] for a in re.findall(r"constant gold (\S+) =", t)}
sig = re.findall(r"SIGNATURE MISMATCH \('([^']+)', '([^']+)'\)", t)
def support(side, bit):
    idx = side.cone([bit])
    srcs = set()
    for k in idx:
        for i in side.order[k][1]:
            if isinstance(i, int) and i not in side.drv and i in side.src:
                srcs.add(side.src[i])
    if isinstance(bit, int) and bit in side.src: srcs.add(side.src[bit])
    return srcs
from collections import Counter
cnt = Counter()
for g, s in sig[:int(sys.argv[3]) if len(sys.argv) > 3 else 400]:
    s = s.replace("\\\\", "\\")
    gs = support(G, G.ffs[g]["d"]); ss = support(S, S.ffs[s]["d"])
    bad = []
    for k in gs:
        if k[0] == "ff":
            if k[1] in merged or k[1] in const: bad.append(("gold-merged/const", G.ffs[k[1]]["names"][:1]))
            elif k[1] not in pair: bad.append(("gold-unpaired", G.ffs[k[1]]["names"][:1]))
    for k in ss:
        if k[0] == "ff" and k[1] not in rp: bad.append(("gate-unpaired", S.ffs[k[1]]["names"][:2]))
    for b in bad: cnt[(b[0], str(b[1]))] += 1
for k, v in cnt.most_common(30): print(v, k)

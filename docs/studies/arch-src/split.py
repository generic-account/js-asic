#!/usr/bin/env python3
"""split.py DIR TOTAL_UM2 SEQ_STAT [BARREL_ML] -- the barrel's area by source site
(area-c.md item 2). DIR has uidmap.exe's barrel.v / barrel.uid and yosys's
fine.json (synth -flatten -noabc: fine gates, each with the barrel.v line
it came from). A fine gate's barrel.v line gives the Hardcaml signal it
computes, the signal's caller id the barrel.ml line that built it.
Sequential cells get their library area (from SEQ_STAT, the real synth's
stat); the rest of TOTAL_UM2 (the real synth's area) is shared out by the
fine gates' weights (AND/OR 1, NOT 0.5, XOR/MUX 2): an estimate, abc
optimises across sites."""
import json, re, sys
from collections import defaultdict

d, total, seqstat = sys.argv[1], float(sys.argv[2]), sys.argv[3]
lines = open(f"{d}/barrel.v").read().split("\n")
uid = {}
names = {}
for l in open(f"{d}/barrel.uid"):
    head, _, fr = l.rstrip("\n").partition("| ")
    h = head.split()
    frames = fr.split()
    uid[h[0]] = frames
    for n in h[2:]:
        names[n] = h[0]

pat = re.compile(r"assign (\w+) =|^\s*(\w+) <=|\.(?:Q|X)\((\w+)\)|^\s*(?:wire|reg)\s*(?:\[[^]]*\]\s*)?(\w+);")
# a reg's data input: the last "R <= X;" of its always block
dpat = re.compile(r"^\s*(\w+) <= (\w+);")
dsrc = {}
for l in lines:
    mm = dpat.match(l)
    if mm:
        dsrc[mm.group(1)] = mm.group(2)
def lhs(n):  # 1-based line
    for k in range(n - 1, min(n + 40, len(lines))):
        m = pat.search(lines[k])
        if m:
            return next(g for g in m.groups() if g)
    return None

# the [r] helpers (create_probed's, Sched's): the frame of their call
# site is lost (inlined), so a reg built there is placed at its data input
helpers = {454, 227}
def site(name, depth=0):
    n = site0(name)
    if n in helpers and depth < 4 and name in dsrc:
        return site(dsrc[name], depth + 1)
    return n
def site0(name):
    u = name[1:] if name and re.fullmatch(r"_\d+", name) else names.get(name)
    fr = uid.get(u, [])
    bl = [(f.split(":")[0], int(f.split(":")[1])) for f in fr]
    for f, n in bl:
        if f.endswith("barrel.ml") and 189 <= n < 271:
            return n
    for f, n in bl:
        if f.endswith("barrel.ml") and 452 <= n < 1123:
            return n
    for f, n in bl:
        if f.endswith("barrel.ml"):
            return n
    return -1

# categories: barrel.ml line ranges (create_probed's sections)
cats = [
    (509, 510, "pick: per-thread reads (pc, flags, T, LR, ~on, pages; call site inlined)"),
    (1123, 1124, "create (call site inlined)"),
    (189, 271, "slot table + issue (Sched)"),
    (452, 471, "time base, host prog staging"),
    (471, 472, "slot table + issue (Sched)"),
    (472, 502, "host prog write, contexts decl"),
    (502, 515, "host tables: pages, CRC polys (latches)"),
    (515, 524, "per-thread T reached (sticky compare)"),
    (524, 547, "event source mux (ports/chans/cond)"),
    (548, 577, "F: ~on fire check, next PC mux"),
    (577, 578, "decode (Bdecode.decode)"),
    (579, 595, "register file (latches, write, read muxes)"),
    (595, 598, "D->X control regs (decoded fields)"),
    (598, 620, "operand forwarding + a32x/bx regs"),
    (620, 642, "X: flags, port/cond operand picks, cond"),
    (642, 694, "ALU (adder, shifters, mask, res mux)"),
    (694, 708, "flags update, branch compare"),
    (708, 754, "X: port/chan blocking, OUTC stash, next PC"),
    (754, 761, "context write banks (flags, T, LR, ~on src/vec data)"),
    (761, 783, "hazards / accept / replay control"),
    (783, 817, "per-thread contexts (PC, run, flags, T, LR, ~on entries)"),
    (818, 835, "data memory / channel request"),
    (835, 967, "W: port bus (AT guard, item fields, cond cmd, stash)"),
    (967, 986, "X result mux + CRC steps 1-4"),
    (986, 1012, "W: RF write, CRC steps 5-8"),
    (1012, 1123, "host read back"),
]
def cat(n):
    for a, b, c in cats:
        if a <= n < b:
            return c
    return f"other: barrel.ml:{n}" if n > 0 else "other: no site"

w = {"$_AND_": 1, "$_OR_": 1, "$_NOT_": 0.5, "$_XOR_": 2, "$_XNOR_": 2, "$_MUX_": 2}
seq_area = {}
for l in open(seqstat):
    mm = re.match(r"\s+(\d+)\s+([0-9.E+-]+)\s+(sg13cmos5l_\w+)", l)
    if mm:
        seq_area[mm.group(3)] = float(mm.group(2)) / int(mm.group(1))
ff = seq_area["sg13cmos5l_dfrbpq_1"]
cells = list(json.load(open(f"{d}/fine.json"))["modules"]["barrel"]["cells"].values())
def ln_of(c):
    src = c["attributes"].get("src", "").split("|")[0]
    return int(src.split(":")[1].split(".")[0]) if src.startswith("barrel.v:") else 0
cs = {}
for c in cells:
    l = ln_of(c)
    if l not in cs:
        cs[l] = site(lhs(l)) if l else -1
    c["site"] = cs[l]
# cells without a src (made by yosys passes) or a site: the site of a
# neighbour (a load of their output, else a driver), repeated until stable
drv = {}; loads = defaultdict(list)
for i, c in enumerate(cells):
    for pn, bits in c["connections"].items():
        for b in bits:
            if c["port_directions"].get(pn) == "output": drv[b] = i
            else: loads[b].append(i)
unres0 = sum(1 for c in cells if c["site"] == -1)
for _ in range(50):
    ch = 0
    for c in cells:
        if c["site"] != -1: continue
        outs = [b for pn, bits in c["connections"].items() if c["port_directions"].get(pn) == "output" for b in bits]
        ins = [b for pn, bits in c["connections"].items() if c["port_directions"].get(pn) != "output" for b in bits]
        nb = [j for b in outs for j in loads[b]] + [drv[b] for b in ins if b in drv]
        for j in nb:
            if cells[j]["site"] != -1:
                c["site"] = cells[j]["site"]; ch += 1; break
    if not ch: break
comb = defaultdict(float); seq = defaultdict(float); nseq = defaultdict(int); line_comb = defaultdict(float); line_seq = defaultdict(float)
for c in cells:
    t = c["type"]; s = c["site"]; k = cat(s)
    if t.startswith("$_DFF"):
        seq[k] += ff; nseq[k] += 1; line_seq[s] += ff
        if "E" in t.split("_")[2]:
            comb[k] += 2; line_comb[s] += 2
    elif t.startswith("sg13cmos5l_"):
        a = seq_area.get(t, 9.07)  # and2_1 (the clock gates' and)
        seq[k] += a; nseq[k] += t != "sg13cmos5l_and2_1"; line_seq[s] += a
    else:
        comb[k] += w.get(t, 1); line_comb[s] += w.get(t, 1)
seqt = sum(seq.values()); wt = sum(comb.values())
scale = (total - seqt) / wt
print(f"total {total:.0f} um2: sequential (flops, latches, clock gates) {seqt:.0f}, combinational {total - seqt:.0f} shared by weight ({wt:.0f} units, {scale:.2f} um2 each); cells without a site {unres0}, after the neighbour pass {sum(1 for c in cells if c['site'] == -1)}")
print(f"{'part (barrel.ml lines)':66s} {'um2':>7s} {'seq':>6s} {'comb':>6s} {'regs':>5s} {'%':>5s}")
lr = defaultdict(list)
for a, b, c in cats:
    lr[c].append(f"{a}-{b - 1}" if b - 1 > a else f"{a}")
lr = {c: ", ".join(v) for c, v in lr.items()}
for k in sorted(set(comb) | set(seq), key=lambda k: -(seq[k] + comb[k] * scale)):
    a = seq[k] + comb[k] * scale
    print(f"{k + ' (' + lr.get(k, '-') + ')':66s} {a:7.0f} {seq[k]:6.0f} {comb[k] * scale:6.0f} {nseq[k]:5d} {100 * a / total:5.1f}")
src = open(sys.argv[4]).read().split("\n") if len(sys.argv) > 4 else None
print("\nby barrel.ml line (um2, seq + comb est.)")
tot = {s: line_seq[s] + line_comb[s] * scale for s in set(line_seq) | set(line_comb)}
for s, v in sorted(tot.items(), key=lambda x: -x[1]):
    txt = src[s - 1].strip()[:70] if src and s > 0 else ""
    print(f"  {s:5d} {v:7.0f}  {txt}")

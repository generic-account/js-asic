"""pnr_standin.py IN.v OUT.v LIB.lib [SEED]

Stand-in for a LibreLane post-PnR netlist (until a real run exists): take a
synthesized flat netlist and do to it what PnR does, without changing logic:
  - clock tree: the net `clk` and every clock-gate output (nets on the X pin
    of the and2 instances named the_sg13cmos5l_and2_1*) are re-driven
    through buffer trees (buf_16 root, buf_8 leaves; loads moved to
    clknet_* nets), like CTS;
  - repair_design-style buffers on ~2% of the other multi-fanout nets: half
    with the loads moved to a new net (driver keeps the name), half with the
    driver moved to a new net (the buffer drives the original name);
  - resizing: some and2_1 -> and2_2, dfrbpq_1 -> dfrbpq_2, latch instances
    untouched (dlhrq has one size);
  - physical-only cells: fill_*, decap_*, antennanp diodes on some nets;
  - power pins: .VDD(VPWR) .VSS(VGND) on every instance, VPWR/VGND inout
    ports on the top module (the pnl.v form).
Deterministic for a given SEED (default 1).
"""
import random, re, sys

src, dst, lib = sys.argv[1], sys.argv[2], sys.argv[3]
rnd = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 1)

outputs = {}
ltext = open(lib).read()
for m in re.finditer(r'\bcell\s*\(\s*"?([A-Za-z0-9_]+)"?\s*\)(.*?)(?=\bcell\s*\(|\Z)', ltext, re.S):
    outs = set(re.findall(r'\bpin\s*\(\s*"?(\w+)"?\s*\)\s*\{[^{}]*?direction\s*:\s*"?output', m.group(2)))
    outputs[m.group(1)] = outs
# macro outputs (only needed so their pins are not mistaken for loads)
MACRO_OUT = re.compile(r'^(A_DOUT|B_DOUT|A_BIST_DOUT|B_BIST_DOUT)')

text = open(src).read()
stmts = text.split(';')
inst_re = re.compile(r'^(\s*)(\\?[A-Za-z_][\w$]*)\s+(\\\S+\s|[A-Za-z_][\w$]*(?:\[\d+\])?)\s*\((.*)\)\s*$', re.S)
conn_re = re.compile(r'\.(\w+)\s*\(\s*(\\\S+\s|[A-Za-z_][\w$]*(?:\s*\[\s*\d+\s*\])?)\s*\)')

insts = []   # [index, ctype, name, [(pin, net)]]
for i, s in enumerate(stmts):
    m = inst_re.match(s)
    if not m or m.group(2) in ("module", "input", "output", "inout", "wire", "assign", "reg"):
        continue
    conns = [(c.group(1), c.group(2).strip()) for c in conn_re.finditer(m.group(4))]
    insts.append([i, m.group(2), m.group(3).strip(), conns])

def is_out(ctype, pin):
    if ctype in outputs:
        return pin in outputs[ctype]
    return bool(MACRO_OUT.match(pin))

drivers, loads = {}, {}
for k, (i, ct, nm, conns) in enumerate(insts):
    for j, (p, n) in enumerate(conns):
        (drivers if is_out(ct, p) else loads).setdefault(n, []).append((k, j))

new_stmts, new_wires = [], []
cnt = {"buf": 0, "clkbuf": 0, "resize": 0, "fill": 0, "antenna": 0}
def wire(n):
    new_wires.append(n); return n
def add(ct, nm, conns):
    new_stmts.append(f"\n  {ct} {nm} (" + ", ".join(f".{p}({n} )" if n.startswith("\\") else f".{p}({n})" for p, n in conns) + ")")
def set_net(k, j, n):
    p, _ = insts[k][3][j]; insts[k][3][j] = (p, n)

# clock trees
cg = [n for (i, ct, nm, conns) in insts if nm.startswith("the_sg13cmos5l_and2_1")
      for (p, n) in conns if p == "X"]
for t, root in enumerate(["clk"] + cg):
    ls = loads.get(root, [])
    if not ls:
        continue
    top = wire(f"clknet_{t}_root")
    add("sg13cmos5l_buf_16", f"clkbuf_{t}_root", [("A", root), ("X", top)])
    nleaf = max(1, min(8, len(ls) // 8))
    leaves = []
    for q in range(nleaf):
        ln = wire(f"clknet_{t}_{q}")
        add("sg13cmos5l_buf_8", f"clkbuf_{t}_{q}", [("A", top), ("X", ln)])
        leaves.append(ln)
    for z, (k, j) in enumerate(ls):
        set_net(k, j, leaves[z % nleaf])
    cnt["clkbuf"] += nleaf + 1
clocky = {"clk", *cg}

# data buffers
cands = [n for n, ls in loads.items() if len(ls) >= 2 and n in drivers and n not in clocky]
rnd.shuffle(cands)
for z, n in enumerate(cands[: max(10, len(cands) // 50)]):
    nn = wire(f"net{z}")
    if z % 2 == 0:   # loads to the new net
        add("sg13cmos5l_buf_2", f"rebuffer{z}", [("A", n), ("X", nn)])
        for (k, j) in loads[n]:
            set_net(k, j, nn)
    else:            # driver to the new net, buffer drives the original name
        add("sg13cmos5l_buf_4", f"split{z}", [("A", nn), ("X", n)])
        for (k, j) in drivers[n]:
            set_net(k, j, nn)
    cnt["buf"] += 1

# resizing
for it in insts:
    if it[1] in ("sg13cmos5l_and2_1", "sg13cmos5l_dfrbpq_1") and rnd.random() < 0.1:
        it[1] = it[1][:-1] + "2"; cnt["resize"] += 1

# physical-only cells
for z in range(200):
    add(rnd.choice(["sg13cmos5l_fill_1", "sg13cmos5l_fill_2", "sg13cmos5l_decap_4", "sg13cmos5l_decap_8"]), f"FILLER_{z}", [])
    cnt["fill"] += 1
for z, n in enumerate(rnd.sample(sorted(drivers), 50)):
    add("sg13cmos5l_antennanp", f"ANTENNA_{z}", [("A", n)])
    cnt["antenna"] += 1

# rebuild
for (i, ct, nm, conns) in insts:
    ind = inst_re.match(stmts[i]).group(1)
    stmts[i] = f"{ind}{ct} {nm} (" + ", ".join(f".{p}({n} )" if n.startswith("\\") else f".{p}({n})" for p, n in conns) + ")"
end = max(i for i, s in enumerate(stmts) if "endmodule" in s)
decl = "".join(f"\n  wire {w}" + ";" for w in new_wires)
body = ";".join(new_stmts) + ";\n"
stmts[end] = decl + body + stmts[end]
out = ";".join(stmts)
# power pins
out = re.sub(r'(\n\s*sg13cmos5l_\w+\s+\S+\s*\()', r'\1.VDD(VPWR), .VSS(VGND), ', out)
out = out.replace(".VDD(VPWR), .VSS(VGND), )", ".VDD(VPWR), .VSS(VGND))")
out = re.sub(r'(module\s+\w+\s*\()', r'\1\n    VPWR,\n    VGND,', out, count=1)
out = re.sub(r'(module\s+\w+\s*\([^;]*\);)', r'\1\n  inout VPWR;\n  inout VGND;', out, count=1)
open(dst, "w").write(out)
print("pnr_standin:", ", ".join(f"{k} {v}" for k, v in cnt.items()))
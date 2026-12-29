"""prep_netlist.py IN.v OUT.v LIB.lib [MACRO.lib ...]

Normalise a flat gate netlist (yosys, or LibreLane final/nl or final/pnl)
for the equivalence check, without touching logic:
  - drop instances of physical-only cells (fill, decap, antenna diodes,
    tap/welltie, sighold): cells whose liberty pins carry no function, or
    with no output pin; they are listed by type in the log;
  - drop power/ground connections (.VDD/.VSS/.VPWR/.VGND/.VPB/.VNB) and the
    power ports/nets of the module itself (pnl.v);
  - fail on any instance whose cell type is neither in the liberty files nor
    a module defined in the netlist.
Statements are split at ';' (identifiers with ';' are not supported).
"""
import os, re, sys
from collections import Counter

src, dst, libs = sys.argv[1], sys.argv[2], sys.argv[3:]
POWER = {"VDD", "VSS", "VPWR", "VGND", "VPB", "VNB", "VDDPE", "VDDCE", "VSSE",
         "VDD!", "VSS!", "VDDARRAY!"}  # the SRAM macros' pins are escaped: .\VDD! (VPWR)

# cell -> has an output pin with a function (or is a sequential/macro cell)
known, logical = set(), set()
for lib in libs:
    text = open(lib).read()
    for m in re.finditer(r'\bcell\s*\(\s*"?([A-Za-z0-9_]+)"?\s*\)', text):
        known.add(m.group(1))
    # a cell is logical if any pin has direction output
    for m in re.finditer(r'\bcell\s*\(\s*"?([A-Za-z0-9_]+)"?\s*\)(.*?)(?=\bcell\s*\(|\Z)', text, re.S):
        if re.search(r'direction\s*:\s*"?output', m.group(2)):
            logical.add(m.group(1))
# blackbox modules of the design itself (bchip_noports' ports), from run.sh
extra = set(os.environ.get("PREP_EXTRA_CELLS", "").split())
known |= extra; logical |= extra
physical = known - logical

text = open(src).read()
text = re.sub(r'/\*.*?\*/', '', text, flags=re.S)
text = re.sub(r'//[^\n]*', '', text)
modules = set(re.findall(r'\bmodule\s+(\\?\S+?)\s*[(;#]', text))

dropped, kept, power_conns = Counter(), Counter(), 0
out = []
inst_re = re.compile(r'^\s*(\\?[A-Za-z_][\w$]*)\s+(#\s*\(.*?\)\s*)?(\\\S+|[A-Za-z_][\w$]*(?:\[\d+\])?)\s*\((.*)\)\s*$', re.S)
KEYWORDS = {"module", "endmodule", "input", "output", "inout", "wire", "reg", "assign", "supply0", "supply1", "tri", "parameter", "localparam"}
for stmt in text.split(';'):
    s = stmt.strip()
    if not s:
        out.append(stmt); continue
    head = s.split()[0]
    if head == "endmodule" or s.startswith("endmodule"):
        out.append(stmt); continue
    if head in ("input", "output", "inout", "wire", "supply0", "supply1"):
        # drop declarations of power nets
        names = re.sub(r'^(input|output|inout|wire|supply0|supply1)\s*(\[[^\]]*\])?', '', s).replace(',', ' ').split()
        if names and all(n in POWER for n in names):
            power_conns += 1
            out.append("")
            continue
        out.append(stmt); continue
    if head == "module":
        # remove power ports from the port list
        m = re.match(r'(\s*module\s+\S+\s*\()(.*)(\)\s*)$', stmt, re.S)
        if m:
            ports = [p for p in m.group(2).split(',') if p.strip() not in POWER]
            stmt = m.group(1) + ','.join(ports) + m.group(3)
        out.append(stmt); continue
    if head in KEYWORDS:
        out.append(stmt); continue
    m = inst_re.match(s)
    if not m:
        out.append(stmt); continue
    ctype = m.group(1)
    if ctype not in known and ctype not in modules:
        sys.exit(f"prep_netlist: unknown cell type {ctype} (instance {m.group(3)})")
    if ctype in physical:
        dropped[ctype] += 1
        out.append("")
        continue
    conns = m.group(4)
    new = []
    for c in re.split(r',(?=\s*\.)', conns):
        pm = re.match(r'\s*\.\s*\\?([\w!]+)\s*\(', c)
        if pm and pm.group(1) in POWER:
            power_conns += 1
            continue
        new.append(c)
    kept[ctype] += 1
    params = m.group(2) or ""
    out.append(f"\n  {ctype} {params}{m.group(3)} ({','.join(new)})")

open(dst, "w").write(';'.join(out))
print(f"prep_netlist: {src}")
print(f"  kept {sum(kept.values())} instances of {len(kept)} cell types")
print(f"  dropped {sum(dropped.values())} physical-only instances: " +
      (", ".join(f"{k} {v}" for k, v in sorted(dropped.items())) or "none"))
print(f"  dropped {power_conns} power connections/declarations")
bufs = sum(v for k, v in kept.items() if re.search(r'_(buf|dlygate)', k))
print(f"  buffer/delay cells (kept, modelled as logic): {bufs}")
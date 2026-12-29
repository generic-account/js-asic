"""mutate.py IN.v OUT.v [FROM [TO [N|INSTANCE]]]

Make a one-gate mutant of a gate netlist: retype one instance of cell FROM
(default sg13cmos5l_and2_1) to TO (default sg13cmos5l_or2_1; must have the
same pin names). Picks the N-th instance (default: the middle one), or the
instance with the given name. Prints the mutated instance. The equivalence
check must then fail (verif/e2e_hw/eqy/mutant.sh).
"""
import re, sys
src, dst = sys.argv[1], sys.argv[2]
frm = sys.argv[3] if len(sys.argv) > 3 else "sg13cmos5l_and2_1"
to = sys.argv[4] if len(sys.argv) > 4 else "sg13cmos5l_or2_1"
sel = sys.argv[5] if len(sys.argv) > 5 else None
text = open(src).read()
hits = list(re.finditer(r'(?m)^(\s*)' + re.escape(frm) + r'(\s+)(\\\S+|[\w$\[\]]+)(\s*\()', text))
if not hits:
    sys.exit(f"mutate: no {frm} instance in {src}")
if sel is None:
    h = hits[len(hits) // 2]
elif sel.isdigit():
    h = hits[int(sel)]
else:
    named = [x for x in hits if x.group(3) == sel]
    if not named:
        sys.exit(f"mutate: no {frm} instance named {sel}")
    h = named[0]
start = h.start() + len(h.group(1))
text = text[:start] + to + text[start + len(frm):]
open(dst, "w").write(text)
end = text.find(";", start)
print(f"mutate: {frm} -> {to} at instance {h.group(3)} ({len(hits)} candidates):")
print(text[start:end + 1])
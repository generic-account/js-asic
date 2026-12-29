"""cex.py TRACE.vcd -- the outputs whose gold and gate values differ in an
eqy sat counterexample (the __po_<name>__assert.okay signals that are 0)."""
import re, sys
ids, vals = {}, {}
for line in open(sys.argv[1]):
    m = re.match(r'\$var wire \d+ (\S+) \\?(\S+) \$end', line)
    if m:
        ids.setdefault(m.group(1), []).append(m.group(2)); continue
    m = re.match(r'b?([01xz]+)\s*(\S+)$', line.strip())
    if m and m.group(2) in ids and m.group(2) not in vals:
        vals[m.group(2)] = m.group(1)
    elif len(line.strip()) >= 2 and line[0] in '01xz' and line.strip()[1:] in ids and line.strip()[1:] not in vals:
        vals[line.strip()[1:]] = line[0]
byname = {n: vals.get(i) for i, ns in ids.items() for n in ns}
for n, v in sorted(byname.items()):
    if n.endswith('__assert.okay') and v == '0':
        b = n[len('__po_'):-len('__assert.okay')]
        print(b, 'gold', byname.get(f'__po_{b}__gold'), 'gate', byname.get(f'__po_{b}__gate'))

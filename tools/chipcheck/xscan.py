#!/usr/bin/env python3
"""xscan.py VCD VERILOG [FROM_NS]: signals of an Icarus VCD that hold an x/z bit at
the end, or at any time after FROM_NS (default: the end only), with the
time each last became x-free (or 'end' if x at the end)."""
import sys
ids = {}; scope = []; val = {}; xs_after = {}
import re
t0 = int(sys.argv[3]) if len(sys.argv) > 3 else None
# state only: the top's regs and the latch cells' Q
regs = set('dut.' + n for n in re.findall(r'^\s*reg\s+(?:\[[^]]*\]\s*)?(\w+);', open(sys.argv[2]).read(), re.M))
def state(n):
    return n in regs or (n.startswith('dut.the_sg13cmos5l_dl') and n.endswith('.Q')) or n.endswith('dr_r') or n.endswith('dr_a_r') or n.endswith('dr_b_r')
t = 0
with open(sys.argv[1]) as f:
    hdr = True
    for line in f:
        s = line.split()
        if not s: continue
        if hdr:
            if s[0] == '$scope': scope.append(s[2])
            elif s[0] == '$upscope': scope.pop()
            elif s[0] == '$var': ids.setdefault(s[3], []).append('.'.join(scope[1:] + [s[4]]))
            elif s[0] == '$enddefinitions': hdr = False
            continue
        c = s[0]
        if c[0] == '#': t = int(c[1:]); continue
        if c[0] in 'br': v, i = c[1:], s[1]
        elif c[0] in '01xzXZ': v, i = c[0], c[1:]
        else: continue
        val[i] = v
        if t0 is not None and t >= t0 and any(ch in 'xzXZ' for ch in v) and any(state(n) for n in ids.get(i, [])):
            xs_after.setdefault(i, t)
end = [n for i, v in val.items() if any(ch in 'xzXZ' for ch in v) for n in ids.get(i, []) if state(n)]
print('x at end: %d signals' % len(end))
for n in sorted(end)[:80]: print('  ', n)
if t0 is not None:
    print('x at some time after %d: %d signals' % (t0, len(xs_after)))
    for i, tt in sorted(xs_after.items(), key=lambda x: x[1])[:40]: print('  ', tt, ids[i][:2])

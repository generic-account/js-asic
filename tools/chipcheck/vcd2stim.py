#!/usr/bin/env python3
"""vcd2stim.py VCD OUT: the top ports of an e2e Cyclesim VCD (Hardcaml.Vcd)
one line per rising clock edge: ui_in uio_in rst_n uo_out uio_out uio_oe (hex)."""
import sys
ids = {}
want = {'ui_in', 'uio_in', 'rst_n', 'uo_out', 'uio_out', 'uio_oe', 'clock'}
scope = None
val = {}
rows = []
with open(sys.argv[1]) as f:
    hdr = True
    t = 0
    rise = False
    for line in f:
        s = line.split()
        if not s:
            continue
        if hdr:
            if s[0] == '$scope':
                scope = s[2]
            elif s[0] == '$var' and scope in ('inputs', 'outputs') and s[4] in want:
                ids[s[3]] = s[4]
            elif s[0] == '$enddefinitions':
                hdr = False
            continue
        c = s[0]
        if c[0] == '#':
            if rise:
                rows.append(dict(val))
            rise = False
            t = int(c[1:])
            continue
        if c[0] == 'b':
            v, i = c[1:], s[1]
        elif c[0] in '01xz' and len(c) > 1:
            v, i = c[0], c[1:]
        else:
            continue
        n = ids.get(i)
        if n is None:
            continue
        val[n] = v
        if n == 'clock' and v == '1':
            rise = True
if rise:
    rows.append(dict(val))
def h(v):
    try:
        return '%02x' % int(v, 2)
    except ValueError:
        return 'xx'
with open(sys.argv[2], 'w') as o:
    for r in rows:
        o.write(' '.join(h(r.get(k, 'x')) for k in ['ui_in', 'uio_in', 'rst_n', 'uo_out', 'uio_out', 'uio_oe']) + '\n')
print(len(rows), 'cycles')

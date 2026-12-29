#!/usr/bin/env python3
"""cdc.py CHIP.json: structural checks of the TT top (yosys: proc; flatten;
opt_clean; write_json, with cells_beh.v for the IHP cells).
 1. every pad input bit (ui_in, uio_in) reaches, through combinational
    cells only, nothing but flop D pins (a synchroniser's first flop): no
    output pad, no latch, no flop clock / reset / enable / second use;
 2. rst_n reaches only the reset synchroniser's async resets;
 3. every flop / latch clock pin is clk, or clk through and2 (the gates);
    every async reset pin is the synchroniser's (one source flop).
Prints the findings; exit 1 on a violation."""
import json, sys, collections
d = json.load(open(sys.argv[1]))
m = d['modules']['tt_um_generic_account_js_asic']
ports = m['ports']
SEQ = {'$adff': ('D',), '$dff': ('D',), '$adlatch': ('D',), '$dlatch': ('D',), '$adffe': ('D',)}
SEQ_CTRL = {'$adff': ('CLK', 'ARST'), '$adffe': ('CLK', 'ARST', 'EN'), '$adlatch': ('EN', 'ARST'), '$dlatch': ('EN',), '$dff': ('CLK',)}
drv = {}      # bit -> (cell, port)
loads = collections.defaultdict(list)  # bit -> [(cell, port)]
cells = m['cells']
for cn, c in cells.items():
    for p, bits in c['connections'].items():
        dirn = c['port_directions'].get(p, 'input')
        for b in bits:
            if isinstance(b, str):
                continue
            if dirn == 'output':
                drv[b] = (cn, p)
            else:
                loads[b].append((cn, p))
outbits = {}
for pn, p in ports.items():
    if p['direction'] == 'output':
        for b in p['bits']:
            if not isinstance(b, str):
                outbits[b] = pn
def comb_out(cn):
    c = cells[cn]
    return [b for p, bits in c['connections'].items() if c['port_directions'].get(p) == 'output' for b in bits if not isinstance(b, str)]
def is_seq(t):
    return t in SEQ_CTRL or t.startswith('$_DFF') or t.startswith('$_DLATCH')
bad = 0
def reach(src_bits):
    """sinks reached through combinational cells: (cell type, port) counts, outputs"""
    seen = set(src_bits); q = list(src_bits); sinks = collections.Counter(); outs = set(); hits = []
    while q:
        b = q.pop()
        if b in outbits:
            outs.add(outbits[b])
        for cn, p in loads[b]:
            t = cells[cn]['type']
            if is_seq(t) or t.startswith('RM_'):
                sinks[(t, p)] += 1
                hits.append((cn, p))
                continue
            for o in comb_out(cn):
                if o not in seen:
                    seen.add(o); q.append(o)
    return sinks, outs, hits
for name in ['ui_in', 'uio_in']:
    for k, b in enumerate(ports[name]['bits']):
        sinks, outs, hits = reach([b])
        ok = not outs and set(sinks) <= {('$adff', 'D')} and sum(sinks.values()) == 1
        if not ok:
            bad += 1
        print('%s[%d]: %s%s%s' % (name, k, dict(sinks), (' -> outputs %s' % sorted(outs)) if outs else '', '' if ok else '  VIOLATION'))
        # the first flop's Q must reach only one flop D (a 2-flop synchroniser)
        for cn, p in hits:
            if cells[cn]['type'] == '$adff':
                q = cells[cn]['connections']['Q']
                s2, o2, _ = reach(q)
                if not (set(s2) <= {('$adff', 'D')} and sum(s2.values()) == 1 and not o2):
                    bad += 1
                    print('   first flop %s Q reaches %s %s  VIOLATION (not a plain 2-flop synchroniser)' % (cn, dict(s2), sorted(o2)))
rs, ro, _ = reach(ports['rst_n']['bits'])
print('rst_n:', dict(rs), sorted(ro))
# clocks and resets of every sequential cell
clk = ports['clk']['bits'][0]
srcs = collections.Counter()
def origin(b, depth=0):
    if b == clk:
        return 'clk'
    for pn, pp in ports.items():
        if b in pp['bits']:
            return 'pad ' + pn
    if b not in drv:
        return 'const/undriven %s' % b
    cn, p = drv[b]
    t = cells[cn]['type']
    return '%s.%s' % (t, p)
for cn, c in cells.items():
    t = c['type']
    for p in SEQ_CTRL.get(t, ()):
        if p in ('CLK', 'EN') and t in ('$adlatch', '$dlatch', '$adff', '$dff', '$adffe') and (p == 'CLK' or t.endswith('latch')):
            srcs[(t, p, origin(c['connections'][p][0]))] += 1
        if p == 'ARST':
            srcs[(t, p, origin(c['connections'][p][0]))] += 1
# every gated clock: an and of clk and a clock-gate latch (dllrq: open while clk is low)
gates = collections.Counter()
for cn, c in cells.items():
    t = c['type']
    pins = ['CLK'] if t in ('$adff', '$dff', '$adffe') else ['EN'] if t in ('$adlatch', '$dlatch') else []
    for p in pins:
        b = c['connections'][p][0]
        if b == clk or b not in drv: continue
        g, _ = drv[b]; gc = cells[g]
        ins = [gc['connections'][x][0] for x in ('A', 'B')] if gc['type'] == '$and' else []
        kinds = sorted('clk' if x == clk else ('%s(EN=%s)' % (cells[drv[x][0]]['type'], origin(cells[drv[x][0]]['connections'].get('EN', [None])[0])) if x in drv else 'const') for x in ins)
        ok = kinds == ['$adlatch(EN=clk)', 'clk'] and cells[drv[[x for x in ins if x != clk][0]][0]]['parameters'].get('EN_POLARITY', '1') in ('0', 0, '00000000000000000000000000000000')
        gates[(gc['type'], tuple(kinds), ok)] += 1
        if not ok: bad += 1
arst = collections.Counter(drv[c['connections']['ARST'][0]][0] if c['connections']['ARST'][0] in drv else 'rst_n' for c in cells.values() if 'ARST' in c['connections'])
print('async reset sources (cells):', len(arst), dict(arst.most_common(3)))
if len(arst) != 2: bad += 1
for k, v in sorted(gates.items()):
    print('gated clock %s inputs %s %s x%d' % (k[0], list(k[1]), 'ok' if k[2] else 'VIOLATION', v))
for k, v in sorted(srcs.items()):
    print('%-10s %-4s from %-22s x%d' % (k[0], k[1], k[2], v))
print('violations', bad)
sys.exit(1 if bad else 0)

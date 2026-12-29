#!/usr/bin/env python3
"""loops.py CHIP.json: combinational loops of the flattened chip (yosys
write_json, cells_beh.v for the IHP cells). A loop through combinational
cells only is a real loop; one that also passes a latch (D->Q while it is
open) is reported apart, with the latch kinds on it, for review: a loop
through a clock gate's enable latch (open while clk is low) and a data
latch it opens (open while clk is high) is never closed at once.
Exit 1 if a purely combinational loop exists."""
import json, sys, collections
sys.setrecursionlimit(1000000)
d = json.load(open(sys.argv[1]))
m = d['modules']['tt_um_generic_account_js_asic']
cells = m['cells']
loads = collections.defaultdict(list)
for cn, c in cells.items():
    for p, bits in c['connections'].items():
        if c['port_directions'].get(p) != 'output':
            for b in bits:
                if not isinstance(b, str): loads[b].append((cn, p))
def outs(cn):
    c = cells[cn]
    return [b for p, bits in c['connections'].items() if c['port_directions'].get(p) == 'output' for b in bits if not isinstance(b, str)]
def graph(through_latch):
    g = collections.defaultdict(set)
    for cn, c in cells.items():
        t = c['type']
        if t in ('$adff', '$dff', '$adffe', '$dffe') or t.startswith('RM_'):
            continue
        if t in ('$adlatch', '$dlatch') and not through_latch:
            continue
        ins = [b for p, bits in c['connections'].items() if c['port_directions'].get(p) != 'output' and (t not in ('$adlatch', '$dlatch') or p in ('D', 'EN')) for b in bits if not isinstance(b, str)]
        for o in outs(cn):
            for i in ins:
                g[i].add(o)
    return g
def sccs(g):
    idx = {}; low = {}; st = []; on = set(); res = []; n = [0]
    nodes = set(g) | {v for vs in g.values() for v in vs}
    for s in nodes:
        if s in idx: continue
        stack = [(s, iter(g.get(s, ())))]; idx[s] = low[s] = n[0]; n[0] += 1; st.append(s); on.add(s)
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is None:
                stack.pop()
                if stack: low[stack[-1][0]] = min(low[stack[-1][0]], low[v])
                if low[v] == idx[v]:
                    comp = []
                    while True:
                        x = st.pop(); on.discard(x); comp.append(x)
                        if x == v: break
                    if len(comp) > 1: res.append(comp)
            elif w not in idx:
                idx[w] = low[w] = n[0]; n[0] += 1; st.append(w); on.add(w); stack.append((w, iter(g.get(w, ()))))
            elif w in on:
                low[v] = min(low[v], idx[w])
    return res
pure = sccs(graph(False))
print('purely combinational loops:', len(pure))
lat = sccs(graph(True))
bitlatch = {}
for cn, c in cells.items():
    if c['type'] in ('$adlatch', '$dlatch'):
        for b in c['connections']['Q']: bitlatch[b] = cn
print('loops through latches:', len(lat), 'sizes', sorted(len(x) for x in lat)[-5:])
for comp in lat:
    ls = sorted({bitlatch[b] for b in comp if b in bitlatch})
    kinds = collections.Counter('dllrq (gate enable, open clk low)' if 'dllrq' in x else 'dlhrq (data, open gclk high)' if 'dlhrq' in x else 'other' for x in ls)
    print('  loop of %d bits; latches on it: %s' % (len(comp), dict(kinds)))
    if not any('dllrq' in x for x in ls) or not any('dlhrq' in x for x in ls):
        print('  REVIEW: this loop does not pass both latch phases')
sys.exit(1 if pure else 0)

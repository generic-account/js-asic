# vcd.py FILE PATTERN... : print signals whose name matches any regex, per time step
import sys, re
f, pats = sys.argv[1], [re.compile(p) for p in sys.argv[2:]]
ids = {}; scope=[]; vals = {}; t = None; rows = []
cur = {}
for line in open(f):
    l = line.split()
    if not l: continue
    if l[0] == '$scope': scope.append(l[2])
    elif l[0] == '$upscope': scope.pop()
    elif l[0] == '$var':
        name = l[4]
        full = '.'.join(scope[1:] + [name])
        if any(p.search(full) for p in pats) and len(scope) <= 3:
            ids.setdefault(l[3], []).append(full)
    elif l[0].startswith('#'):
        if t is not None: rows.append((t, dict(cur)))
        t = int(l[0][1:])
    elif l[0][0] in 'b':
        if l[1] in ids:
            v = l[0][1:]
            for n in ids[l[1]]: cur[n] = hex(int(v.replace('x','0').replace('z','0'), 2)) if len(v) > 1 else v
    elif l[0][0] in '01xz' and len(l)==1:
        k = l[0][1:]
        if k in ids:
            for n in ids[k]: cur[n] = l[0][0]
rows.append((t, dict(cur)))
names = sorted({n for _, d in rows for n in d})
for n in names:
    print(f"{n[-40:]:>40} " + " ".join(f"{str(d.get(n,'-')):>6}" for _, d in rows))

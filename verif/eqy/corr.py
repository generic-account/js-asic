"""corr.py OUT_DIR

Register correspondence and cut construction for the equivalence check.

Reads (from OUT_DIR, written by run.sh):
  gold.json gate.json          flat designs; every flop bit is a CUTFF cell
                               (cutff.v), latches/macros are blackbox cells
  gold_aig.json gate_aig.json  the same designs mapped to AND/NOT (for
                               simulation only)
Writes:
  gold_cut.json gate_cut.json  purely combinational designs: every state
                               element replaced by ports
                                 <name>.Q  (input)  and
                                 <name>.D/.C/.R/... (outputs)
                               with the same names on both sides
  corr.txt                     the correspondence and every assumption made

Correspondence (only hints: the proof checks every consequence):
  1. by name: a gate flop whose Q net carries a public name of a gold flop's
     Q net (synthesis and PnR keep register names; buffers alias the names
     through the flattened buffer models);
  2. by random simulation of the cut designs (shared values on matched cut
     points), iterated: a gate flop whose (D, C, R) signature equals an
     unmatched gold flop's, or equals it with D inverted and the reset value
     inverted (yosys dfflegalize stores reset-to-1 bits inverted);
     a gold flop with the signature and reset value of an already matched
     gold flop (synthesis merged the two: it is replaced by its partner and
     its pins are compared to the partner's gate pins); a gold flop whose D
     is constant and equal to its reset value (synthesis removed it: its Q is
     replaced by the constant and D == constant is a proof obligation); a
     gate flop duplicating a matched gate flop (likewise).
Every replacement leaves the replaced register's own D/C/R as compared
outputs, so it is justified by the standard register-correspondence
induction (same reset value, same clock and reset, same next state).
"""
import json, random, sys
from collections import defaultdict

OUT = sys.argv[1]
W = 256
MASK = (1 << W) - 1
CUT_TYPES = None  # blackbox module types (latches, macros, CUTFF, CUTD)


def load(name):
    d = json.load(open(f"{OUT}/{name}"))
    tops = [(n, m) for n, m in d["modules"].items() if m.get("attributes", {}).get("top")]
    if len(tops) != 1:
        sys.exit(f"corr: {name}: expected one top module")
    bb = {n for n, m in d["modules"].items() if m.get("attributes", {}).get("blackbox") or not m.get("cells") and not m.get("netnames") or n in ("CUTFF", "CUTD")}
    return d, tops[0][0], tops[0][1], bb, d["modules"]


def param(v):
    if isinstance(v, int):
        return v
    v = v.strip()
    return int(v, 2) if v and set(v) <= set("01") else 0


def bitnames(top):
    names = defaultdict(list)
    for n, w in top["netnames"].items():
        if w.get("hide_name"):
            continue
        for i, b in enumerate(w["bits"]):
            if isinstance(b, int):
                names[b].append(n if len(w["bits"]) == 1 else f"{n}[{i + w.get('offset', 0)}]")
    return names


class Side:
    def __init__(self, tag, aigfile):
        self.tag = tag
        d, self.topname, top, self.bb, self.mods = load(aigfile)
        self.top = top
        names = bitnames(top)
        self.ffs = {}            # cell -> dict(q, d, c, r, rv, names)
        self.src = {}            # bit -> key of a free source
        self.order = []          # (type, ins, out) in topological order
        drv = {}
        for pn, p in top["ports"].items():
            if p["direction"] == "input":
                for i, b in enumerate(p["bits"]):
                    if isinstance(b, int):
                        self.src[b] = ("p", pn, i)
        gates = []
        for cn, c in top["cells"].items():
            t = c["type"]
            con = c["connections"]
            if t == "CUTFF":
                self.ffs[cn] = dict(q=con["Q"][0], d=con["D"][0], c=con["C"][0], r=con["R"][0],
                                    rv=param(c["parameters"].get("RV", 0)), names=sorted(names.get(con["Q"][0], [])))
                self.src[con["Q"][0]] = ("ff", cn)
            elif t in self.bb:
                pd = c.get("port_directions", {})
                for pin, bits in con.items():
                    if pd.get(pin) == "output":
                        for i, b in enumerate(bits):
                            if isinstance(b, int):
                                self.src[b] = ("c", cn, pin, i)
            elif t in ("$_AND_", "$_NOT_", "$_BUF_", "$_OR_", "$_XOR_", "$_MUX_"):
                gates.append((t, con))
            elif t == "$scopeinfo":
                pass
            else:
                sys.exit(f"corr: {tag}: unexpected cell type {t} ({cn}) in the AIG")
        # topological order (Kahn)
        outbit = {}
        for k, (t, con) in enumerate(gates):
            outbit[con["Y"][0]] = k
        deps = [[] for _ in gates]
        users = defaultdict(list)
        indeg = [0] * len(gates)
        for k, (t, con) in enumerate(gates):
            ins = [con[p][0] for p in ("A", "B", "S") if p in con]
            for b in ins:
                if isinstance(b, int) and b in outbit:
                    users[outbit[b]].append(k)
                    indeg[k] += 1
        ready = [k for k in range(len(gates)) if indeg[k] == 0]
        while ready:
            k = ready.pop()
            t, con = gates[k]
            self.order.append((t, [con[p][0] for p in ("A", "B", "S") if p in con], con["Y"][0]))
            for u in users[k]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    ready.append(u)
        if len(self.order) != len(gates):
            sys.exit(f"corr: {tag}: combinational loop ({len(gates) - len(self.order)} gates)")
        self.drv = {y: k for k, (t, ins, y) in enumerate(self.order)}
        print(f"corr: {tag}: {len(self.ffs)} flop bits, {len(self.order)} AIG gates, {len(self.src)} free source bits")

    def cone(self, bits):
        need, stack = set(), [b for b in bits if isinstance(b, int)]
        while stack:
            k = self.drv.get(stack.pop())
            if k is None or k in need:
                continue
            need.add(k)
            stack.extend(i for i in self.order[k][1] if isinstance(i, int))
        return sorted(need)

    def eval_cone(self, idx, over, bit):
        """re-evaluate the gates idx of the last eval with source overrides"""
        v = dict(over)
        base = self.v
        def get(b):
            if isinstance(b, int):
                return v[b] if b in v else base.get(b, 0)
            return MASK if b == "1" else 0
        for k in idx:
            t, ins, y = self.order[k]
            if t == "$_AND_":
                v[y] = get(ins[0]) & get(ins[1])
            elif t == "$_NOT_":
                v[y] = ~get(ins[0]) & MASK
            elif t == "$_BUF_":
                v[y] = get(ins[0])
            elif t == "$_OR_":
                v[y] = get(ins[0]) | get(ins[1])
            elif t == "$_XOR_":
                v[y] = get(ins[0]) ^ get(ins[1])
            elif t == "$_MUX_":
                s = get(ins[2]); v[y] = (get(ins[1]) & s) | (get(ins[0]) & ~s & MASK)
        return get(bit) if bit is not None else get

    def eval(self, value_of):
        v = {}
        self.v = v
        for b, key in self.src.items():
            v[b] = value_of(key)
        def get(b):
            if isinstance(b, int):
                return v.get(b, 0)
            return MASK if b == "1" else 0
        for t, ins, y in self.order:
            if t == "$_AND_":
                v[y] = get(ins[0]) & get(ins[1])
            elif t == "$_NOT_":
                v[y] = ~get(ins[0]) & MASK
            elif t == "$_BUF_":
                v[y] = get(ins[0])
            elif t == "$_OR_":
                v[y] = get(ins[0]) | get(ins[1])
            elif t == "$_XOR_":
                v[y] = get(ins[0]) ^ get(ins[1])
            elif t == "$_MUX_":
                s = get(ins[2]); v[y] = (get(ins[1]) & s) | (get(ins[0]) & ~s & MASK)
        return {cn: (get(f["d"]), get(f["c"]), get(f["r"])) for cn, f in self.ffs.items()}


G = Side("gold", "gold_aig.json")
S = Side("gate", "gate_aig.json")

# 1. names
gname = {}
for g, f in G.ffs.items():
    for n in f["names"]:
        gname[n] = g
pair = {}      # gold -> (gate, pol)
rpair = {}     # gate -> gold
for s, f in sorted(S.ffs.items()):
    cands = sorted({gname[n] for n in f["names"] if n in gname})
    if cands and cands[0] not in pair:
        pair[cands[0]] = (s, 0); rpair[s] = cands[0]
by_name = len(pair)
gmerge, sdup, gconst = {}, {}, {}
ginv = set()   # gold registers merged into the complement of their partner
how = {}
banned = set()  # (gold, gate) pairs found by simulation and later contradicted
# hints the proof refuted (run.sh: a failing ffm_/ffd_/ffc_ output of an
# earlier pass): these registers are never merged, duplicated or constant
try:
    retract = set(l.strip() for l in open(f"{OUT}/retract.txt") if l.strip())
except OSError:
    retract = set()

# 2. simulation rounds
def run_round(seed):
    rnd = random.Random(seed)
    cache = {}
    def rv(key):
        # every source gets its own bias (1/2, 1/8, 7/8, 1/64, 63/64) so that
        # rarely active cones (decoders, enables) are exercised too
        if key not in cache:
            k = rnd.randrange(5) if seed % 3 else 0
            x = rnd.getrandbits(W)
            if k in (1, 3):
                for _ in range(2 if k == 1 else 5):
                    x &= rnd.getrandbits(W)
            elif k in (2, 4):
                for _ in range(2 if k == 2 else 5):
                    x |= rnd.getrandbits(W)
            cache[key] = x
        return cache[key]
    def gold_q(g):
        if g in gconst:
            return MASK if gconst[g] else 0
        if g in gmerge:
            return gold_q(gmerge[g]) ^ (MASK if g in ginv else 0)
        return rv(("gff", g))
    def gate_q(s):
        if s in sdup:
            return gate_q(sdup[s])
        if s in rpair:
            return gold_q(rpair[s]) ^ (MASK if pair[rpair[s]][1] else 0)
        return rv(("sff", s))
    def gval(key):
        return gold_q(key[1]) if key[0] == "ff" else rv(key)
    def sval(key):
        return gate_q(key[1]) if key[0] == "ff" else rv(key)
    return G.eval(gval), S.eval(sval)

def decidable(g, s):
    """a contradicted pair is only evidence once neither cone reads a
    register that is not resolved yet (paired, merged, constant)"""
    for side, bit, ok in ((G, G.ffs[g]["d"], lambda k: k in pair or k in gmerge or k in gconst),
                          (S, S.ffs[s]["d"], lambda k: k in rpair or k in sdup)):
        for k in side.cone([bit]):
            for i in side.order[k][1]:
                if isinstance(i, int) and i not in side.drv:
                    src = side.src.get(i)
                    if src and src[0] == "ff" and not ok(src[1]):
                        return False
    return True


quiet = 0
for rnd_i in range(40):
    gs, ss = run_round(1000 + rnd_i)
    new = 0
    # retract merges / constants that later evidence contradicts (they were
    # found while some of their inputs were still unmatched)
    for g, g2 in list(gmerge.items()):
        d, c, r = gs[g2]
        if g in ginv:
            d = ~d & MASK
        if gs[g] != (d, c, r):
            del gmerge[g]; ginv.discard(g); new += 1
    for g, v in list(gconst.items()):
        if gs[g][0] != (MASK if v else 0):
            del gconst[g]; new += 1
    for s, s2 in list(sdup.items()):
        if ss[s] != ss[s2]:
            del sdup[s]; new += 1
    # simulation pairs found early (some inputs still unmatched) that this
    # round contradicts: retract and never retry them
    for g, (s, pol) in list(pair.items()):
        if s not in how:
            continue
        d, c, r = ss[s]
        if pol:
            d = ~d & MASK
        if (d, c, r) != gs[g] and decidable(g, s):
            del pair[g]; del rpair[s]; del how[s]; banned.add((g, s)); new += 1
    if new:
        print(f"corr: round {rnd_i}: retracted {new}")
        continue
    free_g = defaultdict(list)
    for g in sorted(G.ffs):
        if g not in pair and g not in gmerge and g not in gconst:
            free_g[gs[g]].append(g)
    paired_g = {}
    for g in sorted(pair):
        k = (gs[g], G.ffs[g]["rv"])
        # an ambiguous signature (several matched registers) is no evidence
        paired_g[k] = None if k in paired_g else g
    paired_g = {k: g for k, g in paired_g.items() if g is not None}
    paired_s = {}
    for s in sorted(rpair):
        k = (ss[s], S.ffs[s]["rv"])
        paired_s[k] = None if k in paired_s else s
    paired_s = {k: s for k, s in paired_s.items() if s is not None}
    # gate flops without a partner
    for s in sorted(S.ffs):
        if s in rpair or s in sdup:
            continue
        d, c, r = ss[s]; srv = S.ffs[s]["rv"]
        hits = [(g, 0) for g in free_g.get((d, c, r), []) if g not in pair and G.ffs[g]["rv"] == srv and (g, s) not in banned]
        hits += [(g, 1) for g in free_g.get((~d & MASK, c, r), []) if g not in pair and G.ffs[g]["rv"] != srv and (g, s) not in banned]
        if len(hits) == 1:
            g, pol = hits[0]
            pair[g] = (s, pol); rpair[s] = g; how[s] = "sim" + ("-inverted" if pol else ""); new += 1
        elif not hits and (ss[s], srv) in paired_s and s not in retract:
            sdup[s] = paired_s[(ss[s], srv)]; new += 1
    if not new:
        # hypothesis tests: an unmatched gate flop whose next state depends
        # on its own state (e.g. the inverted reset-state bit of a one-hot
        # FSM) only matches once both sides see the same value for it
        hrnd = random.Random(7 + rnd_i)
        ug = [g for g in sorted(G.ffs) if g not in pair and g not in gmerge and g not in gconst]
        us = [s for s in sorted(S.ffs) if s not in rpair and s not in sdup]
        gcone = {g: G.cone([G.ffs[g]["d"]]) for g in ug}
        for s in us:
            scone = S.cone([S.ffs[s]["d"]])
            d0, c, r = ss[s]; srv = S.ffs[s]["rv"]
            hits = []
            for g in ug:
                if g in pair or gs[g][1:] != (c, r) or (g, s) in banned:
                    continue
                pol = G.ffs[g]["rv"] ^ srv
                ok = True
                for _ in range(3):
                    x = hrnd.getrandbits(W) & hrnd.getrandbits(W) if _ == 1 else hrnd.getrandbits(W) | (hrnd.getrandbits(W) if _ == 2 else 0)
                    dg = G.eval_cone(gcone[g], {G.ffs[g]["q"]: x}, G.ffs[g]["d"])
                    ds = S.eval_cone(scone, {S.ffs[s]["q"]: x ^ (MASK if pol else 0)}, S.ffs[s]["d"])
                    ok = ok and dg == (ds ^ (MASK if pol else 0))
                if ok:
                    hits.append((g, pol))
            if len(hits) == 1:   # only an unambiguous hypothesis counts
                g, pol = hits[0]
                pair[g] = (s, pol); rpair[s] = g; how[s] = "sim-self" + ("-inverted" if pol else ""); new += 1
    if not new:
        # gold flops without a partner (only once no gate flop can be paired)
        for g in sorted(G.ffs):
            if g in pair or g in gmerge or g in gconst or g in retract:
                continue
            grv = G.ffs[g]["rv"]
            if (gs[g], grv) in paired_g:
                gmerge[g] = paired_g[(gs[g], grv)]; new += 1
            elif ((~gs[g][0] & MASK, gs[g][1], gs[g][2]), grv ^ 1) in paired_g:
                gmerge[g] = paired_g[((~gs[g][0] & MASK, gs[g][1], gs[g][2]), grv ^ 1)]
                ginv.add(g); new += 1
            elif gs[g][0] == (MASK if grv else 0):
                gconst[g] = grv; new += 1
    if not new:
        # sequentially constant gold registers: the largest set C of
        # unmatched gold registers such that, with every register of C at
        # its reset value, every D of C equals its reset value (synthesis
        # removed them: unreachable FSM states and the like)
        C = [g for g in sorted(G.ffs) if g not in pair and g not in gmerge and g not in gconst and g not in retract]
        while C:
            idx = G.cone([G.ffs[g]["d"] for g in C])
            get = G.eval_cone(idx, {G.ffs[g]["q"]: (MASK if G.ffs[g]["rv"] else 0) for g in C}, None)
            keep = [g for g in C if get(G.ffs[g]["d"]) == (MASK if G.ffs[g]["rv"] else 0)]
            if len(keep) == len(C):
                break
            C = keep
        for g in C:
            gconst[g] = G.ffs[g]["rv"]; new += 1
    if not new:
        # guesses: registers that only match together (a gate register and
        # a gold register whose cones each depend on the other's unmatched
        # partner) never show equal signatures one at a time. Pair each
        # unmatched gate register with the unmatched gold register on the
        # same clock and reset whose next-state cone reads the most similar
        # set of (matched) sources; a wrong guess is contradicted and banned
        # in a later round, and the proof checks every pairing anyway.
        def supp(side, bit, tog):
            out = set()
            for k in side.cone([bit]):
                for i in side.order[k][1]:
                    if isinstance(i, int) and i not in side.drv and i in side.src:
                        out.add(tog(side.src[i]))
            return out
        def gkey_s(k):
            return ("ff", pair[k[1]][0]) if k[0] == "ff" and k[1] in pair else k
        ug = [g for g in sorted(G.ffs) if g not in pair and g not in gmerge and g not in gconst]
        us = [x for x in sorted(S.ffs) if x not in rpair and x not in sdup]
        gsup = {g: supp(G, G.ffs[g]["d"], gkey_s) for g in ug}
        for x in us:
            ssup = supp(S, S.ffs[x]["d"], lambda k: k)
            d0, c, r = ss[x]
            best = []
            for g in ug:
                if g in pair or gs[g][1:] != (c, r) or any((g, x) == b for b in banned):
                    continue
                u = len(gsup[g] | ssup) or 1
                best.append((len(gsup[g] & ssup) / u, g))
            best.sort(reverse=True)
            if best and best[0][0] > 0.5 and (len(best) == 1 or best[1][0] < best[0][0]):
                g = best[0][1]
                pol = G.ffs[g]["rv"] ^ S.ffs[x]["rv"]
                pair[g] = (x, pol); rpair[x] = g; how[x] = "guess" + ("-inverted" if pol else ""); new += 1
    print(f"corr: round {rnd_i}: {new} new")
    quiet = 0 if new else quiet + 1
    if quiet == 3:
        break

# final check round with fresh values: report signature mismatches
suspect = []
for seed in (4243, 4244, 4245):
  gs, ss = run_round(seed)
  for g, (s, pol) in pair.items():
    d, c, r = ss[s]
    if pol:
        d = ~d & MASK
    if (d, c, r) != gs[g] or (G.ffs[g]["rv"] ^ pol) != S.ffs[s]["rv"]:
        suspect.append((g, s))
  for g, g2 in gmerge.items():
    d, c, r = gs[g2]
    if g in ginv:
        d = ~d & MASK
    if gs[g] != (d, c, r):
        suspect.append((g, "merge:" + g2))
  for g, v in gconst.items():
    if gs[g][0] != (MASK if v else 0):
        suspect.append((g, "const"))
suspect = sorted(set(suspect))
gfree = [g for g in G.ffs if g not in pair and g not in gmerge and g not in gconst]
sfree = [s for s in S.ffs if s not in rpair and s not in sdup]

# 3. canonical names
def gkey(g):
    n = G.ffs[g]["names"]
    return (n[0] if n else "~" + g)
canon_g, canon_s = {}, {}
for k, g in enumerate(sorted(set(pair) | set(gfree), key=gkey)):
    canon_g[g] = f"ff_{k}"
    if g in pair:
        canon_s[pair[g][0]] = f"ff_{k}"
with open(f"{OUT}/corr.txt", "w") as f:
    print(f"gold flop bits {len(G.ffs)}, gate flop bits {len(S.ffs)}", file=f)
    print(f"matched by name {by_name}, by simulation {len(pair) - by_name} "
          f"(inverted {sum(1 for g in pair if pair[g][1])})", file=f)
    print(f"gold registers merged into an equivalent gold register: {len(gmerge)}", file=f)
    print(f"gold registers constant (D == reset value): {len(gconst)}", file=f)
    print(f"gate registers duplicating a gate register: {len(sdup)}", file=f)
    print(f"UNMATCHED gold {len(gfree)}, gate {len(sfree)}; signature mismatches {len(suspect)}", file=f)
    for g in sorted(pair, key=gkey):
        s, pol = pair[g]
        print(f"{canon_g[g]} gold {gkey(g)} gate {s} {'INVERTED ' if pol else ''}{how.get(s, 'name')}", file=f)
    for g, g2 in sorted(gmerge.items()):
        print(f"merged gold {gkey(g)} -> {'NOT ' if g in ginv else ''}{gkey(g2)}", file=f)
    for g, v in sorted(gconst.items()):
        print(f"constant gold {gkey(g)} = {v}", file=f)
    for s, s2 in sorted(sdup.items()):
        print(f"duplicate gate {s} -> {s2}", file=f)
    for g in gfree:
        print(f"UNMATCHED gold {gkey(g)} {G.ffs[g]['names'][:4]}", file=f)
    for s in sfree:
        print(f"UNMATCHED gate {s} {S.ffs[s]['names'][:4]}", file=f)
    for x in suspect:
        print(f"SIGNATURE MISMATCH {x}", file=f)
print(open(f"{OUT}/corr.txt").read().split("\n" + "ff_0 ")[0].strip())


# 4. build the cut designs
class Net:
    def __init__(self, fname):
        self.d, self.topname, self.top, self.bb, self.mods = load(fname)
        self.next = 1 + max([b for p in self.top["ports"].values() for b in p["bits"] if isinstance(b, int)] +
                            [b for c in self.top["cells"].values() for bs in c["connections"].values() for b in bs if isinstance(b, int)] +
                            [b for w in self.top["netnames"].values() for b in w["bits"] if isinstance(b, int)] + [0])
        self.ncell = 0
    def fresh(self):
        self.next += 1
        return self.next - 1
    def cell(self, name, typ, con, pd, params=None):
        self.top["cells"][name] = dict(hide_name=0, type=typ, parameters=params or {}, attributes={},
                                       port_directions=pd, connections=con)
    def gate_not(self, a):
        y = self.fresh(); self.ncell += 1
        self.cell(f"$cut$not${self.ncell}", "$_NOT_", {"A": [a], "Y": [y]}, {"A": "input", "Y": "output"})
        return y
    def replace_uses(self, old, new):
        for c in self.top["cells"].values():
            pd = c.get("port_directions", {})
            for pin, bits in c["connections"].items():
                if pd.get(pin) != "output":
                    c["connections"][pin] = [new if b == old else b for b in bits]
        for p in self.top["ports"].values():
            if p["direction"] == "output":
                p["bits"] = [new if b == old else b for b in p["bits"]]
    def rename(self, old, new):
        self.top["cells"][new] = self.top["cells"].pop(old)
    def ff(self, name):
        return self.top["cells"][name]
    def finish(self, path):
        top = self.top
        pd_ff = {"Q": "output", "D": "input", "C": "input", "R": "input"}
        newports = {}
        buf = 0
        def outport(pname, bits):
            nonlocal buf
            nb = []
            for b in bits:
                y = self.fresh(); buf += 1
                # a distinct driver for every output bit, so that no two
                # compared outputs are aliases of one net
                self.cell(f"$cut$buf${buf}", "$_AND_", {"A": [b], "B": ["1"], "Y": [y]},
                          {"A": "input", "B": "input", "Y": "output"})
                nb.append(y)
            newports[pname] = dict(direction="output", bits=nb)
        for pn, p in list(top["ports"].items()):
            if p["direction"] == "output":
                outport(pn, p["bits"])
            else:
                newports[pn] = p
        for cn, c in list(top["cells"].items()):
            if c["type"] in self.bb or c["type"] in ("CUTFF", "CUTD"):
                pd = c.get("port_directions") or ({"D": "input"} if c["type"] == "CUTD" else pd_ff)
                for pin, bits in c["connections"].items():
                    if pd.get(pin) == "output":
                        newports[f"{cn}.{pin}"] = dict(direction="input", bits=bits)
                    else:
                        outport(f"{cn}.{pin}", bits)
                del top["cells"][cn]
        top["ports"] = newports
    def complete(self, other):
        # ports only the other side has (unmatched registers): inputs unused,
        # outputs constant 0, so that such a register fails the proof
        for pn, p in other.top["ports"].items():
            if pn not in self.top["ports"]:
                if p["direction"] == "input":
                    self.top["ports"][pn] = dict(direction="input", bits=[self.fresh() for _ in p["bits"]])
                else:
                    self.top["ports"][pn] = dict(direction="output", bits=["0" for _ in p["bits"]])
    def dump(self, path):
        top = self.top
        top["netnames"] = {pn: dict(hide_name=0, bits=p["bits"], attributes={}) for pn, p in top["ports"].items()}
        self.d["modules"] = {self.topname: top}
        json.dump(self.d, open(path, "w"))

gn = Net("gold.json")
sn = Net("gate.json")
hints = []  # the cut names of merged / constant / duplicate registers (retract.txt)
# bit ids differ between the AIG and the full JSON: look the Q bits up by cell
def qbit(net, cell):
    return net.ff(cell)["connections"]["Q"][0]
def follow(g):
    while g in gmerge:
        g = gmerge[g]
    return g
# gold: merged and constant registers
for j, g in enumerate(sorted(gmerge)):
    old = qbit(gn, g)
    gn.ff(g)["connections"]["Q"] = [gn.fresh()]
    if g in ginv:
        gn.ncell += 1
        gn.cell(f"$cut$not${gn.ncell}", "$_NOT_", {"A": [qbit(gn, follow(g))], "Y": [old]}, {"A": "input", "Y": "output"})
    else:
        gn.replace_uses(old, qbit(gn, follow(g)))
    gn.rename(g, f"ffm_{j}"); hints.append(f"hint ffm_{j} {g}")
for j, g in enumerate(sorted(gconst)):
    gn.replace_uses(qbit(gn, g), "1" if gconst[g] else "0")
    c = gn.ff(g); c["type"] = "CUTD"
    c["connections"] = {"D": c["connections"]["D"]}; c["port_directions"] = {"D": "input"}
    gn.rename(g, f"ffc_{j}"); hints.append(f"hint ffc_{j} {g}")
# gate: duplicates first (before inversions), then inversions
for s, s2 in sdup.items():
    sn.replace_uses(qbit(sn, s), qbit(sn, s2))
def lead_s(s):
    while s in sdup:
        s = sdup[s]
    return s
inv = {s for g, (s, pol) in pair.items() if pol}
for s in sorted(inv):
    c = sn.ff(s)["connections"]
    # store the gold value: the cut flop gets ~D, and its old Q net is
    # driven by ~Q
    c["D"] = [sn.gate_not(c["D"][0])]
    nq = sn.fresh()
    old = c["Q"][0]
    c["Q"] = [nq]
    sn.ncell += 1
    sn.cell(f"$cut$not${sn.ncell}", "$_NOT_", {"A": [nq], "Y": [old]}, {"A": "input", "Y": "output"})
for j, s in enumerate(sorted(sdup)):
    c = sn.ff(s)["connections"]
    if lead_s(s) in inv:
        c["D"] = [sn.gate_not(c["D"][0])]
    c["Q"] = [sn.fresh()]
    sn.rename(s, f"ffd_{j}"); hints.append(f"hint ffd_{j} {s}")
    g = rpair.get(lead_s(s))
    if g is not None:
        gc = gn.ff(g)
        gn.cell(f"ffd_{j}", "CUTFF", dict(gc["connections"], Q=[gn.fresh()]), dict(gc.get("port_directions", {})), dict(gc["parameters"]))
for j, g in enumerate(sorted(gmerge)):
    s = pair.get(follow(g), (None,))[0]
    if s is not None:
        sc = sn.ff(s)
        con = dict(sc["connections"], Q=[sn.fresh()])
        if g in ginv:
            con["D"] = [sn.gate_not(con["D"][0])]
        sn.cell(f"ffm_{j}", "CUTFF", con, dict(sc.get("port_directions", {})), dict(sc["parameters"]))
for j, g in enumerate(sorted(gconst)):
    sn.cell(f"ffc_{j}", "CUTD", {"D": ["1" if gconst[g] else "0"]}, {"D": "input"})
# FSM state invariant (README "FSM states"): the cut leaves each FSM's
# one-hot state bits free, and synthesis may decode the unreachable codes
# (two bits set, or none where no bit was dropped) differently from gold.
# Strengthening: on both sides every use of an FSM's Q bits reads them
# sanitised (s = q if q is a legal code, else the reset code), and gold's
# D bits of the FSM must be a legal code (an output fsm_inv_<k>, constant 1
# on the gate side; the reset code is legal, checked here). With that
# invariant inductive, the cut designs agree on every reachable state.
import re as _re
def _fsms():
    try:
        t = open(f"{OUT}/gold.fsm").read()
    except OSError:
        return []
    out = []
    for m in _re.finditer(r"^Recoding FSM `\$fsm\$\\(\S+?)\$\d+' .*\n  mapping auto encoding to `one-hot`.*\n((?:  [01]+ -> [-1]+\n)+)", t, _re.M):
        out.append((m.group(1), len(m.group(2).strip().split("\n"))))
    return out
def _gold_bits(reg):
    names = {}
    for n, v in gn.top["netnames"].items():
        for i, b in enumerate(v["bits"]):
            names.setdefault(b, []).append(f"{n}[{i}]")
    pat = _re.compile(_re.escape(reg) + r"\[\d+\]$")
    return [cn for cn, c in gn.top["cells"].items() if c["type"] == "CUTFF" and any(pat.match(x) for x in names.get(c["connections"]["Q"][0], []))]
def _gate2(net, typ, a, b):
    y = net.fresh(); net.ncell += 1
    net.cell(f"$cut$fsm${net.ncell}", typ, {"A": [a], "B": [b], "Y": [y]}, {"A": "input", "B": "input", "Y": "output"})
    return y
def _legal(net, qs, exact):
    # at most one bit set (exact: exactly one)
    two = "0"
    for i in range(len(qs)):
        for j in range(i + 1, len(qs)):
            two = _gate2(net, "$_OR_", two, _gate2(net, "$_AND_", qs[i], qs[j]))
    ok = net.gate_not(two)
    if exact:
        one = "0"
        for q in qs:
            one = _gate2(net, "$_OR_", one, q)
        ok = _gate2(net, "$_AND_", ok, one)
    return ok
fsm_log = []
for k, (reg, nstates) in enumerate(_fsms()):
    gb = _gold_bits(reg)
    if not gb or any(g not in pair for g in gb):
        fsm_log.append(f"fsm {reg}: not strengthened (bits unpaired, merged or constant)")
        continue
    if nstates not in (len(gb), len(gb) + 1):
        fsm_log.append(f"fsm {reg}: not strengthened ({nstates} states, {len(gb)} bits)")
        continue
    exact = nstates == len(gb)
    rv = [int(G.ffs[g]["rv"]) for g in gb]
    if sum(rv) > 1 or (exact and sum(rv) != 1):
        sys.exit(f"corr: fsm {reg}: reset code {rv} is not legal")
    for net, cells in ((gn, gb), (sn, [pair[g][0] for g in gb])):
        qs = [qbit(net, c) for c in cells]
        ss = [net.fresh() for _ in qs]
        for q, sb in zip(qs, ss):
            net.replace_uses(q, sb)
        ok = _legal(net, qs, exact)
        for q, sb, r in zip(qs, ss, rv):
            net.ncell += 1
            net.cell(f"$cut$fsm${net.ncell}", "$_MUX_", {"A": [str(r)], "B": [q], "S": [ok], "Y": [sb]},
                     {"A": "input", "B": "input", "S": "input", "Y": "output"})
        if net is gn:
            ds = [net.ff(c)["connections"]["D"][0] for c in cells]
            net.top["ports"][f"fsm_inv_{k}"] = dict(direction="output", bits=[_legal(net, ds, exact)])
        else:
            net.top["ports"][f"fsm_inv_{k}"] = dict(direction="output", bits=["1"])
    fsm_log.append(f"fsm {reg}: {len(gb)} bits, {nstates} states, invariant {'one-hot' if exact else 'at most one bit'} (fsm_inv_{k})")
with open(f"{OUT}/corr.txt", "a") as f:
    for l in fsm_log + hints:
        print(l, file=f)
    for r in sorted(retract):
        print(f"retracted {r}", file=f)
print("\n".join(fsm_log))
for g, k in canon_g.items():
    gn.rename(g, k)
for s, k in canon_s.items():
    sn.rename(s, k)
for j, s in enumerate(sorted(sfree)):
    sn.rename(s, f"ffx_{j}")
gn.finish(f"{OUT}/gold_cut.json")
sn.finish(f"{OUT}/gate_cut.json")
gn.complete(sn)
sn.complete(gn)
gn.dump(f"{OUT}/gold_cut.json")
sn.dump(f"{OUT}/gate_cut.json")
print("corr: wrote gold_cut.json, gate_cut.json")
sys.exit(0)
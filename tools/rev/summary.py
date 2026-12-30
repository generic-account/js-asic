"""summary.py REV_DIR -- the one-page summary of a make rev run (markdown on
stdout), from the steps' outputs (tools/rev/rev.sh):
check.txt, images/fit.txt, e2e/e2e.txt, formal.log, area.txt, steps.txt.
A revision can be cut when the verdict line says so (docs/flow.md)."""
import os
import re
import sys

R = sys.argv[1]


def lines(path):
    p = os.path.join(R, path)
    return open(p).read().splitlines() if os.path.exists(p) else None


# macro areas (um2) and the core (src/config.json; docs/barrel-rtl.md)
PROG_SRAM = 416.64 * 336.46
DATA_SRAM = 402.61 * 385.37
CORE = 1718.4 * 703.08
BUDGET = 0.65

out = []
pr = out.append
commit = " ".join(lines("commit.txt") or ["-"])
pr(f"# js-asic revision summary ({commit})")
pr("")

# ---- per board
checks = {}
for l in lines("check.txt") or []:
    m = re.match(r"check (\S+) (ok|FAIL)\s*(.*)", l)
    if m:
        checks[m.group(1)] = (m.group(2), m.group(3))
fits, progs, combos = {}, {}, []
for l in lines("images/fit.txt") or []:
    m = re.match(r"fit (\S+) (ok|NO) words (\d+) data (\d+) threads (\d+) slots (\d+) \| (.*?) \| (.*)", l)
    if m:
        name = m.group(1)
        rec = dict(ok=m.group(2), words=int(m.group(3)), data=int(m.group(4)), threads=int(m.group(5)), slots=int(m.group(6)), problems=m.group(7), gaps=m.group(8))
        (combos.append((name, rec)) if name.startswith("combo_") else fits.__setitem__(name, rec))
    m = re.match(r"program (\S+) (\S+)", l)
    if m:
        progs[m.group(2)] = m.group(1)
e2e, isa = {}, None
for l in lines("e2e/e2e.txt") or []:
    if l.startswith("isa "):
        isa = l[4:]
        continue
    m = re.match(r"e2e (\S+) (\S+) (PASS|FAIL|SKIP|CRASH)\s*(.*)", l)
    if m:
        test, prog, v, d = m.groups()
        board = progs.get(prog, None)
        e2e.setdefault(board or ("(" + prog + ")"), []).append((test, prog, v, d))

boards = list(fits.keys()) or sorted(checks.keys())


def cut(s, n=110):
    s = s.replace("|", "/")
    return s if len(s) <= n else s[: n - 3] + "..."


def e2e_cell(rs):
    if not rs:
        return "no test", ""
    n = {k: sum(1 for r in rs if r[2] == k) for k in ("PASS", "FAIL", "SKIP", "CRASH")}
    cell = " ".join(f"{n[k]} {k.lower()}" for k in ("PASS", "FAIL", "SKIP", "CRASH") if n[k])
    first = next((r for r in rs if r[2] in ("FAIL", "CRASH")), None) or next((r for r in rs if r[2] != "PASS"), None)
    return cell, (f"{first[0]}: {first[3]}" if first else "")


pr("## Boards")
pr("")
pr("| board | checker | words | data | slots | image | e2e | first divergence / reason |")
pr("|---|---|---|---|---|---|---|---|")
tot = dict(check=0, image=0, e2e=0, n=0)
for b in boards:
    c = checks.get(b, ("-", ""))
    f = fits.get(b)
    cell, why = e2e_cell(e2e.get(b, []))
    img = "-" if not f else ("fits" if f["ok"] == "ok" else "NO")
    reason = why or (c[1] if c[0] == "FAIL" else "") or (f["problems"] if f and f["ok"] != "ok" else "")
    pr(f"| {b} | {c[0]} | {f['words'] if f else '-'} | {f['data'] if f else '-'} | {f['slots'] if f else '-'} | {img} | {cell} | {cut(reason)} |")
    tot["n"] += 1
    tot["check"] += c[0] == "ok"
    tot["image"] += bool(f and f["ok"] == "ok")
    tot["e2e"] += bool(e2e.get(b)) and all(r[2] == "PASS" for r in e2e.get(b, []))
pr("")
pr(f"Totals: checker {tot['check']}/{tot['n']}, image fits {tot['image']}/{tot['n']}, e2e all-pass {tot['e2e']}/{tot['n']}.")
# the clocks the chip drives (e2e/rules: Core.Window.interval): each
# test's worst stretch of an interval past the reference's
st = [(r[0], r[1], r[2], m.group(1), int(m.group(2))) for rs in e2e.values() for r in rs for m in [re.search(r"; stretch (\S+) (\d+)", r[3])] if m]
if st:
    pr("")
    pr("Clocks the chip drives (intervals by Core.Window.interval: they may only stretch):")
    pr("")
    pr("| test | program | e2e | clock pin | worst stretch (cycles) |")
    pr("|---|---|---|---|---|")
    for t, p_, v, pin, n in sorted(st):
        pr(f"| {t} | {p_} | {v} | {pin} | {n} |")
    pr("")
others = {k: v for k, v in e2e.items() if k.startswith("(")}
if others:
    np = sum(1 for v in others.values() for r in v if r[2] == "PASS")
    na = sum(len(v) for v in others.values())
    pr(f"Test-local programs (dsl/interp/test, not boards): e2e {np}/{na} pass.")
if isa:
    pr("")
    pr(f"ISA probe: {isa}")
pr("")
pr("Combos: " + ", ".join(f"{n[6:]} {'fits' if r['ok'] == 'ok' else 'NO'}" for n, r in combos) + ".")
gaps = sorted({g.split(":")[0] for r in list(fits.values()) for g in r["gaps"].split("; ") if g})
if gaps:
    pr(f"Image gaps (chip v1 cannot take): {', '.join(gaps)} (images/*.img 'gap' lines).")
pr("")

# ---- chip
pr("## Chip")
pr("")
area = lines("area.txt") or []
row = next((l for l in area if l.startswith("bchip ")), None)
if row:
    f = row.split()
    cells, um2, ns = int(f[1]), float(f[2]), f[7]
    path = " ".join(f[8:])
    tot_area = um2 + PROG_SRAM + DATA_SRAM
    util = tot_area / CORE
    pr("| cells | cell um2 | + SRAMs um2 | core util | budget | longest path (ns, 60 MHz = 16.67) |")
    pr("|---|---|---|---|---|---|")
    pr(f"| {cells} | {um2:,.0f} | {tot_area:,.0f} | {100 * util:.1f}% | {100 * BUDGET:.0f}% | {ns} ({cut(path, 60)}) |")
else:
    pr("synth: not run")
formal = lines("formal.log")
if formal is not None:
    passed = [m.group(1) for l in formal for m in [re.search(r"\[(\w+)\] DONE \(PASS", l)] if m]
    failed = [m.group(1) for l in formal for m in [re.search(r"\[(\w+)\] DONE \((FAIL|ERROR|UNKNOWN)", l)] if m]
    rc = next((l.split("=")[1] for l in formal if l.startswith("formal rc=")), "?")
    pr("")
    pr(f"Formal (make formal): {len(passed)} pass{', FAIL: ' + ', '.join(failed) if failed else ''} (rc {rc}).")
else:
    pr("")
    pr("Formal: not run")
srcd = os.path.join(R, "src")
if os.path.isdir(srcd):
    sc = " ".join(lines("src_check.txt") or ["src: not checked"])
    pr(f"LibreLane inputs: {R}/src ({', '.join(sorted(os.listdir(srcd)))}); {sc}; layout: make gen into src/, then the gds workflow (docs/flow.md section 6), not run here.")
itf = lines("interfaces.txt")
if itf is not None:
    bad = [l.strip() for l in itf if l.strip().startswith("FAIL")]
    pr("")
    pr("Interfaces self-test (trace comparator, image text form): " + ("ok" if not bad and "interfaces rc=0" in itf else "FAIL: " + "; ".join(bad)) + ".")
steps = lines("steps.txt") or []
pr("")
pr("Steps (cumulative time): " + ", ".join(steps) + ".")

# ---- verdict
ok = (
    tot["n"] > 0
    and tot["check"] == tot["n"]
    and tot["image"] == tot["n"]
    and tot["e2e"] == tot["n"]
    and "src ok" in " ".join(lines("src_check.txt") or [])
    and itf is not None
    and "interfaces rc=0" in itf
    and formal is not None
    and not [l for l in formal if "DONE (FAIL" in l]
    and row is not None
    and float(row.split()[7]) < 16.667
    and (float(row.split()[2]) + PROG_SRAM + DATA_SRAM) / CORE <= BUDGET
)
pr("")
pr(f"**Verdict: {'a revision can be cut at this commit' if ok else 'not a revision (see the failures above)'}.**")
print("\n".join(out))

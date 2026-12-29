#!/usr/bin/env python3
"""Summarise a LibreLane run dir into OUT/metrics.json (and print it): std area, GRT overflow, DRT violations
per iteration, DRC (magic, klayout), LVS, antenna, setup/hold WS per corner, precheck, runtime."""
import argparse, glob, json, os, re

ap = argparse.ArgumentParser()
ap.add_argument("run"); ap.add_argument("out")
ap.add_argument("--rc", default=""); ap.add_argument("--precheck-rc", default="")
ap.add_argument("--minutes", type=int, default=0); ap.add_argument("--name", default="")
a = ap.parse_args()

def steps():
    return sorted(d for d in glob.glob(os.path.join(a.run, "[0-9]*-*")) if os.path.isdir(d))

def read(p):
    try:
        return open(p, errors="replace").read()
    except OSError:
        return ""

m = {}
fm = os.path.join(a.run, "final", "metrics.json")
if os.path.exists(fm):
    m = json.load(open(fm))
else:  # the flow stopped: the last step's metrics
    for d in reversed(steps()):
        p = os.path.join(d, "state_out.json")
        if os.path.exists(p):
            m = json.load(open(p)).get("metrics", {}); break

r = {"name": a.name, "librelane_rc": a.rc, "precheck_rc": a.precheck_rc, "minutes": a.minutes,
     "last_step": os.path.basename(steps()[-1]) if steps() else None}
keys = {"std_area": "design__instance__area__stdcell", "core_util": "design__instance__utilization",
        "instances": "design__instance__count", "drt_final": "route__drc_errors", "wirelength": "route__wirelength",
        "magic_drc": "magic__drc_error__count", "klayout_drc": "klayout__drc_error__count",
        "lvs_errors": "design__lvs_error__count", "lvs_unmatched_dev": "design__lvs_unmatched_device__count",
        "antenna_nets": "antenna__violating__nets", "antenna_pins": "antenna__violating__pins",
        "xor": "design__xor_difference__count", "power_total": "power__total",
        "setup_vio": "timing__setup_vio__count", "hold_vio": "timing__hold_vio__count",
        "setup_ws": "timing__setup__ws", "hold_ws": "timing__hold__ws",
        "max_slew_vio": "design__max_slew_violation__count", "max_cap_vio": "design__max_cap_violation__count",
        "max_fanout_vio": "design__max_fanout_violation__count",
        "illegal_overlap": "design__instance__illegal_overlap__count"}
for k, v in keys.items():
    if v in m:
        r[k] = m[v]
r["corners"] = {}
for k, v in m.items():
    mm = re.match(r"timing__(setup|hold)__ws__corner:(.*)$", k)
    if mm:
        r["corners"].setdefault(mm.group(2), {})[mm.group(1)] = v

# GRT overflow (the global routing step's log)
for d in steps():
    if d.endswith("-openroad-globalrouting"):
        t = read(os.path.join(d, "openroad-globalrouting.log"))
        o = re.findall(r"^Total\s+\d+\s+\d+\s+[\d.]+%\s+(\d+)\s*/\s*\d+\s*/\s*(\d+)", t, re.M)
        ov = re.findall(r"\[INFO GRT-0\d+\] .*?[Oo]verflow[^\d]*(\d+)", t)
        tbl = re.findall(r"^(Metal\d)\s+.*?(\d+\.\d+)%\s+(\d+)\s*/\s*(\d+)\s*/\s*(\d+)\s*$", t, re.M)
        r["grt_overflow"] = int(o[-1][1]) if o else (int(ov[-1]) if ov else None)
        r["grt_layers"] = {l: {"usage_pct": float(u), "overflow": int(of)} for l, u, _, _, of in tbl[-5:]}
# DRT violations per iteration
for d in steps():
    if d.endswith("-openroad-detailedrouting"):
        t = read(os.path.join(d, "openroad-detailedrouting.log"))
        its = re.findall(r"Start (\d+)(?:st|nd|rd|th) (?:optimization|stubborn tiles)|Number of violations = (\d+)", t)
        seq, cur = [], "0"
        for it, n in its:
            if it: cur = it
            elif n: seq.append(int(n))
        r["drt_iters"] = seq
        el = re.findall(r"Elapsed time: ([\d:]+)", t)
        r["drt_elapsed_last"] = el[-1] if el else None
# precheck results
pm = os.path.join(a.out, "precheck_reports", "results.md")
if os.path.exists(pm):
    rows = re.findall(r"^\|\s*([^|]+?)\s*\|\s*([^|]+?)\s*\|$", read(pm), re.M)
    r["precheck"] = {k: v for k, v in rows if k not in ("Check", "-----------")}
# Fmax sweep (task.sh): setup WS per corner at each period; a corner passes a period at WS >= -0.01 ns
# (latch endpoints that borrow report -0.000004)
fm = {}
for f in glob.glob(os.path.join(a.out, "fmax_*.summary.rpt")):
    p = float(os.path.basename(f)[5:-12])
    for line in read(f).splitlines():
        c = [x.strip() for x in line.split("\u2502")]
        if len(c) > 8 and c[1].startswith("nom_"):
            try:
                fm.setdefault(c[1], {})[p] = {"setup_ws": float(c[8]), "hold_ws": float(c[2])}
            except ValueError:
                pass
if fm:
    r["fmax_sweep"] = fm
    r["fmax_mhz"] = {c: round(1000.0 / min([p for p, v in d.items() if v["setup_ws"] >= -0.01] or [float("inf")]), 1)
                     for c, d in fm.items()}
json.dump(r, open(os.path.join(a.out, "metrics.json"), "w"), indent=1, default=str)
print(json.dumps(r, indent=1, default=str))

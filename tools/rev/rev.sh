#!/bin/bash
# rev.sh HAND_BUILD_DIR REV_DIR -- the revision pipeline after the build
# (make rev; docs/flow.md). Every step runs even if one before failed;
# each writes its log in REV_DIR, and the summary reads them all:
#   check    the checker, JS_ASIC_TARGET=barrel, per board  (check.txt)
#   image    jsc -target barrel-a -emit: per board and combo the image
#            and its fit; the interfaces' self-test (e2e/test/test_trace.ml:
#            the trace comparator, every image's text form)   (images/, jsc.txt,
#                                                             interfaces.txt)
#   e2e      every board test against the RTL chip           (e2e/e2e.txt)
#   formal   make formal (after gen writes the props)        (formal.log)
#   synth    hw/barrel_area.sh on bchip                       (area.txt)
#   src      the LibreLane inputs for the barrel top          (src/)
# STEPS (environment) picks a subset, e.g. STEPS="check image".
# E2E_JOBS: parallel e2e tests (default: the CPUs).
# CHIP_PKG: the chip package (hw/pkg/pkg.ml; unset: C, the chip; every step builds and runs
# for it; formal proves its props in REV_DIR/formal, src takes
# src/config_<PKG>.json).
H=$1; R=$2
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$R"
H=$(cd "$H" && pwd); R=$(cd "$R" && pwd)
STEPS=${STEPS:-check image e2e formal synth src}
export PATH=$HOME/.opam/js-asic/bin:$PATH:$HOME/.local/opt/oss-cad-suite/bin
mkdir -p "$R"
has() { [[ " $STEPS " == *" $1 "* ]]; }
t0=$(date +%s)
stamp() { echo "$1 $(( $(date +%s) - t0 ))s" >> "$R/steps.txt"; }
: > "$R/steps.txt"
git -C "$ROOT" rev-parse --short HEAD > "$R/commit.txt" 2>/dev/null || echo "-" > "$R/commit.txt"
git -C "$ROOT" status --porcelain 2>/dev/null | grep -v '^?? .hub' | head -1 | grep -q . && echo "(with uncommitted changes)" >> "$R/commit.txt"

if has check; then
  echo "== check"; bash "$ROOT/tools/rev/check.sh" "$H" "$R" | tail -1; stamp check
fi
if has image; then
  echo "== image"
  prlimit --data=3000000000 -- "$H/bin/jsc" -target barrel-a -emit "$R/images" > "$R/jsc.txt" 2>&1; echo "jsc rc=$?" >> "$R/jsc.txt"
  "$H/bin/test_trace" "$R/images" > "$R/interfaces.txt" 2>&1; echo "interfaces rc=$?" >> "$R/interfaces.txt"
  tail -1 "$R/jsc.txt"; tail -2 "$R/interfaces.txt" | head -1; stamp image
fi
if has e2e; then
  echo "== e2e"; bash "$ROOT/tools/rev/e2e.sh" "$H/bin/e2e" "$R/e2e" "${E2E_JOBS:-$(nproc)}" | tail -1; stamp e2e
fi
if has formal; then
  echo "== formal"
  if [ -z "$CHIP_PKG" ]; then
    mkdir -p "$R/src"; prlimit --data=3000000000 -- "$H/bin/gen" "$R/src" "$ROOT/formal" > "$R/gen.log" 2>&1
    make -C "$ROOT" formal > "$R/formal.log" 2>&1; echo "formal rc=$?" >> "$R/formal.log"
  else
    rm -rf "$R/formal"; mkdir -p "$R/src" "$R/formal"; cp "$ROOT"/formal/*.sby "$R/formal/"
    prlimit --data=3000000000 -- "$H/bin/gen" "$R/src" "$R/formal" > "$R/gen.log" 2>&1
    (cd "$R/formal" && for f in *.sby; do sby -f $f || exit 1; done) > "$R/formal.log" 2>&1; echo "formal rc=$?" >> "$R/formal.log"
  fi
  tail -1 "$R/formal.log"; stamp formal
fi
if has synth; then
  echo "== synth"
  mkdir -p "$R/area"
  BLOCKS="$R/area/bchip.v" bash "$ROOT/hw/barrel_area.sh" "$H/bin/barrel_blocks" "$R/area" > "$R/area.txt" 2>&1; echo "synth rc=$?" >> "$R/area.txt"
  tail -2 "$R/area.txt" | head -1; stamp synth
fi
if has src; then
  echo "== src"
  rm -rf "$R/src"; mkdir -p "$R/src" "$R/props"
  prlimit --data=3000000000 -- "$H/bin/gen" "$R/src" "$R/props" > "$R/gen.log" 2>&1
  if [ -z "$CHIP_PKG" ]; then cp "$ROOT/src/config.json" "$R/src/config.json"; else cp "$ROOT/src/config_$CHIP_PKG.json" "$R/src/config.json"; fi
  cp "$ROOT"/src/*.bb.v "$ROOT/src/pdn_cfg.tcl" "$ROOT/src/synth_exclude_cmos5l.cells" "$ROOT/src/pnr.sdc" "$R/src/"
  # config.json against the Verilog: every macro instance it places
  # is in the netlist, under its macro
  python3 -I - "$R/src" > "$R/src_check.txt" 2>&1 <<'EOF'
import json, re, sys, os
d = sys.argv[1]
cfg = json.load(open(os.path.join(d, "config.json")))
v = open(os.path.join(d, "tt_um_generic_account_js_asic.v")).read()
bad = []
for macro, m in cfg.get("MACROS", {}).items():
    for inst in m.get("instances", {}):
        if not re.search(r"\b" + macro + r"\s+" + inst + r"\b", v):
            bad.append(f"{inst} ({macro}) not in the Verilog")
    for f in m.get("vh", []):
        if not os.path.exists(os.path.join(d, f.replace("dir::", ""))):
            bad.append(f"{f} missing")
print("src ok: config macros match the Verilog" if not bad else "src FAIL: " + "; ".join(bad))
EOF
  cat "$R/src_check.txt"; stamp src
fi
python3 -I "$ROOT/tools/rev/summary.py" "$R" > "$R/summary.md"
cat "$R/summary.md"

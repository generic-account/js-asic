#!/bin/bash
# mk.sh NAME [SRC]: the set-5 rerun's build dirs for one held-out protocol
# (set 4's probe/mk.sh, with the core): under h3build/ at the worktree root
# (in .gitignore; not committed: delete it before a gate).
#   SRC (default docs/studies/heldout-4-src; any heldout-N-src) holds the
#   old-DSL NAME.ml ([programs]) and NAME_test.ml ([run]). The core
#   version of each process is a board in dsl/core/boards/heldout,
#   registered (registry.ml) under the old process's name.
#   h3build/NAME/i/main.exe : the bench on the core interpreter (dut_core:
#       Core_interp drives, the old interpreter beside it; prints
#       "core <test> <program> PASS|FAIL|SKIP"); "-core": the core compile
#       report (corerep.ml: words, slots, checked, image fit at CHIP_PKG,
#       op histogram); "-jsc": the old jsc report (jscrep.ml)
#   h3build/NAME/e/main.exe : the bench on the RTL (dut_e2e); run with
#       CHIP_PKG=R5 E2E_CORE=1 E2E_OUT=/dev/stdout [E2E_MAX_CYCLES=n]
set -e
N=$1; SRC=${2:-docs/studies/heldout-4-src}
P=$(cd "$(dirname "$0")" && pwd); ROOT=$(git rev-parse --show-toplevel 2>/dev/null || pwd)
H=$ROOT/h3build; mkdir -p "$H"; cp "$P/corerep.ml" "$H/"; cp "$ROOT/docs/studies/heldout-4-src/probe/jscrep.ml" "$H/"
D=$H/$N; rm -rf "$D"; mkdir -p "$D/i" "$D/e" "$D/src"
case "$SRC" in /*) S=$SRC ;; *) S=$ROOT/$SRC ;; esac
cp "$S/$N.ml" "$S/${N}_test.ml" "$D/src/"
# the modules of SRC that NAME.ml / NAME_test.ml name (set 1's smbus_ctl,
# spdif_rx, updi_prog, ...), one level deep
X=$(grep -ohE '\b[A-Z][a-z0-9]*(_[a-z0-9]+)*\.' "$S/$N.ml" "$S/${N}_test.ml" | tr -d . | sort -u | while read -r m; do f=${m,}; [ "$f" != "$N" ] && [ "$f" != "${N}_test" ] && [ -f "$S/$f.ml" ] && echo "$f"; done | tr '\n' ' ')
for f in $X; do cp "$S/$f.ml" "$D/src/"; done
XC=$(echo $X | tr ' ' ','); XC=${XC:+,$XC}
cat > "$D/i/dune" <<EOD
(copy_files# ../src/{$N,${N}_test$XC}.ml)
(copy_files# ../../../dsl/interp/test/harness.ml)
(copy_files# ../../{jscrep,corerep}.ml)
(executable (name main) (modules harness jscrep corerep $X $N ${N}_test main)
 (libraries protodsl protointerp dut_core jscompile jscore jscore_compile jscore_boards js_asic hardcaml) (preprocess (pps ppx_proto)))
EOD
cat > "$D/i/main.ml" <<EOD
let () =
  if Array.mem "-jsc" Sys.argv then Jscrep.report ${N^}.programs
  else if Array.mem "-core" Sys.argv then Corerep.report ${N^}.programs
  else begin
    Dut.begin_test "$N";
    ${N^}_test.run ();
    Printf.printf "%s: %d failures\n" "$N" !Harness.failures;
    exit (if !Harness.failures > 0 then 1 else 0)
  end
EOD
cat > "$D/e/dune" <<EOD
(copy_files# ../src/{$N,${N}_test$XC}.ml)
(copy_files# ../../../dsl/interp/test/harness.ml)
(executable (name main) (modules harness $X $N ${N}_test main)
 (libraries protodsl protointerp jscompile js_asic e2e dut_e2e hardcaml) (preprocess (pps ppx_proto)))
EOD
cat > "$D/e/main.ml" <<EOD
let () = Dut.begin_test "$N"; ${N^}_test.run (); Printf.printf "%s (bench on the e2e side): %d failures\n" "$N" !Harness.failures
EOD
echo "made $D"

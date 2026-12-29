#!/bin/bash
# isa.sh DIR [JOBS] [TASK...] -- the per-instruction proofs (verif/hw/barrel_isa.sby)
# in DIR (barrel_isa_props.v, harness_barrel_isa.sv written there by gen.exe with
# BARREL_VARIANT=C), JOBS tasks at once; then DIR/results.md: one line per task,
# PROVED (k-induction: basecase and induction pass), FAILED (basecase: a real
# counterexample from reset, step given), UNKNOWN (induction failed: not
# inductive at this depth) or TIMEOUT. ISA_TIMEOUT (s, default 3600), ISA_DEPTH,
# ISA_SOLVER (the smtbmc engine line's solver, default yices).
set -u
H=$(cd "$(dirname "$0")" && pwd)
D=$1; J=${2:-2}; shift; shift || true
cd "$D"
cp "$H/barrel_isa.sby" .
[ -n "${ISA_DEPTH:-}" ] && sed -i "s/^depth .*/depth $ISA_DEPTH/" barrel_isa.sby
[ -n "${ISA_SOLVER:-}" ] && sed -i "s/^smtbmc .*/smtbmc $ISA_SOLVER/" barrel_isa.sby
TASKS="$*"
[ -z "$TASKS" ] && TASKS=$(awk '/^\[tasks\]/{f=1;next} /^\[/{f=0} f&&NF{print $1}' barrel_isa.sby)
run() {
  t=$1
  rm -rf barrel_isa_$t
  s=$(date +%s)
  nice prlimit --data=4000000000 -- timeout ${ISA_TIMEOUT:-3600} sby -f barrel_isa.sby $t > $t.log 2>&1
  rc=$?
  e=$(( $(date +%s) - s ))
  case $t in c_*) iscov=1 ;; *) iscov= ;; esac
  if [ -n "$iscov" ]; then
    if grep -q "DONE (PASS" $t.log; then r="REACHED (step $(grep -o 'Reached cover statement.* in step [0-9]*' $t.log | grep -o '[0-9]*$' | head -1))"
    elif [ $rc = 124 ]; then r=TIMEOUT
    else r="UNREACHED (not all: depth $(grep -A3 '^\[options\]' barrel_isa.sby | grep -o 'cover: depth [0-9]*' | grep -o '[0-9]*$'))"; fi
  elif grep -q "DONE (PASS" $t.log; then r=PROVED
  elif grep -q "returned FAIL for basecase\|DONE (FAIL" $t.log; then r="FAILED $(grep -o 'Assert failed.*' barrel_isa_$t/engine_0/logfile*.txt 2>/dev/null | head -1) step $(grep -o 'BMC failed in step [0-9]*\|failed in step [0-9]*' $t.log | head -1)"
  elif grep -q "FAIL for induction" $t.log; then r="UNKNOWN (induction fails at depth $(grep -o '^depth [0-9]*' barrel_isa.sby | cut -d' ' -f2))"
  elif [ $rc = 124 ]; then r=TIMEOUT
  else r="ERROR rc=$rc"; fi
  echo "| $t | $r | ${e} s |"
}
export -f run
printf "%s\n" $TASKS | xargs -P "$J" -I{} bash -c 'run {}' | tee results.md

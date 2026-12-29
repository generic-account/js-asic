#!/bin/bash
# verif/eqy/all.sh OUT_DIR [NETLIST]  (make eqy)
#
# Gates vs RTL for the barrel chip's blocks (hw/bin/barrel_blocks.exe: the
# blocks hw/barrel_area.sh measures, silicon build) and the whole chip top
# (gen.exe --top barrel, as make gen-barrel), each against its LibreLane-style
# synthesis (synth.sh), unless NETLIST is given: then only the top, against
# that netlist (a LibreLane runs/*/final/nl/*.nl.v or final/pnl/*.pnl.v).
# Then on the top: the pad synchroniser check (sync.sh), the FSM re-encoding
# check (fsmcheck.sh, informational) and, with MUTANT=1, the one-gate mutant
# (must fail; on tport_ui, MUTANT_DESIGN=top for the chip).
# Env: CHIP_PKG (the chip package, hw/pkg/pkg.ml; make eqy PKG=X),
# BARREL_VARIANT (default C: the issue variant the owner proves),
# BLOCKS (default below; none: top only), PAR (designs at once, default 1),
# JOBS (eqy -j per design, default 2), CMOS5L_PDK (PDK root, default the
# ciel one). Summary: OUT_DIR/results.txt. Exit 0 iff every check passes.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OUT=${1:-$ROOT/_eqy}; NETLIST=${2:-}
[ -n "$NETLIST" ] && NETLIST=$(realpath "$NETLIST")
export BARREL_VARIANT=${BARREL_VARIANT:-C}
TOP=tt_um_generic_account_js_asic
mkdir -p $OUT; OUT=$(cd $OUT && pwd)
B=$ROOT/_build/default/hw/bin
[ -x $B/gen.exe ] && [ -x $B/barrel_blocks.exe ] || (cd $ROOT && dune build hw/bin/gen.exe hw/bin/barrel_blocks.exe)
mkdir -p $OUT/rtl/src $OUT/rtl/formal $OUT/rtl/blocks
$B/gen.exe --top barrel $OUT/rtl/src $OUT/rtl/formal > /dev/null
: > $OUT/results.txt
echo "BARREL_VARIANT=$BARREL_VARIANT CHIP_PKG=${CHIP_PKG:-default} $(cd $ROOT && git rev-parse --short HEAD 2>/dev/null)" > $OUT/variant.txt
BL=${BLOCKS:-sched bchan tport_ui tport_uo tport_uio tport_lead barrel bchip_noports}
[ -n "$NETLIST" ] && BL=none
[ "$BL" != none ] && $B/barrel_blocks.exe $OUT/rtl/blocks > /dev/null
# one line per design: name rtl netlist
{
  [ "$BL" != none ] && for b in $BL; do echo "$b $OUT/rtl/blocks/$b.v -"; done
  echo "top $OUT/rtl/src/$TOP.v ${NETLIST:--}"
} > $OUT/designs.txt
one() {
  local name=$1 rtl=$2 net=$3 top
  top=$name; [ $name = top ] && top=$TOP
  bash $HERE/run.sh $rtl $top $net $OUT/$name > /dev/null 2>&1 || true
}
export -f one; export HERE OUT TOP
xargs -P ${PAR:-1} -L 1 bash -c 'one "$@"' _ < $OUT/designs.txt
ok=0
while read name rtl net; do
  r=$(tail -n 1 $OUT/$name/result.txt 2>/dev/null || echo "RESULT $name ERROR (see $OUT/$name)")
  echo "$r" >> $OUT/results.txt
  case "$r" in *EQUIVALENT*) case "$r" in *"NOT PROVEN"*) ok=1 ;; esac ;; *) ok=1 ;; esac
done < $OUT/designs.txt
bash $HERE/sync.sh $OUT/top $OUT/sync > /dev/null 2>&1 || ok=1
tail -n 1 $OUT/sync/result.txt >> $OUT/results.txt
bash $HERE/fsmcheck.sh $OUT/rtl/src/$TOP.v $TOP $OUT/fsm > /dev/null 2>&1 || true  # informational (README)
tail -n 1 $OUT/fsm/result.txt >> $OUT/results.txt 2>/dev/null || echo "RESULT fsm_recode ERROR" >> $OUT/results.txt
if [ "${MUTANT:-0}" = 1 ]; then
  # on tport_ui (one FSM, latches, a minute); MUTANT_DESIGN=top for the chip
  md=${MUTANT_DESIGN:-tport_ui}; mt=$md; mr=$OUT/rtl/blocks/$md.v
  [ $md = top ] && { mt=$TOP; mr=$OUT/rtl/src/$TOP.v; }
  [ -f $OUT/$md/gate.v ] || bash $HERE/run.sh $mr $mt - $OUT/$md > /dev/null 2>&1 || true
  bash $HERE/mutant.sh $mr $mt $OUT/$md/gate.v $OUT/mutant > /dev/null 2>&1 || ok=1
  tail -n 1 $OUT/mutant/result.txt >> $OUT/results.txt 2>/dev/null || echo "RESULT mutant ERROR" >> $OUT/results.txt
fi
cat $OUT/results.txt
exit $ok

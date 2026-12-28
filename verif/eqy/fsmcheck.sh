#!/bin/bash
# verif/eqy/fsmcheck.sh RTL.v TOP OUT_DIR
#
# The one step run.sh trusts: gold goes through Yosys' fsm pass (as
# synthesis does) so that its FSM state registers are one-hot like the
# gates'. This proves that step: RTL vs RTL-after-fsm, sequentially, on the
# chip top, from power-up (every flop 0: the reset synchroniser then holds
# the internal reset, so every reset flop starts at its reset value;
# non-reset flops start equal on both sides).
#   A = RTL: proc, flatten, opt (the front end run.sh's gold uses), no fsm
#   B = the same plus fsm and opt -keepdc (exactly run.sh's gold)
# Latch cells and SRAM macros are cut to ports (expose -evert), shared by
# A and B; miter -equiv on every output and cut-port input; async2sync;
# AIGER with zero init; ABC dprove (signal correspondence + induction).
# Only meaningful for the chip top (a block's reset is a free input).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
RTL=$(realpath "$1"); TOP=$2; OUT=$3
BIN=${YOSYS_BIN:-$HOME/.local/opt/oss-cad-suite/bin}
export PATH=$BIN:$PATH
LIM="nice prlimit --data=3000000000 --"
PDK=${CMOS5L_PDK:-$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)}
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
mkdir -p $OUT; OUT=$(cd $OUT && pwd)
RML=""; for m in $(grep -ohE '\bRM_IHPSG13_\w+' $RTL | sort -u); do RML="$RML read_liberty -lib $PDK/libs.ref/sg13cmos5l_sram/lib/${m}_typ_1p20V_25C.lib;"; done
t0=$(date +%s)
FRONT="read_liberty -lib $L; $RML read_verilog $RTL; hierarchy -check -top $TOP; proc; flatten; opt_expr; opt_clean; check; opt -nodffe -nosdff"
BACK="techmap -map $HERE/rtlcells_map.v; setundef -undriven -zero; expose -evert t:sg13cmos5l_dl* t:RM_IHPSG13_*; opt_clean"
$LIM yosys -q -l $OUT/a.log -p "$FRONT; $BACK; rename $TOP A; write_rtlil $OUT/a.il" >/dev/null &
p1=$!
$LIM yosys -q -l $OUT/b.log -p "$FRONT; tee -q -o $OUT/b.fsm fsm; opt -keepdc; $BACK; rename $TOP B; write_rtlil $OUT/b.il" >/dev/null &
p2=$!
wait $p1; wait $p2
nfsm=$(grep -c '^Recoding FSM' $OUT/b.fsm || true)
$LIM yosys -q -l $OUT/miter.log -p "read_rtlil $OUT/a.il; read_rtlil $OUT/b.il; miter -equiv -flatten -make_assert A B miter; hierarchy -top miter; async2sync; dffunmap; opt_clean; stat; write_aiger -zinit $OUT/miter.aig" >/dev/null
set +e
$LIM yosys-abc -c "read_aiger $OUT/miter.aig; print_stats; strash; dprove -v" > $OUT/abc.log 2>&1
set -e
t1=$(date +%s)
if grep -q "Networks are equivalent" $OUT/abc.log; then r=EQUIVALENT
elif grep -q "Networks are NOT EQUIVALENT" $OUT/abc.log; then r="NOT EQUIVALENT"
else r=UNDECIDED; fi
echo "RESULT fsm_recode $r: $nfsm FSMs re-encoded; RTL vs RTL+fsm sequential (abc dprove); time $((t1-t0)) s" | tee $OUT/result.txt
[ "$r" = EQUIVALENT ]

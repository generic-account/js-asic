#!/bin/bash
# verif/eqy/run.sh RTL.v TOP NETLIST OUT_DIR
#
# Gates vs RTL equivalence (eqy) of one design.
#   RTL.v    gold: Hardcaml Verilog (make gen-barrel's src/tt_um_*.v, or a
#            block from hw/bin/barrel_blocks.exe)
#   TOP      its top module
#   NETLIST  gate: a flat netlist on CMOS5L cells (verif/eqy/synth.sh, or a
#            LibreLane runs/*/final/nl/*.nl.v or final/pnl/*.pnl.v: power
#            pins and physical-only cells are stripped by prep_netlist.py);
#            "-": synthesize one here with synth.sh
#   OUT_DIR  work directory
# Env: JOBS (eqy -j, default 2), EQY_GROUP_BITS (outputs per partition,
# default 400), EQY_ONLY=1 (redo step 4 only, on OUT_DIR's cut designs), YOSYS_BIN (default ~/.local/opt/oss-cad-suite/bin).
# Exit: 0 = every state element corresponds and every partition is proven
# equivalent; 1 = not proven (OUT_DIR/corr.txt, OUT_DIR/eqy.log); 2 = setup
# error. Last line of OUT_DIR/result.txt: one summary line. See README.md.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
RTL=$(realpath "$1"); TOP=$2; NETLIST=$3; OUT=$4
BIN=${YOSYS_BIN:-$HOME/.local/opt/oss-cad-suite/bin}
export PATH=$BIN:$PATH
JOBS=${JOBS:-2}
LIM="nice prlimit --data=3000000000 --"
PDK=${CMOS5L_PDK:-$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)}
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
[ -f "$RTL" ] || { echo "no RTL at $RTL"; exit 2; }
mkdir -p $OUT; OUT=$(cd $OUT && pwd)
rm -rf $OUT/eqy $OUT/result.txt $OUT/eqy.log
# SRAM macros the RTL instantiates: liberty blackboxes on both sides
MACROS=$(grep -ohE '\bRM_IHPSG13_\w+' $RTL | sort -u | tr '\n' ' ')
MLIBS=""; for m in $MACROS; do MLIBS="$MLIBS $PDK/libs.ref/sg13cmos5l_sram/lib/${m}_typ_1p20V_25C.lib"; done
RML=""; for m in $MLIBS; do RML="$RML read_liberty -lib $m;"; done
# Latch cells: the RTL instantiates them by name (register file, contexts,
# port/cond config, clock-gate latches); blackboxes on both sides, cut at
# their pins and matched by instance name (corr.py). Every latch type of the
# library is listed, so a latch the gate side has and gold lacks shows up as
# an unmatched cut point.
LATCHES="sg13cmos5l_dlhq_1 sg13cmos5l_dlhr_1 sg13cmos5l_dlhrq_1 sg13cmos5l_dllr_1 sg13cmos5l_dllrq_1"
# Other blackbox modules declared in the RTL file (bchip_noports' ports)
BBMODS=$(grep -oP '^\(\* blackbox \*\) module \K\w+' $RTL | tr '\n' ' ')
t0=$(date +%s)
nfsm=$(grep -c '^Recoding FSM' $OUT/gold.fsm 2>/dev/null || true)
t1=$t0; t2=$t0
if [ "${EQY_ONLY:-0}" != 1 ]; then

# 1. the gate netlist
if [ "$NETLIST" = "-" ]; then
  NETLIST=$OUT/synth.net.v
  $LIM bash $HERE/synth.sh $RTL $TOP $NETLIST || { echo "synthesis failed: $OUT/synth.log"; exit 2; }
fi
NETLIST=$(realpath "$NETLIST")
PREP_EXTRA_CELLS="$BBMODS" python3 -I $HERE/prep_netlist.py $NETLIST $OUT/gate.v $L $MLIBS > $OUT/prep_netlist.log 2>&1 || { cat $OUT/prep_netlist.log; exit 2; }
if [ -n "$BBMODS" ]; then
  # blackbox module declarations for the gate side
  awk '/\(\* blackbox \*\)/{p=1} p{print} /endmodule/{p=0}' $RTL > $OUT/bbmods.v
  BBREAD="read_verilog $OUT/bbmods.v;"
fi
t1=$(date +%s)

# 2. both sides flat; every flop bit a CUTFF cell (rising clock C,
# active-high async reset R, reset value RV); latches, macros, blackbox
# modules: cells; plus an AND/NOT copy for corr.py's simulation.
FLOPS='t:$*dff* t:$*dffe* t:$_DFF* t:$_SDFF* t:$_DFFE* t:$_DFFSR* t:$_ALDFF* t:$_DLATCH* t:$dlatch* t:$_SR_* t:$sr t:$ff t:$_FF_'
TOCUT="delete t:\$scopeinfo; dffunmap; simplemap t:\$adff t:\$dff t:\$aldff t:\$dffsr t:\$sdff; techmap -map $HERE/cutff_map.v; opt_clean; select -assert-none $FLOPS"
DUMP="write_json OUT.json; techmap; aigmap; opt_clean; write_json OUT_aig.json"
# Gold: the RTL through synth's front end up to and including the FSM pass
# (FSM state registers re-encoded the same way synthesis does: README), then
# the RTL-instantiated and2/inv/... cells by their liberty function.
GOLD="read_verilog $HERE/cutff.v; read_liberty -lib $L; $RML read_verilog $RTL; hierarchy -check -top $TOP; proc; flatten; opt_expr; opt_clean; check; opt -nodffe -nosdff; tee -q -o $OUT/gold.fsm fsm; opt -keepdc; techmap -map $HERE/rtlcells_map.v; select -assert-none t:sg13cmos5l_* t:sg13cmos5l_dl* %d; setundef -undriven -zero; $TOCUT; tee -q -o $OUT/gold.stat stat; ${DUMP//OUT/$OUT/gold}"
# Gate: every std cell by its liberty function (buffers, inverters, tie
# cells, flops); latch types and macros blackboxes.
GATE="read_verilog $HERE/cutff.v; read_liberty -ignore_miss_func $L; blackbox $LATCHES; $RML $BBREAD read_verilog $OUT/gate.v; hierarchy -check -top $TOP; flatten; hierarchy -top $TOP; opt_clean; $TOCUT; tee -q -o $OUT/gate.stat stat; ${DUMP//OUT/$OUT/gate}"
$LIM yosys -q -l $OUT/gold.log -p "$GOLD" >/dev/null &
p1=$!
$LIM yosys -q -l $OUT/gate.log -p "$GATE" >/dev/null &
p2=$!
wait $p1 || { echo "gold prep failed: $OUT/gold.log"; exit 2; }
wait $p2 || { echo "gate prep failed: $OUT/gate.log"; exit 2; }
nfsm=$(grep -c '^Recoding FSM' $OUT/gold.fsm || true)

rm -f $OUT/retract.txt $OUT/refine.log
fi
# 3. register correspondence, cut to combinational designs
cut() {
  $LIM python3 -I -u $HERE/corr.py $OUT > $OUT/corr.log || { cat $OUT/corr.log; echo "corr.py failed"; exit 2; }
  $LIM yosys -q -p "read_json $OUT/gold_cut.json; hierarchy -top $TOP; write_rtlil $OUT/gold.il" >/dev/null || exit 2
  $LIM yosys -q -p "read_json $OUT/gate_cut.json; hierarchy -top $TOP; write_rtlil $OUT/gate.il" >/dev/null || exit 2
}
[ "${EQY_ONLY:-0}" != 1 ] && { cut; t2=$(date +%s); }

# 4. eqy on the cut designs: matched by port name only (the cut designs
# have no other names); the outputs grouped into partitions (groups.py:
# EQY_GROUP_BITS output bits each, at least JOBS); every partition is
# combinational, so sat depth 1 is a complete proof.
prove() {
  {
    printf '[options]\n\n[gold]\nread_rtlil %s\n\n[gate]\nread_rtlil %s\n\n[partition *]\n' $OUT/gold.il $OUT/gate.il
    python3 -I $HERE/groups.py $OUT/gold_cut.json ${EQY_GROUP_BITS:-400} $JOBS 2> $OUT/groups.log
    printf '\n[strategy sat]\nuse sat\ndepth 1\n'
  } > $OUT/eqy.eqy
  (cd $OUT && $LIM eqy -f $([ "${EQY_KEEP_GOING:-1}" = 1 ] && echo -k) -j $JOBS -d eqy eqy.eqy > eqy.log 2>&1)
}
set +e
prove; rc=$?
# refinement: a merged / constant / duplicate register (corr.py's hints
# ffm_ ffc_ ffd_) whose obligation a counterexample refutes was a wrong
# hint (simulation never enabled the register, say): retract it, redo the
# correspondence and the proof (EQY_REFINE rounds, default 3)
for round in $(seq 1 ${EQY_REFINE:-3}); do
  [ $rc -eq 0 ] && break
  new=$(for v in $OUT/eqy/strategies/*/sat/trace.vcd; do [ -f $v ] && python3 -I $HERE/cex.py $v; done | grep -oE '^ff[mdc]_[0-9]+' | sort -u | while read h; do grep -oP "^hint $h \K.*" $OUT/corr.txt; done)
  [ -z "$new" ] && break
  echo "$new" >> $OUT/retract.txt
  echo "refinement $round: retracted $(echo "$new" | wc -l) hint(s)" >> $OUT/refine.log
  cut; prove; rc=$?
done
set -e
cd $OUT
t3=$(date +%s)
np=$(ls eqy/partitions 2>/dev/null | grep -c '\.il$')
pass=$(grep -c "Successfully proved equivalence of partition" eqy.log)
# unmatched flops fail the run; a signature mismatch (a pairing hint the
# final random round contradicts, e.g. on FSM codes no reachable state
# has) is reported only: the pair's D/C/R are eqy obligations
unm=$(grep -oP '^UNMATCHED gold \K\d+, gate \d+' corr.txt | grep -oE '[0-9]+' | awk '{s+=$1} END{print s+0}')
smm=$(grep -oP 'signature mismatches \K\d+' corr.txt)
nff=$(head -1 corr.txt)
lat=$(grep -E 'sg13cmos5l_dl' gate.stat | awk '{s+=$1} END{print s+0}')
mac=$(echo $MACROS | wc -w)
obl=$(grep -oP '\d+(?= bits)' groups.log)
res="NOT PROVEN"
[ $rc -eq 0 ] && [ $unm -eq 0 ] && [ $np -gt 0 ] && [ $pass -eq $np ] && res=EQUIVALENT
{
  grep -E "partitions not equivalent|equivalence unknown|encountered an error" eqy.log | sed 's/.*partition //' | head -n 20
  echo "$nff; FSMs re-encoded in gold: $nfsm; latch cells cut: $lat; macros: $mac"
  grep -E '^matched|^gold reg|^gate reg|^UNMATCHED gold' corr.txt | head -n 6
  grep -E '^fsm ' corr.txt
  cat refine.log 2>/dev/null || true
  echo "times: netlist $((t1-t0)) s, prep+correspondence $((t2-t1)) s, eqy $((t3-t2)) s"
  echo "RESULT $TOP $res partitions $pass/$np obligations $obl unmatched $unm (signature mismatches $smm) eqy_rc $rc time $((t3-t0)) s"
} > result.txt
cat result.txt
[ "$res" = EQUIVALENT ] && exit 0
exit 1

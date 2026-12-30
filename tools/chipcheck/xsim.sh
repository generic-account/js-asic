#!/bin/bash
# xsim.sh OUT PKG TEST... -- the silicon build of bchip (gen --top barrel:
# IHP latch and clock-gate cells, SRAM macros) against its simulation build
# (simgen.ml, what Cyclesim runs), both in Icarus with the PDK's cell and
# SRAM models, on each e2e test's own stimulus (a kept scenario's name or gen:<program>) (E2E_VCD -> vcd2stim.py).
# Three runs per chip instance: sim build; silicon, X init (every latch,
# flop and SRAM word starts X; only reset may clear them); silicon with
# random SRAM contents. Pass: no X on any pad after reset and all three
# pad traces identical. PKG: default or a hw/pkg/pkg.ml package.
# Needs: iverilog, PDK (the IHP CMOS5L libs.ref dir).
set -e
OUT=$(realpath -m $1); PKG=$2; shift 2
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
P=${PDK:-$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)/libs.ref}
mkdir -p $OUT; cd $ROOT
export CHIP_PKG=$([ $PKG = default ] || echo $PKG)
dune build hw/bin/gen.exe tools/chipcheck/simgen.exe e2e/run/e2e_run.exe 2>&1 | tail -3
mkdir -p $OUT/gen/f; _build/default/hw/bin/gen.exe --top barrel $OUT/gen $OUT/gen/f > /dev/null
_build/default/tools/chipcheck/simgen.exe $OUT/gen/sim.v
D=$([ -n "$CHIP_PKG" ] && grep -q "1P_1024x16" $OUT/gen/tt_um_generic_account_js_asic.v && echo -DONE_PORT || true)
M="$P/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v $P/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v $P/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_1024x32_c2_bm_bist.v $P/sg13cmos5l_sram/verilog/RM_IHPSG13_2P_1024x16_c2_bm_bist.v $P/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_1024x16_c2_bm_bist.v $P/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v $P/sg13cmos5l_sram/verilog/RM_IHPSG13_2P_core_behavioral_bm_bist_ideal.v"
TB=$ROOT/tools/chipcheck/tb_replay.v
iverilog -g2012 -gspecify -DFUNCTIONAL $D -o $OUT/si.vvp -s tb $TB $OUT/gen/tt_um_generic_account_js_asic.v $M 2>&1 | grep -i error || true
iverilog -g2012 -gspecify -DFUNCTIONAL -DSIMBUILD -o $OUT/sim.vvp -s tb $TB $OUT/gen/sim.v $M 2>&1 | grep -i error || true
export OUT ROOT
one() {
  t=$1; d=$OUT/$t; mkdir -p $d
  E2E_VCD=$d/vcd E2E_OUT=$d/e2e.out timeout ${E2E_TIMEOUT:-1800} $ROOT/_build/default/e2e/run/e2e_run.exe $(case $t in gen:*) echo $t ;; *) echo $ROOT/e2e/scenarios/$t.scn ;; esac) > $d/e2e.log 2>&1 || true
  for v in $d/vcd/*.vcd; do
    s=${v%.vcd}.stim; python3 -I $ROOT/tools/chipcheck/vcd2stim.py $v $s > /dev/null; rm -f $v
    n=$(basename $s .stim)
    vvp -n $OUT/sim.vvp +stim=$s +out=$d/$n.sim > $d/$n.sim.log
    vvp -n $OUT/si.vvp +stim=$s +out=$d/$n.si > $d/$n.si.log
    vvp -n $OUT/si.vvp +stim=$s +rand +out=$d/$n.sir > $d/$n.sir.log
    x=$(grep -h -o 'X-cycles [0-9]*' $d/$n.si.log $d/$n.sir.log $d/$n.sim.log | awk '{s+=$2} END{print s+0}')
    same=$(cmp -s $d/$n.sim $d/$n.si && cmp -s $d/$n.si $d/$n.sir && echo same || echo DIFF)
    echo "$t chip$n cycles $(wc -l < $s) x_cycles $x $same e2e $(grep -h '^e2e' $d/e2e.out 2>/dev/null | awk '{print $4}' | tr '\n' ,)"
    rm -f $s
  done
}
export -f one
printf '%s\n' "$@" | xargs -P ${JOBS:-$(nproc)} -I{} bash -c 'one {}' | tee $OUT/summary.txt

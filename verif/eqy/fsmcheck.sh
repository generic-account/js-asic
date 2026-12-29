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
# A and B; miter -equiv on every output and cut-port input (its trigger
# output); clk2fflogic (the gated clocks and async resets as logic, the clock
# a free input); every flop initialised to 0 (setundef -init: else
# write_aiger gives each side its own free initial values); ABC dprove
# proves the trigger is never 1 (signal correspondence + induction) within
# FSM_TIMEOUT s (default 1800), else UNDECIDED. Informational in make eqy.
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
MITER="miter -equiv -flatten A B miter; hierarchy -top miter; clk2fflogic; techmap; opt -fast; dffunmap; setundef -zero -init; aigmap; opt_clean"
verdict() {
  if grep -q "Networks are equivalent" $1; then echo EQUIVALENT
  elif grep -qi "Networks are not equivalent" $1; then echo "NOT EQUIVALENT"
  else echo UNDECIDED; fi
}
$LIM yosys -q -l $OUT/miter.log -p "read_rtlil $OUT/a.il; read_rtlil $OUT/b.il; $MITER; stat; write_aiger -zinit $OUT/miter.aig" >/dev/null
$LIM timeout ${FSM_TIMEOUT:-1800} yosys-abc -c "read_aiger $OUT/miter.aig; print_stats; strash; dprove -v" > $OUT/abc.log 2>&1 || true
r=$(verdict $OUT/abc.log)
# teeth: the reset value of the first re-encoded FSM state register flipped
# in B must be found
python3 -I - $OUT/b.il $OUT/bmut.il > $OUT/mutant.txt <<'PY'
import re, sys
s = open(sys.argv[1]).read()
m = re.search(r"cell \$adff \S+  # \$auto\$fsm_map[^\n]*\n(.*?)\n\s*end", s, re.S)
blk = m.group(0)
v = re.search(r"parameter \\ARST_VALUE (\d+)'([01]+)", blk)
bits = v.group(2); nb = bits[:-1] + ("1" if bits[-1] == "0" else "0")
print("mutant: ARST_VALUE", bits, "->", nb, "in", blk.split("\n")[0].strip())
open(sys.argv[2], "w").write(s.replace(blk, blk.replace(v.group(0), f"parameter \\ARST_VALUE {v.group(1)}'{nb}")))
PY
$LIM yosys -q -p "read_rtlil $OUT/a.il; read_rtlil $OUT/bmut.il; $MITER; write_aiger -zinit $OUT/mutant.aig" >/dev/null
$LIM timeout ${FSM_TIMEOUT:-1800} yosys-abc -c "read_aiger $OUT/mutant.aig; strash; dprove -v" > $OUT/mutant_abc.log 2>&1 || true
rm=$(verdict $OUT/mutant_abc.log)
t1=$(date +%s)
echo "RESULT fsm_recode $r: $nfsm FSMs re-encoded; RTL vs RTL+fsm sequential (abc dprove); mutant (FSM reset value): $rm (must be NOT EQUIVALENT); time $((t1-t0)) s" | tee $OUT/result.txt
[ "$r" = EQUIVALENT ] && [ "$rm" = "NOT EQUIVALENT" ]

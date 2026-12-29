#!/bin/bash
# verif/eqy/synth.sh RTL.v TOP OUT.net.v
#
# Gate netlist the LibreLane way: a transcription into one Yosys script of
# LibreLane 3.1's Yosys.Synthesis step (scripts/pyosys/synthesize.py,
# librelane_synth + run_strategy) with the settings src/config_barrel.json
# and the PDK's librelane config give: flatten, SYNTH_STRATEGY "AREA 0"
# (the ABC script construct_abc_script.py writes for it, verif/eqy/area0.abc),
# PDK latch and tristate maps, src/synth_exclude_cmos5l.cells as dont_use,
# abc -constr (driving cell buf_4, load 6 fF), setundef -zero, hilomap,
# splitnets, insbuf (buf_1). SRAM macros: their src/*.bb.v blackboxes, like
# the config's "vh". Standard cells the RTL instantiates (latches, and2
# clock gates) are liberty blackboxes, as in LibreLane.
# Differences from the real step: opt loops are Yosys' own `opt` (LibreLane
# unrolls them in Python), no stat/report files.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
RTL=$1; TOP=$2; NET=$3
BIN=${YOSYS_BIN:-$HOME/.local/opt/oss-cad-suite/bin}
PDK=${CMOS5L_PDK:-$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)}
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
LT=$PDK/libs.tech/librelane/sg13cmos5l_stdcell
D=$(dirname "$NET"); mkdir -p "$D"
MLIBS=""; BBV=""
for m in $(grep -ohE '\bRM_IHPSG13_\w+' $RTL | sort -u); do
  MLIBS="$MLIBS -liberty $PDK/libs.ref/sg13cmos5l_sram/lib/${m}_typ_1p20V_25C.lib"
  BBV="$BBV $ROOT/src/$m.bb.v"
done
DONT=""; for c in $(grep -v '^#' $ROOT/src/synth_exclude_cmos5l.cells); do DONT="$DONT -dont_use $c"; done
printf 'set_driving_cell sg13cmos5l_buf_4\nset_load 6.0\n' > $D/synthesis.abc.sdc
OPTF="-mux_undef -mux_bool -undriven -fine"
cat > $D/synth.ys <<EOF
read_liberty -lib $L
$( [ -n "$BBV" ] && echo "read_verilog -lib $BBV" )
read_verilog -D__librelane__ -D__pnr__ $RTL
hierarchy -check -top $TOP -nokeep_prints -nokeep_asserts
attrmap -remove single_bit_vector
tribuf
hierarchy -check -top $TOP -nokeep_prints -nokeep_asserts
chformal -remove
proc_clean; proc_rmdead; proc_prune; proc_init; proc_arst; proc_rom; proc_mux; proc_dlatch; proc_dff; proc_memwr; proc_clean
opt_expr
flatten
opt_expr
opt_clean
opt -nodffe -nosdff
fsm
opt
wreduce
peepopt
opt_clean
booth
alumacc
arith_tree
share
opt
memory -nomap
opt_clean
opt -fast $OPTF
memory_map
opt $OPTF
opt_share
techmap
opt -fast
opt -fast
abc
opt -fast
hierarchy -check -top $TOP -nokeep_prints -nokeep_asserts
check
delete t:\$print
delete t:\$assert
opt
opt_clean -purge
techmap -map $LT/tribuff_map.v
simplemap
techmap -map $LT/latch_map.v
simplemap
dfflibmap -liberty $L $DONT
abc -constr $D/synthesis.abc.sdc -liberty $L $MLIBS -script $HERE/area0.abc -showtmp $DONT
opt_clean
setundef -zero
hilomap -hicell sg13cmos5l_tiehi L_HI -locell sg13cmos5l_tielo L_LO
splitnets
opt_clean -purge
insbuf -buf sg13cmos5l_buf_1 A X
tee -q -o $D/$(basename $NET .v).stat stat -liberty $L
write_verilog -noattr -noexpr -nohex -nodec -defparam $NET
EOF
prlimit --data=3000000000 -- $BIN/yosys -q -l $D/synth.log -s $D/synth.ys >/dev/null

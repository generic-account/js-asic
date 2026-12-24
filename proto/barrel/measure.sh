#!/bin/bash
# measure.sh GEN_EXE OUT_DIR -- cell area (yosys, abc area script, IHP
# CMOS5L typ) and the longest path (OpenSTA, no wires, 60 MHz clock) of
# every variant gen.exe writes. The program SRAM is the IHP macro (its
# liberty is read; its area is not in the std-cell area).
set -e
G=$1; D=$2; mkdir -p $D
PDK=$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
M=$PDK/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_512x32_c2_bm_bist_typ_1p20V_25C.lib
YOSYS=${YOSYS:-$HOME/.local/opt/oss-cad-suite/bin/yosys}
S=$HOME/.local/opt/nix-portable/.nix-portable/nix/store
ABC='+strash;ifraig;scorr;dc2;strash;dch,-f;map,-a;topo;'
$G $D
printf "%-22s %6s %8s %5s %6s %6s %4s %6s %5s  %s\n" design cells "um2" ties flops latch lgcp "ns" slack "longest path to a flop (Q nets)"
for v in $(ls $D/*.v | grep -v "\.net\.v$"); do
  b=$(basename $v .v)
  prlimit --data=3000000000 -- $YOSYS -q -p "read_liberty -lib $L; read_liberty -lib $M; read_verilog $v; synth -top $b -flatten; dfflibmap -liberty $L; abc -liberty $L -script $ABC; opt_clean -purge; setundef -zero; hilomap -hicell sg13cmos5l_tiehi L_HI -locell sg13cmos5l_tielo L_LO; tee -q -o $D/$b.stat stat -liberty $L; write_verilog -noattr $D/$b.net.v" > $D/$b.log 2>&1
  cat > $D/$b.tcl <<EOF
read_liberty $L
read_liberty $M
read_verilog $D/$b.net.v
link_design $b
create_clock -name clk -period 16.667 [get_ports clock]
set_input_delay 0 -clock clk [delete_from_list [all_inputs] [get_ports clock]]
set_output_delay 0 -clock clk [all_outputs]
set_false_path -from [get_ports reset]
report_checks -path_delay max -group_path_count 1 -format full -digits 2 -to [all_registers -edge_triggered -data_pins]
report_worst_slack -max -digits 2
exit
EOF
  LP=$(ls -d $S/*/lib | tr '\n' ':')
  TCL_LIBRARY=$(ls -d $S/*-tcl-8.6*/lib/tcl8.6 | head -1) \
    $(ls $S/*-glibc-2.44-57/lib/ld-linux-x86-64.so.2 | head -1) --library-path $LP \
    $(ls $S/*-opensta-*/bin/sta | head -1) -no_init -exit $D/$b.tcl > $D/$b.sta 2>&1 || true
  st=$D/$b.stat
  cnt() { grep -E "$1" $st | awk '{s+=$1} END{print s+0}'; }
  area=$(grep -oP "Chip area for (top )?module.*: \K[0-9.]+" $st | tail -1)
  cells=$(grep -oP "^\s+\K[0-9]+(?= +[0-9.E+-]* *cells$)" $st | tail -1)
  [ -n "$cells" ] || cells=$(grep -m1 -oP "Number of cells: +\K[0-9]+" $st)
  tie=$(grep -E "sg13cmos5l_tie" $st | awk '{s+=$2} END{printf "%.0f", s}')
  # the longest path to a flop: arrival, Q net of start -> Q net of end flop, cell levels
  qnet() { grep -A6 -E " $1 \($" $D/$b.net.v | grep -oP "\.Q\(\K[^)]+" | head -1; }
  sp=$(awk '/^Startpoint:/{print $2; exit}' $D/$b.sta); ep=$(awk '/^Endpoint:/{print $2; exit}' $D/$b.sta)
  arr=$(awk '/data arrival time/{print $1; exit}' $D/$b.sta)
  lv=$(awk '/\(sg13cmos5l_/{n++} /data arrival time/{print n; exit}' $D/$b.sta)
  ws=$(grep -oP "^worst slack max \K\S+" $D/$b.sta)
  printf "%-22s %6s %8.0f %5s %6d %6d %4d %6s %5s  %s -> %s, %s cells\n" $b "$cells" "$area" "$tie" \
    "$(cnt 'sg13cmos5l_(s?df)')" "$(cnt 'sg13cmos5l_dl')" "$(cnt 'sg13cmos5l_s?lgcp')" "$arr" "$ws" \
    "$(qnet $sp || echo $sp)" "$(qnet $ep || echo $ep)" "$lv"
done

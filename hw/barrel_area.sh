#!/bin/bash
# barrel_area.sh BLOCKS_EXE OUT_DIR -- cell area (yosys, abc area script,
# IHP CMOS5L typ 1.20 V 25 C) and the longest path to a register: a flop
# or a latch (the clock gates' enable latches, the latch words' data;
# docs/reviews/chip.md finding 7), whichever arrives later (OpenSTA, no
# wires, no buffering, 60 MHz; path group clk: the reset tree's recovery
# checks are left out, as its one unbuffered net is PnR's) of the barrel chip and its blocks
# (hw/bin/barrel_blocks.ml). The SRAM macros' liberties are read; their
# area is not in the cell area.
# Needs: oss-cad-suite yosys; OpenSTA from the nix-portable store.
set -e
G=$1; D=$2; mkdir -p $D
PDK=$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
M1=$PDK/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_1024x32_c2_bm_bist_typ_1p20V_25C.lib
M2=$PDK/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_2P_1024x16_c2_bm_bist_typ_1p20V_25C.lib
M3=$PDK/libs.ref/sg13cmos5l_sram/lib/RM_IHPSG13_1P_1024x16_c2_bm_bist_typ_1p20V_25C.lib # the 1P packages' data SRAM (hw/pkg/pkg.ml)
YOSYS=${YOSYS:-$HOME/.local/opt/oss-cad-suite/bin/yosys}
S=$HOME/.local/opt/nix-portable/.nix-portable/nix/store
ABC='+strash;ifraig;scorr;dc2;strash;dch,-f;map,-a;topo;'
$G $D
printf "%-16s %6s %8s %5s %6s %6s %5s %6s  %s\n" design cells "um2" ties flops latch gates "ns" "longest path to a register: flop or latch D (start -> end, cells)"
for v in ${BLOCKS:-$D/*.v}; do
  case $v in *.net.v) continue ;; esac
  b=$(basename $v .v)
  prlimit --data=3000000000 -- $YOSYS -q -p "read_liberty -lib $L; read_liberty -lib $M1; read_liberty -lib $M2; read_liberty -lib $M3; read_verilog $v; synth -top $b -flatten; dfflibmap -liberty $L; abc -liberty $L -script $ABC; opt_clean -purge; setundef -zero; hilomap -hicell sg13cmos5l_tiehi L_HI -locell sg13cmos5l_tielo L_LO; tee -q -o $D/$b.stat stat -liberty $L; write_verilog -noattr $D/$b.net.v" > $D/$b.log 2>&1
  cat > $D/$b.tcl <<EOF
read_liberty $L
read_liberty $M1
read_liberty $M2
read_liberty $M3
read_verilog $D/$b.net.v
link_design $b
set clk [lindex [concat [get_ports -quiet clock] [get_ports -quiet clk] [get_ports -quiet a_clk]] 0]
create_clock -name clk -period 16.667 \$clk
set_input_delay 0 -clock clk [delete_from_list [all_inputs] \$clk]
set_output_delay 0 -clock clk [all_outputs]
set_false_path -from [get_ports -quiet {reset rst_n clear}]
report_checks -path_delay max -path_group clk -group_path_count 1 -format full -digits 2 -to [all_registers -edge_triggered -data_pins]
puts "=== latch endpoints"
set ld [all_registers -level_sensitive -data_pins]
if {[llength \$ld] > 0} { report_checks -path_delay max -path_group clk -group_path_count 100000 -format end -digits 2 -to \$ld }
puts "=== all"
report_checks -path_delay max -group_path_count 1 -format full -digits 2
report_worst_slack -max -digits 2
exit
EOF
  LP=$(ls -d $S/*/lib | tr '\n' ':')
  sta() {
    TCL_LIBRARY=$(ls -d $S/*-tcl-8.6*/lib/tcl8.6 | head -1) \
      $(ls $S/*-glibc-2.44-57/lib/ld-linux-x86-64.so.2 | head -1) --library-path $LP \
      $(ls $S/*-opensta-*/bin/sta | head -1) -no_init -exit "$@" || true
  }
  sta $D/$b.tcl > $D/$b.sta 2>&1
  st=$D/$b.stat
  cnt() { grep -E "$1" $st | awk '{s+=$1} END{print s+0}'; }
  area=$(grep -oP "Chip area for (top )?module.*: \K[0-9.]+" $st | tail -1)
  cells=$(grep -oP "^\s+\K[0-9]+(?= +[0-9.E+-]* *cells$)" $st | tail -1)
  [ -n "$cells" ] || cells=$(grep -m1 -oP "Number of cells: +\K[0-9]+" $st)
  tie=$(grep -E "sg13cmos5l_tie" $st | awk '{s+=$2} END{printf "%.0f", s}')
  # the longest path to a flop (the first report) or a latch: the latch
  # endpoint with the latest arrival (the list after "=== latch endpoints",
  # sorted by slack, which borrowing makes 0), its full path in $b.latch.sta
  pick() { awk '/^Startpoint:/{sp=$2} /^Endpoint:/{ep=$2} /\(sg13cmos5l_/{n++} /data arrival time/{print $1, sp, ep, n; exit}' "$@"; }
  read arr sp ep lv <<< "$(awk '/^=== /{exit} {print}' $D/$b.sta | pick)"
  lp=$(awk '/^=== latch/{s=1; next} /^=== /{s=0} s && $2 ~ /^\(sg13cmos5l_/ {print $4, $1}' $D/$b.sta | sort -g -r | head -1)
  if [ -n "$lp" ]; then
    read la lpin <<< "$lp"
    sed '/^report_checks/,$d' $D/$b.tcl > $D/$b.latch.tcl
    printf 'report_checks -path_delay max -format full -digits 2 -to [get_pins {%s}]\nexit\n' "$lpin" >> $D/$b.latch.tcl
    sta $D/$b.latch.tcl > $D/$b.latch.sta 2>&1
    read l_arr l_sp l_ep l_lv <<< "$(pick $D/$b.latch.sta)"
    if awk -v a="$l_arr" -v b="$arr" 'BEGIN{exit !(a > b)}'; then arr=$l_arr; sp=$l_sp; ep="$l_ep (latch)"; lv=$l_lv; fi
  fi
  printf "%-16s %6s %8.0f %5s %6d %6d %5d %6s  %s -> %s, %s cells\n" $b "$cells" "$area" "$tie" \
    "$(cnt 'sg13cmos5l_(s?df)')" "$(cnt 'sg13cmos5l_dl')" "$(cnt 'sg13cmos5l_dllrq')" "$arr" "$sp" "$ep" "$lv"
done

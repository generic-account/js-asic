#!/bin/bash
# gl_netlist.sh TOP_V OUT_V -- a gate-level netlist of the TT top for the
# cocotb test at gate level (make tt-gl; test/Makefile GATES=yes) without
# the GDS flow: yosys synth to the IHP CMOS5L cells (hw/barrel_area.sh's
# script), the SRAM macros and the RTL's own cell instances kept. The
# GDS action's gl_test uses LibreLane's netlist instead.
# Needs: yosys, PDK_ROOT (the ciel root holding ihp-sg13cmos5l).
set -e
TOP=$1; OUT=$2
P=${PDK_ROOT:?}/ihp-sg13cmos5l/libs.ref
L=$P/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
M=""
for m in RM_IHPSG13_1P_1024x32 RM_IHPSG13_2P_1024x16 RM_IHPSG13_1P_1024x16; do M="$M read_liberty -lib $P/sg13cmos5l_sram/lib/${m}_c2_bm_bist_typ_1p20V_25C.lib;"; done
ABC='+strash;ifraig;scorr;dc2;strash;dch,-f;map,-a;topo;'
yosys -q -l ${OUT%.v}.yosys.log -p "read_liberty -lib $L; $M read_verilog $TOP; synth -top tt_um_generic_account_js_asic -flatten; dfflibmap -liberty $L; abc -liberty $L -script $ABC; opt_clean -purge; setundef -zero; hilomap -hicell sg13cmos5l_tiehi L_HI -locell sg13cmos5l_tielo L_LO; tee -q -o ${OUT%.v}.stat stat -liberty $L; write_verilog -noattr $OUT"
grep -oP "Chip area for (top )?module.*: \K[0-9.]+" ${OUT%.v}.stat | tail -1 | sed 's/^/gl_netlist: cell area um2 /'

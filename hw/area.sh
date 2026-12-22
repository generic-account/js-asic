#!/bin/bash
# Cell area of each fixed block with IHP sg13g2 cells (Yosys synthesis, no placement).
# Usage: hw/area.sh   (after dune build --root hw)
set -e
D=hw/_build/area; L=$D/sg13g2_stdcell_typ.lib; mkdir -p $D
[ -f $L ] || curl -sfL -o $L https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/main/ihp-sg13g2/libs.ref/sg13g2_stdcell/lib/sg13g2_stdcell_typ_1p20V_25C.lib
hw/_build/default/bin/blocks.exe $D
for v in $D/*.v; do
  b=$(basename $v .v)
  yosys -p "read_verilog $v; synth -top $b -flatten; dfflibmap -liberty $L; abc -liberty $L; opt_clean; tee -q -o $D/$b.stat stat -liberty $L" > $D/$b.log
  printf "%-10s %8.0f um2  %5d flops\n" $b "$(grep -oP "Chip area for module.*: \K[0-9.]+" $D/$b.stat)" "$(grep -E 'sg13g2_(df|sdf)' $D/$b.stat | awk '{s+=$1} END{print s+0}')"
done

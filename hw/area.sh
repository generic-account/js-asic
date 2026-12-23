#!/bin/bash
# Cell area of each fixed block with IHP sg13g2 cells (Yosys synthesis, no placement).
# Usage: hw/area.sh [CONFIG [RF]]   (after dune build; CONFIG, RF: the
# Storage cells of the config tables and the RF: flops, gated, latches)
set -e
D=_build/area; L=$D/sg13g2_stdcell_typ.lib; mkdir -p $D
[ -f $L ] || curl -sfL -o $L https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/main/ihp-sg13g2/libs.ref/sg13g2_stdcell/lib/sg13g2_stdcell_typ_1p20V_25C.lib
_build/default/hw/bin/blocks.exe $D "$@"
for v in $D/*.v; do
  b=$(basename $v .v)
  yosys -p "read_liberty -lib $L; read_verilog $v; synth -top $b -flatten; dfflibmap -liberty $L; abc -liberty $L; opt_clean; tee -q -o $D/$b.stat stat -liberty $L" > $D/$b.log
  printf "%-10s %8.0f um2  %5d flops %5d latches %4d clock gates\n" $b "$(grep -oP "Chip area for module.*: \K[0-9.]+" $D/$b.stat)" \
    "$(grep -E 'sg13g2_(df|sdf)' $D/$b.stat | awk '{s+=$1} END{print s+0}')" \
    "$(grep -E 'sg13g2_dl' $D/$b.stat | awk '{s+=$1} END{print s+0}')" \
    "$(grep -E 'sg13g2_lgcp' $D/$b.stat | awk '{s+=$1} END{print s+0}')"
done

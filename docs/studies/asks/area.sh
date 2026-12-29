#!/bin/bash
# area.sh -- cell area of the hardware asks' sketches (docs/flow.md
# section 4, "Hardware asks"; docs/studies/freeze.md): hw/barrel_area.sh's yosys flow (abc area
# script, CMOS5L typ), the added logic alone, no wires. Prints µm².
set -e
cd "$(dirname "$0")"
PDK=$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
YOSYS=${YOSYS:-$HOME/.local/opt/oss-cad-suite/bin/yosys}
ABC='+strash;ifraig;scorr;dc2;strash;dch,-f;map,-a;topo;'
D=${TMPDIR:-/tmp}/asks.$$; mkdir -p $D
run2() { # top p1 v1 p2 v2
  $YOSYS -q -p "read_liberty -lib $L; read_verilog $1.v; chparam -set $2 $3 -set $4 $5 $1; synth -top $1 -flatten; dfflibmap -liberty $L; abc -liberty $L -script $ABC; opt_clean -purge; tee -q -o $D/s stat -liberty $L" > /dev/null
  echo "$1 $2=$3 $4=$5 $(grep -oP 'Chip area for (top )?module.*: \K[0-9.]+' $D/s | tail -1)"
}
run() { # top [param value]
  local p=""; [ -n "$2" ] && p="chparam -set $2 $3 $1;"
  $YOSYS -q -p "read_liberty -lib $L; read_verilog $1.v; $p synth -top $1 -flatten; dfflibmap -liberty $L; abc -liberty $L -script $ABC; opt_clean -purge; tee -q -o $D/s stat -liberty $L" > /dev/null
  echo "$1 ${2:+$2=$3 }$(grep -oP 'Chip area for (top )?module.*: \K[0-9.]+' $D/s | tail -1)"
}
run copy_path E 1; run copy_path E 2; run rewind C 2; run rewind C 8; run bytes; run bytes_base
# docs/studies/freeze.md's sketches
run thresh L 1; run thresh L 0; run thresh L 2; run2 thresh C 2 L 2; run cascade; run pstart P 1; run peek
run rdly P 1; run cohold P 1; run resbuf P 1; run hostq; run hostq_base
rm -rf $D

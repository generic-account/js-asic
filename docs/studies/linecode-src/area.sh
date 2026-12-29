#!/bin/bash
# area.sh -- area of the coder prototype (coder.v) at its variants: the
# method of docs/studies/asks/area.sh (hw/barrel_area.sh's yosys + abc
# area script, CMOS5L typ), the cells read from the liberty. Prints um2.
set -e
cd "$(dirname "$0")"
PDK=$(ls -d $HOME/.ciel/ciel/ihp-sg13/versions/*/ihp-sg13cmos5l | head -1)
L=$PDK/libs.ref/sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib
YOSYS=${YOSYS:-$HOME/.local/opt/oss-cad-suite/bin/yosys}
ABC='+strash;ifraig;scorr;dc2;strash;dch,-f;map,-a;topo;'
D=${TMPDIR:-/tmp}/coder.$$; mkdir -p $D
run() { # S Z CAR
  $YOSYS -q -p "read_liberty -lib $L; read_verilog coder.v; chparam -set S $1 -set Z $2 -set CAR $3 coder; synth -top coder -flatten; dfflibmap -liberty $L; abc -liberty $L -script $ABC; opt_clean -purge; tee -q -o $D/s stat -liberty $L; write_verilog -noattr $D/coder_$1_$2_$3.net.v" > /dev/null
  printf "coder S=%-2s Z=%s CAR=%s  %8s um2  latches %s flops %s\n" $1 $2 $3 \
    "$(grep -oP 'Chip area for (top )?module.*: \K[0-9.]+' $D/s | tail -1)" \
    "$(grep -E 'sg13cmos5l_dl' $D/s | awk '{s+=$1} END{print s+0}')" \
    "$(grep -E 'sg13cmos5l_df' $D/s | awk '{s+=$1} END{print s+0}')"
}
[ $# -gt 0 ] || set -- "8 1 1" "8 1 0" "8 0 1" "8 0 0" "16 1 1" "4 1 1"
for v in "$@"; do run $v; done
[ -n "$KEEP" ] && echo "netlists in $D" || rm -rf $D

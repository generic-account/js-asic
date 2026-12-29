#!/bin/bash
# sharea.sh -- area and longest path of the shared-coder prototypes
# (shared.v; coder.v for pp): hw/barrel_area.sh's method (yosys + abc area
# script, CMOS5L typ; OpenSTA, no wires, 60 MHz) on one top a run.
# Usage: sharea.sh "TOP PARAMS" ...  e.g. sharea.sh "ce_top N=6 R=8 D=3"
set -e
cd "$(dirname "$0")"
H=$(git rev-parse --show-toplevel)
D=${TMPDIR:-/tmp}/sharea.$$; mkdir -p $D
[ $# -gt 0 ] || set -- "pp_top N=1" "pp_top N=6" "sb_top N=6 R=8" "sb_top N=6 R=16" "rr_top N=6 R=8 D=3" "rr_top N=6 R=16 D=3" \
  "ce_top N=6 R=8 D=3" "ce_top N=6 R=16 D=3" "ce_top N=6 R=8 D=2" "ce_top N=6 R=16 D=2" "ce_top N=6 R=16 D=1" "ce_top N=4 R=16 D=2"
for v in "$@"; do
  set -- $v; top=$1; shift
  name=$top; ch=""; for kv in "$@"; do name=${name}_${kv/=/}; ch="$ch -set ${kv%=*} ${kv#*=}"; done
  { echo "\`include \"$PWD/coder.v\""; echo "\`include \"$PWD/shared.v\"";
    echo "module $name; endmodule"; } > $D/$name.src.v
  # a wrapper module named $name with the parameters fixed
  YOSYS=${YOSYS:-$HOME/.local/opt/oss-cad-suite/bin/yosys}
  $YOSYS -q -p "read_verilog $PWD/coder.v $PWD/shared.v; chparam $ch $top; hierarchy -top $top; proc; rename $top $name; write_verilog -noattr $D/$name.v" >/dev/null
  BLOCKS=$D/$name.v bash $H/hw/barrel_area.sh true $D 2>/dev/null | tail -1
done
[ -n "$KEEP" ] && echo "in $D" || rm -rf $D

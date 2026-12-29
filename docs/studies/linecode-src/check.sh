#!/bin/bash
# check.sh -- the coder's reference (coder.ml: the library's codes,
# decode (encode bits) = bits, the cells against independent encoders,
# stuff errors, flags, re-alignment, the 10BASE-T hunt, the shared bank's
# packing) and the RTL against it: coder.v (one port, its own table: tb.v)
# and shared.v's sb_top (one bank, six ports at once: tb_shared.v, every
# scenario of coder.ml's [scenarios]), on the reference's vectors with
# cells flipped at random. Needs ocaml, iverilog.
set -e
cd "$(dirname "$0")"
D=${TMPDIR:-/tmp}/coder-vec.$$; mkdir -p $D
ocaml coder.ml $D 2>/dev/null | tail -1
iverilog -g2012 -o $D/tb tb.v coder.v cells_sim.v
e=0; for v in $D/*.vec; do r=$(vvp -n $D/tb +vec=$v | grep errors); echo "${r#$D/}"; case $r in *" 0 errors") ;; *) e=1 ;; esac; done
for R in 8 16; do iverilog -g2012 -DR=$R -o $D/tbs$R tb_shared.v shared.v coder.v cells_sim.v; done
for v in $D/*.svec; do R=$(head -1 $v | cut -d' ' -f2); r=$(vvp -n $D/tbs$R +vec=$v | grep errors); echo "sb_top R=$R ${r#$D/}"; case $r in *" 0 errors") ;; *) e=1 ;; esac; done
rm -rf $D; exit $e

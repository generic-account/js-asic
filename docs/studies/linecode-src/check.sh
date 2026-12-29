#!/bin/bash
# check.sh -- the coder's reference (coder.ml: the library's 25 codes,
# decode (encode bits) = bits, the cells against independent encoders,
# stuff errors, flags, re-alignment) and coder.v against it (tb.v, on the
# reference's vectors with cells flipped at random). Needs ocaml, iverilog.
set -e
cd "$(dirname "$0")"
D=${TMPDIR:-/tmp}/coder-vec.$$; mkdir -p $D
ocaml coder.ml $D 2>/dev/null | tail -1
iverilog -g2012 -o $D/tb tb.v coder.v cells_sim.v
e=0; for v in $D/*.vec; do r=$(vvp -n $D/tb +vec=$v | grep errors); echo "${r#$D/}"; case $r in *" 0 errors") ;; *) e=1 ;; esac; done
rm -rf $D; exit $e

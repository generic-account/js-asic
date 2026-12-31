#!/bin/bash
# run.sh -- the Cyclesim checks of canfd-brs.md (tport's TPORT_VARIANT
# rate / tdc / shadow, and off), in a scratch dune dir (removed after).
set -e
cd "$(dirname "$0")"
H=$(git rev-parse --show-toplevel)
B=$H/brs_tmp
rm -rf $B; mkdir -p $B; cp brs_sim.ml $B/
cat > $B/dune <<'D'
(executables (names brs_sim) (libraries js_asic hardcaml base stdio) (preprocess (pps ppx_hardcaml ppx_jane)) (flags (:standard -w -a)))
D
trap "rm -rf $B" EXIT
cd $H && dune build -j 2 ./brs_tmp/brs_sim.exe
for v in "" rate tdc shadow; do TPORT_VARIANT=$v ./_build/default/brs_tmp/brs_sim.exe; done

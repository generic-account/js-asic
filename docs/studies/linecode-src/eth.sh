#!/bin/bash
# eth.sh -- 10BASE-T on the coder with the real port timer (eth_tport.ml:
# hw/src/tport.ml in Cyclesim, coder.ml's eth_rx / eth_tx), and with the
# port's resync rule changed as linecode-2.md section 6 proposes (an edge
# in the read's own cycle re-times the read too: tport_rsy, a scratch copy).
# Builds in a scratch dune dir inside the repo (removed after).
set -e
cd "$(dirname "$0")"
H=$(git rev-parse --show-toplevel)
B=$H/eth_coder_tmp
rm -rf $B; mkdir -p $B
cp coder.ml eth_tport.ml $B/
sed 's/module Tp = Js_asic.Tport/module Tp = Tport_rsy/' eth_tport.ml > $B/eth_tport_rsy.ml
sed -e 's/let erd = (p_rd &: tick &: ~:esub) |:/let erd = (p_rd \&: tick \&: ~:esub \&: ~:rs_ok) |:/' \
    -e 's/      |: (p_rd &: rs_ok &: ~:tick)$/      |: (p_rd \&: rs_ok)/' $H/hw/src/tport.ml > $B/tport_rsy.ml
[ $(diff $H/hw/src/tport.ml $B/tport_rsy.ml | grep -c '^>') = 2 ] || { echo "tport_rsy: patch did not apply"; exit 1; }
cat > $B/dune <<'D'
(executables (names eth_tport eth_tport_rsy) (libraries js_asic hardcaml base stdio) (preprocess (pps ppx_hardcaml ppx_jane)) (flags (:standard -w -a)))
D
trap "rm -rf $B" EXIT
cd $H && nice prlimit --data=3000000000 -- dune build ./eth_coder_tmp/eth_tport.exe ./eth_coder_tmp/eth_tport_rsy.exe 2>&1 | head -30
echo "== the port as built (hw/src/tport.ml)"; ./_build/default/eth_coder_tmp/eth_tport.exe $ETHARG
[ -n "$ETHARG" ] || { echo "== with the resync rule of linecode-2.md section 6 (tport_rsy)"; ./_build/default/eth_coder_tmp/eth_tport_rsy.exe; }

#!/bin/bash
# Shrink failing seeds in parallel on a burst worker:
#   burst run --backend gce --wait --max-hours 1 -- bash tools/fuzz/isa/burst_shrink.sh SEED...
# $BURST_OUT/r<seed>.txt (and shrunk_<seed>.bin) per seed.
set -e
. burst/env.sh
export BARREL_VARIANT=C
dune build ./tools/fuzz/isa/fuzz_isa.exe
OUT=${BURST_OUT:-_build/fuzz-isa-shrink}
mkdir -p "$OUT"
cd "$OUT"
for s in "$@"; do
  "$OLDPWD/_build/default/tools/fuzz/isa/fuzz_isa.exe" -repro $s > r$s.txt 2>&1 &
done
wait || true

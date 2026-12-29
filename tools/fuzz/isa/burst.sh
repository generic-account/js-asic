#!/bin/bash
# A volume run of the ISA fuzzer on a burst worker:
#   burst run --backend gce --wait --max-hours 1 -- bash tools/fuzz/isa/burst.sh SEED0 JOBS N
# JOBS processes, seeds SEED0 + k*N .. (N each); logs in $BURST_OUT/j<k>.log
set -e
. burst/env.sh
S0=${1:-1000}; J=${2:-8}; N=${3:-200}
export BARREL_VARIANT=C
dune build ./tools/fuzz/isa/fuzz_isa.exe
OUT=${BURST_OUT:-_build/fuzz-isa-burst}
mkdir -p "$OUT"
for k in $(seq 0 $((J - 1))); do
  _build/default/tools/fuzz/isa/fuzz_isa.exe -seed $((S0 + k * N)) -n $N > "$OUT/j$k.log" 2>&1 &
done
wait || true

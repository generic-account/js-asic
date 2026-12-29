#!/bin/bash
# A volume run of the DSL fuzzer on a burst worker:
#   burst run --backend gce --wait --max-hours 1 -- bash tools/fuzz/dsl/burst.sh SEED0 JOBS N
# JOBS processes, seeds SEED0 .. SEED0+JOBS-1, N programs each; results
# (FUZZ_OUT per seed: summary.txt, the mismatches) in $BURST_OUT/s<seed>,
# written as they come (a run stopped at --max-hours keeps them).
set -e
. burst/env.sh
S0=${1:-100}; J=${2:-8}; N=${3:-400}
dune build ./tools/fuzz/dsl/fuzz_dsl.exe
OUT=${BURST_OUT:-_build/fuzz-burst}
for k in $(seq 0 $((J - 1))); do
  s=$((S0 + k))
  mkdir -p "$OUT/s$s"
  BARREL_VARIANT=C FUZZ_OUT="$OUT/s$s" _build/default/tools/fuzz/dsl/fuzz_dsl.exe $s $N > "$OUT/s$s/log" 2>&1 &
done
wait

#!/bin/bash
# burst_task.sh SCENARIO [TIMEOUT_S] -- one scenario on a burst worker
# (burst sweep verif/e2e_hw/grid.toml): build gen.exe, run.sh into
# $BURST_OUT, results.txt there.
. burst/env.sh
S=$1; TO=${2:-3600}
export BARREL_VARIANT=${BARREL_VARIANT:-C}
# one build per worker at a time (a second dune would ask the first's RPC)
flock /tmp/e2e_hw_dune.lock dune build ./verif/e2e_hw/gen.exe 2>&1 | tail -20
export MEM=${MEM:-12000000000}
bash verif/e2e_hw/run.sh $S ${BURST_OUT:-out} $TO "${ENGINES:-ric3 kbmc pdr}"
# keep the outputs small: no AIGs, no Verilog
find ${BURST_OUT:-out} \( -name '*.aig' -o -name 'e2e.v' -o -name '*.aim' \) -delete

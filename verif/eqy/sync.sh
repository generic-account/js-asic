#!/bin/bash
# verif/eqy/sync.sh RUN_DIR OUT_DIR -- the pad synchroniser check (sync.py)
# on a run.sh work directory of the chip top: gold and gate.
HERE=$(cd "$(dirname "$0")" && pwd)
R=$1; OUT=$2; mkdir -p $OUT
python3 -I $HERE/sync.py $OUT $R/gold_aig.json $R/gate_aig.json > /dev/null
rc=$?
echo "RESULT pad_sync $(tail -n 1 $OUT/sync.txt)" > $OUT/result.txt
cat $OUT/sync.txt
exit $rc

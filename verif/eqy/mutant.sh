#!/bin/bash
# verif/eqy/mutant.sh RTL.v TOP NETLIST OUT_DIR [FROM TO [N|INSTANCE]]
# Teeth check: retype one gate of NETLIST (default: the middle
# sg13cmos5l_and2_1 -> sg13cmos5l_or2_1, see mutate.py) and run run.sh on the
# mutant. Succeeds (exit 0) only if the check FAILS with a counterexample
# (a partition not equivalent), i.e. the mutation is caught. eqy stops at
# the first failing partition (EQY_KEEP_GOING=0).
HERE=$(cd "$(dirname "$0")" && pwd)
RTL=$1; TOP=$2; NETLIST=$3; OUT=$4
mkdir -p $OUT; OUT=$(cd $OUT && pwd)
shift 4
python3 -I $HERE/mutate.py $NETLIST $OUT/mutant.v "$@" > $OUT/mutate.txt || { cat $OUT/mutate.txt; exit 2; }
inst=$(head -n 1 $OUT/mutate.txt)
EQY_KEEP_GOING=0 bash $HERE/run.sh $RTL $TOP $OUT/mutant.v $OUT/check > /dev/null
rc=$?
cex=$(grep -c "partitions not equivalent" $OUT/check/eqy.log)
if [ $rc -eq 0 ]; then r="MUTANT NOT CAUGHT"; x=1
elif [ "$cex" -gt 0 ]; then r="caught ($cex partitions not equivalent)"; x=0
else r="run failed without a counterexample (rc=$rc)"; x=2; fi
echo "RESULT mutant $r; $inst" | tee $OUT/result.txt
exit $x

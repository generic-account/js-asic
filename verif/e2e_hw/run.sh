#!/bin/bash
# run.sh SCENARIO OUT [TIMEOUT_S] [ENGINES] -- one scenario: generate the
# miter and its mutant (gen.exe), their AIGs, then in parallel each engine
# (default "ric3 kbmc pdr") on the miter and $MUT_ENGINE (default kbmc)
# on the mutant, each capped at
# TIMEOUT_S (default 3600). Appends the result lines to OUT/results.txt.
S=$1; O=$2; TO=${3:-3600}; ENG=${4:-ric3 kbmc pdr}
H=$(cd "$(dirname "$0")" && pwd)
G=${GEN:-$H/../../_build/default/verif/e2e_hw/gen.exe}
command -v yosys > /dev/null || export PATH=$HOME/.local/opt/oss-cad-suite/bin:$PATH
mkdir -p $O
MEM=${MEM:-3000000000}
# the issue rule the owner proves (hw/src/barrel.ml, dsl/src/barrel_model.ml)
export BARREL_VARIANT=${BARREL_VARIANT:-C}
prlimit --data=$MEM -- $G $S $O/$S > $O/$S.gen 2>&1 || { echo "$O/$S gen FAIL 0s $(tail -1 $O/$S.gen)" | tee -a $O/results.txt; exit 2; }
prlimit --data=$MEM -- $G $S $O/$S.mutant -mutant > $O/$S.mutant.gen 2>&1
( cd $O/$S && prlimit --data=$MEM -- yosys -q -l aig.log -s $H/aig.ys > /dev/null 2>&1 ) &
( cd $O/$S.mutant && prlimit --data=$MEM -- yosys -q -l aig.log -s $H/aig.ys > /dev/null 2>&1 ) &
wait
for e in $ENG; do $H/prove.sh $O/$S $e $TO >> $O/$S.res & done
$H/prove.sh $O/$S.mutant ${MUT_ENGINE:-kbmc} $TO >> $O/$S.res &
wait
cat $O/$S.gen $O/$S.mutant.gen $O/$S.res | tee -a $O/results.txt

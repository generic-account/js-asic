#!/bin/bash
# all.sh OUT [TIMEOUT_S] [PAR] -- every scenario (gen.exe -list) through
# run.sh, PAR scenarios at once (default 2; each runs 3 solver jobs).
O=${1:?out dir}; TO=${2:-3600}; P=${3:-2}
H=$(cd "$(dirname "$0")" && pwd)
G=${GEN:-$H/../../_build/default/verif/e2e_hw/gen.exe}
export BARREL_VARIANT=${BARREL_VARIANT:-C}
mkdir -p $O; : > $O/results.txt
$G -list | awk '{print $1}' | xargs -P $P -I{} $H/run.sh {} $O $TO

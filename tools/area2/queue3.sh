#!/bin/bash
S=/tmp/claude-1001/-home-agent-workspace-js-asic/151dc21f-9763-54c9-ad01-3a7a0995d1ae/scratchpad
R=$S/a2run/run.sh
until grep -q Q2DONE $S/a2run/queue2.log; do sleep 15; done
$R lowrisk AREA2=rmop=INC+SAR+TST+ADDC+SUBC+CMPC+SEL+INS+BREV,nonowait,wait1
$R lowmed AREA2=rmop=INC+SAR+TST+ADDC+SUBC+CMPC+SEL+INS+BREV,nonowait,wait1,polys=2,crcw=0
$R base2
echo Q3DONE

#!/bin/bash
S=/tmp/claude-1001/-home-agent-workspace-js-asic/151dc21f-9763-54c9-ad01-3a7a0995d1ae/scratchpad
W=$S/area2; R=$S/a2run/run.sh
until grep -q QDONE $S/a2run/queue1.log; do sleep 15; done
export PATH=$HOME/.opam/js-asic/bin:$PATH
cd $W && nice prlimit --data=1500000000 -- dune build -j 2 hw/bin/gen.exe tools/area2/area2_regs.exe 2>&1 | head -20
echo BUILT
$R poly1 AREA2=polys=1
$R nowide AREA2=nowide
$R isalow AREA2=rmop=INC+SAR+TST+ADDC+SUBC+CMPC+SEL+INS+BREV,nonowait
for n in 6 4 2; do
  CHIP_PKG=R5 CORE_NREGS=$n CORE_RASTAT=1 nice prlimit --data=1500000000 -- ./_build/default/tools/area2/area2_regs.exe OPS > $S/a2run/regsn$n.txt 2> $S/a2run/regsn$n.err
  echo regs$n $(grep TOTAL $S/a2run/regsn$n.txt)
done
echo Q2DONE

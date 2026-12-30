#!/bin/bash
# run.sh NAME [ENV=...]: pkg_area R5 with variant env
S=/tmp/claude-1001/-home-agent-workspace-js-asic/151dc21f-9763-54c9-ad01-3a7a0995d1ae/scratchpad
W=$S/area2; n=$1; shift
D=$S/a2run/$n; rm -rf $D
env "$@" YOSYS=$S/a2run/yosys bash $W/hw/pkg_area.sh ${PKG:-R5} $D > $S/a2run/$n.out 2>&1
tail -1 $S/a2run/$n.out
rm -f $D/*.net.v

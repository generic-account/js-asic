#!/bin/bash
S=/tmp/claude-1001/-home-agent-workspace-js-asic/151dc21f-9763-54c9-ad01-3a7a0995d1ae/scratchpad
R=$S/a2run/run.sh
while pgrep -f area2_regs.exe >/dev/null; do sleep 10; done
$R rf3 AREA2=rfpairs=3
$R rf2 AREA2=rfpairs=2
$R isatrim AREA2=rmop=INC+RDP+EVT,nonowait,nocincnt,noinraw
$R crc4 AREA2=crcw=0
$R crc2 AREA2=crcx=2,crcw=0
$R crc1 AREA2=crcx=1,crcw=0
$R poly1 AREA2=polys=1
$R poly2 AREA2=polys=2
$R nohs AREA2=nohs
$R onalt AREA2=onalt
$R wait1 AREA2=wait1
$R onwait AREA2=onalt,wait1
echo QDONE

#!/bin/bash
# prove.sh DIR ENGINE [TIMEOUT_S] -- one engine on a generated scenario
# DIR (gen.exe): the AIG first (aig.ys, once), then abc. Prints one line
#   DIR ENGINE STATUS SECONDS detail
# and exits 0 PASS / PROVED, 2 FAIL, 1 otherwise. Engines:
#   bmc3   abc bmc3 to DIR/info's depth (frames 0..depth-1 from the end of
#          the folded setup): PASS = no assertion fails in that bound
#   pdr    abc scorr + pdr on all assertions at once: PROVED = unbounded
#   kind   abc scorr + k-induction (ind), up to 64 frames
#   kbmc   rIC3 bmc with kissat to the depth (deep bounds: faster than bmc3)
#   ric3   rIC3 ic3 (unbounded); ric3inn: ic3 with internal signals
# A FAIL names the assertion (design.ywa) and the frame; abc writes the
# counterexample to DIR/ENGINE.cex.
D=$1; E=$2; TO=${3:-3600}
H=$(cd "$(dirname "$0")" && pwd)
command -v yosys-abc > /dev/null || export PATH=$HOME/.local/opt/oss-cad-suite/bin:$PATH
cd "$D" || exit 1
MEM=${MEM:-3000000000}
start=$(date +%s)
if [ ! -s design.aig ]; then
  prlimit --data=$MEM -- yosys -q -l aig.log -s $H/aig.ys > /dev/null 2>&1 || { echo "$D $E ERROR 0s yosys (aig.log)"; exit 1; }
fi
N=$(awk '/^depth/ {print $2}' info)
pre="read_aiger design.aig; fold; strash"
case $E in
  # scorr (signal correspondence from the initial state: sound for bounded
  # and unbounded checks) first: the folded constants halve the latches
  bmc3) cmd="$pre; dc2; scorr; dc2; print_stats; bmc3 -F $N -v; write_cex -n $E.cex" ;;
  pdr) cmd="$pre; dc2; scorr; dc2; print_stats; orpos; pdr -v -T $TO; write_cex -n $E.cex" ;;
  kind) cmd="$pre; dc2; scorr; dc2; print_stats; orpos; ind -F 64 -v; write_cex -n $E.cex" ;;
  kbmc|ric3|ric3inn) ;;
  *) echo "prove.sh: engine $E?"; exit 1 ;;
esac
R=rIC3
case $E in
  kbmc|ric3|ric3inn)
    case $E in
      kbmc) a="-e bmc --bmc-kissat --end $((N-1))" ;;
      ric3) a="-e ic3" ;;
      ric3inn) a="-e ic3 --ic3-inn" ;;
    esac
    prlimit --data=$MEM -- timeout $TO $R $a --witness design.aig > $E.out 2>&1
    rc=$?
    secs=$(( $(date +%s) - start ))
    last=$(grep -oE "bmc depth: [0-9]+" $E.out | tail -1 | grep -oE "[0-9]+$")
    if grep -qx SAT $E.out; then
      # the witness: "1", then b<i> lines naming the bad (assert) indices
      po=$(sed -n '/^SAT$/,$p' $E.out | grep -m1 -oE "^b[0-9]+" | tr -d b)
      fr=$(grep -oE "counter-example in depth [0-9]+" $E.out | grep -oE "[0-9]+$")
      [ -z "$fr" ] && fr=$(( $(sed -n '/^SAT$/,$p' $E.out | grep -cE "^[01]+$") - 3 ))
      echo "$D $E FAIL ${secs}s $(python3 -c "import json,sys; a=json.load(open('design.ywa'))['asserts']; i=int(sys.argv[1]); print('.'.join(a[i]))" $po 2>/dev/null) at frame $fr"; exit 2
    fi
    if grep -qx UNSAT $E.out; then echo "$D $E PROVED ${secs}s unbounded"; exit 0; fi
    if [ $E = kbmc ] && grep -q "reached bound" $E.out; then echo "$D $E PASS ${secs}s frames 0..$((N-1))"; exit 0; fi
    st=UNKNOWN; [ $rc = 124 ] && st=TIMEOUT
    echo "$D $E $st ${secs}s ${last:+no failure in frames 0..$last}"; exit 1 ;;
esac
prlimit --data=$MEM -- timeout $TO yosys-abc -c "$cmd" > $E.out 2>&1
rc=$?
secs=$(( $(date +%s) - start ))
name() { python3 -c "import json,sys; a=json.load(open('design.ywa'))['asserts']; i=int(sys.argv[1]); print('.'.join(a[i]) if i < len(a) else '?')" $1 2>/dev/null; }
cex=$(grep -oE "Output +[0-9]+ of miter .* was asserted in frame +[0-9]+" $E.out | head -1)
if [ -n "$cex" ]; then
  po=$(echo "$cex" | grep -oE "Output +[0-9]+" | grep -oE "[0-9]+"); fr=$(echo "$cex" | grep -oE "[0-9]+$")
  [ $E = pdr ] || [ $E = kind ] && po=or
  echo "$D $E FAIL ${secs}s $(name $po) at frame $fr"; exit 2
fi
if grep -qE "Property proved|Networks are equivalent" $E.out; then echo "$D $E PROVED ${secs}s unbounded"; exit 0; fi
if [ $E = bmc3 ] && grep -qE "No output asserted in $N frames" $E.out; then echo "$D $E PASS ${secs}s frames 0..$((N-1))"; exit 0; fi
last=$(grep -oE "^ *[0-9]+ \+ :" $E.out | tail -1 | grep -oE "[0-9]+")
st=UNKNOWN; [ $rc = 124 ] && st=TIMEOUT
echo "$D $E $st ${secs}s ${last:+no failure in frames 0..$last}"; exit 1

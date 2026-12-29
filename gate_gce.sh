# gate (inside burst): build, tests under default / B / C, formal, formal-pkg B C, e2e of the line boards
. burst/env.sh
O=${BURST_OUT:-/tmp/out}; mkdir -p $O
r() { n=$1; shift; t0=$(date +%s); "$@" > $O/$n.log 2>&1; echo "$n rc=$? $(( $(date +%s)-t0 ))s" | tee -a $O/gate.txt; }
r build dune build
for P in B C; do for t in usb_ls can can_arbitration probe_and_can can_fd can_fd_arbitration dshot_bidir hdlc; do
  CHIP_PKG=$P BARREL_VARIANT=C timeout 3000 _build/default/e2e/test/test_interp.exe $t > $O/e2e_$P.$t.log 2>&1
  echo "e2e $P $t rc=$? $(grep -E '^[a-z_0-9]+ +[a-z_0-9]+ +(PASS|FAIL|SKIP)' $O/e2e_$P.$t.log | cut -c1-200)" | tee -a $O/gate.txt
done & done
for P in default B C; do
  E="CHIP_PKG=$([ $P = default ] || echo $P) BARREL_VARIANT=C"
  r hw_$P env $E dune build @hw/test/runtest --force
  [ $P = default ] || r hwpkg_$P env $E dune build @hw/test_pkg/runtest --force
  r compile_$P env $E dune build @compile/test/runtest --force
  r xcheck_$P env $E dune build @xcheck/runtest --force
  r dsl_$P env $E dune build @dsl/runtest --force
done
mkdir -p _build/gsrc; _build/default/hw/bin/gen.exe _build/gsrc formal > /dev/null
r formal make formal
grep -c "DONE (PASS" $O/formal.log >> $O/gate.txt
for P in B C; do r formalpkg_$P make formal-pkg PKG=$P; grep -h "DONE" _build/formal_$P/f/*/logfile.txt > $O/formalpkg_$P.done 2>/dev/null; done
wait

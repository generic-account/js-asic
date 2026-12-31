#!/bin/bash
# run_all.sh [LIST]: every listed held-out protocol on the core, from a
# worktree root: the core compile report (-core, CHIP_PKG), the bench on
# Core_interp (i/) and on the RTL (e/, E2E_CORE=1, the core reference),
# one process per bench in parallel. LIST (default: probe/list1..4.txt together) lines:
#   NAME SRC MAX_CYCLES [VAR=value ...]   (SRC: docs/studies/heldout-N-src)
# Output: $OUT/NAME.{core,interp,e2e} (OUT = $BURST_OUT or h3build/out) and
# $OUT/summary.txt. ONLY=interp|e2e runs one side. JOBS: parallelism.
# On GCE: burst run --backend gce --machine c2d-standard-16 --wait -- bash -c
#   '. burst/env.sh && bash docs/studies/heldout-5-src/probe/run_all.sh'
set -e
P=$(cd "$(dirname "$0")" && pwd)
export CHIP_PKG=${CHIP_PKG:-R5}
OUT=${BURST_OUT:-h3build/out}; mkdir -p "$OUT"
L=$(cat ${1:-$P/list[1-4].txt} | awk '!/^#/ && NF')
echo "$L" | while read -r n src _; do bash "$P/mk.sh" "$n" "$src" > /dev/null; done
dune build -j ${BUILD_JOBS:-2} $(echo "$L" | awk '{print "./h3build/"$1"/i/main.exe ./h3build/"$1"/e/main.exe"}') 2>&1 | tail -30
echo "${BASE:-$(git rev-parse --short HEAD 2>/dev/null)} $CHIP_PKG" > "$OUT/base.txt"
# the bench env (BIT=13, ...) applies to -core too: a board may size itself from it
echo "$L" | while read -r n _ _ e; do env $e ./_build/default/h3build/$n/i/main.exe -core > "$OUT/$n.core" 2>&1 || true; done
run() { side=$1; shift; echo "$L" | xargs -P "${JOBS:-$(nproc)}" -L 1 bash -c '
  n=$0; c=$2; shift 2; s=$(date +%s)
  if [ "'$side'" = interp ]; then env "$@" timeout ${T_TIMEOUT:-3000} ./_build/default/h3build/$n/i/main.exe > "'"$OUT"'/$n.interp" 2>&1; echo "exit $? secs $(( $(date +%s) - s ))" >> "'"$OUT"'/$n.interp"
  else env "$@" E2E_CORE=1 E2E_OUT=/dev/stdout E2E_MAX_CYCLES=$c timeout ${E2E_TIMEOUT:-6000} ./_build/default/h3build/$n/e/main.exe > "'"$OUT"'/$n.e2e" 2>&1; echo "exit $? secs $(( $(date +%s) - s ))" >> "'"$OUT"'/$n.e2e"; fi'; }
[ "$ONLY" != e2e ] && run interp
[ "$ONLY" != interp ] && run e2e
echo "$L" | while read -r n _; do
  echo "== $n"; grep -E "core stmts|image|NO CORE|ERROR|EXCEPTION" "$OUT/$n.core" | cut -c1-250
  [ -f "$OUT/$n.interp" ] && grep -E "failures|^core |exit " "$OUT/$n.interp" | cut -c1-250
  [ -f "$OUT/$n.e2e" ] && grep -E "^e2e |exit " "$OUT/$n.e2e" | cut -c1-300
done | tee "$OUT/summary.txt"

#!/usr/bin/env bash
# The OCaml half of an oracle run alone: one target's board-test and
# scenario traces, one process per test or case, into
# OUT/<target>/{capture,gen/<scen>}. It needs no sigrok or cocotb, so it
# can run on a burst worker (the RTL's traces are slow):
#   burst run --backend gce -- bash -c '. burst/env.sh && verif/oracle/traces.sh rtl $BURST_OUT "uart_tx:40 ..."'
# then, here: run.py --target rtl --out OUT --no-capture --no-gen.
#   traces.sh TARGET OUT "SCEN:N ..." [TEST ...]   (no TEST: every board test); NO_TESTS=1: none
set -uo pipefail
target=$1 out=$2 scens=$3
shift 3
cd "$(dirname "$0")/../.."
dune build ./verif/oracle/bin/oracle_main.exe ./verif/oracle/bin_rtl/oracle_main.exe || exit 1
d=bin
[ "$target" = rtl ] && d=bin_rtl
exe=$PWD/_build/default/verif/oracle/$d/oracle_main.exe
export E2E_MAX_CYCLES=${E2E_MAX_CYCLES:-20000000}
jobs=${JOBS:-$(nproc)}
mkdir -p "$out/$target/capture"
tests=("$@")
[ ${#tests[@]} -gt 0 ] || [ -n "${NO_TESTS:-}" ] || mapfile -t tests < <("$exe" list | awk '$1=="test"{print $2}')
{
  for t in "${tests[@]}"; do echo "capture $out/$target/capture $t"; done
  for sn in $scens; do
    s=${sn%%:*} n=${sn##*:}
    mkdir -p "$out/$target/gen/$s"
    # case k of gen's N with seed 1: run.py's default
    for k in $(seq 1 "$n"); do echo "gencase $out/$target/gen/$s $s $k 1"; done
  done
} | xargs -P "$jobs" -L 1 bash -c 'timeout ${CASE_TIMEOUT:-5400} "$0" "$@" > /dev/null || echo "failed or timed out: $*"' "$exe"
echo "traces: $(find "$out/$target" -name '*.json' | wc -l)"

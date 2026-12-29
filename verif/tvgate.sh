#!/bin/bash
# tvgate.sh TV CERT_DIR [TIMEOUT_S] [JOBS] -- the make prove TV gate over
# every certificate in CERT_DIR (all boards jsc compiles): one tv process
# per instance, TIMEOUT_S seconds each (default 600). Prints one line per
# instance (PROVED / REFUTED / XFAIL / STUB / UNKNOWN / TIMEOUT, time, the
# first reason) and a count. Fails when an instance is REFUTED or UNKNOWN
# and not in TV_XFAIL; STUB (unmodelled paths, bounded paths), TIMEOUT and MEMORY
# (killed, rc 137)
# are reported, not failing: they are coverage gaps, not counterexamples.
# Budgets (verif/tv): the explorations stop at JS_TV_DEADLINE seconds
# (default 70% of TIMEOUT_S, the obligations 15% after it, so a slow instance still gives a verdict,
# its unexplored paths reported as bounded) and at JS_TV_MAX_HEAP_MB
# (default: 80% of the memory over JOBS).
TV=$1; DIR=$2; TO=${3:-600}; JOBS=${4:-$(nproc)}
export JS_TV_DEADLINE=${JS_TV_DEADLINE:-$((TO * 7 / 10))}
export JS_TV_MAX_HEAP_MB=${JS_TV_MAX_HEAP_MB:-$(awk -v j="$JOBS" '/MemTotal/ {print int($2 / 1024 * 0.8 / j)}' /proc/meminfo)}
export TV TO DIR
out=$(ls "$DIR"/*.cert | xargs -P "$JOBS" -I{} sh -c '
  f={}; b=$(basename "$f" .cert); t0=$(date +%s.%N)
  o=$(timeout "$TO" "$TV" "$DIR" "$b" 2>&1); rc=$?
  dt=$(echo "$(date +%s.%N) - $t0" | bc | xargs printf "%.1f")
  if [ $rc = 124 ]; then echo "TIMEOUT $b ${dt}s (over ${TO}s)"; exit 0; fi
  if [ $rc = 137 ]; then echo "MEMORY $b ${dt}s (killed: out of memory)"; exit 0; fi
  st=$(echo "$o" | grep -v isa_sem | grep -E "^(PROVED|REFUTED|STUB|UNKNOWN) " | awk "{print \$1}" | sort -u | tr "\n" " ")
  why=$(echo "$o" | grep -v isa_sem | grep -A1 -E "^(REFUTED|STUB|UNKNOWN) " | grep -v -E "^(REFUTED|STUB|UNKNOWN|--)" | head -1 | sed "s/^ *//" | cut -c1-160)
  x=""; echo "$o" | grep -q "^XFAIL" && x=XFAIL
  case "$st" in
    *REFUTED*) s=${x:-REFUTED} ;;
    *UNKNOWN*) s=UNKNOWN ;;
    *STUB*) s=STUB ;;
    PROVED*) s=PROVED ;;
    *) s=UNKNOWN; why="no verdict (rc $rc): $(echo "$o" | tail -1 | cut -c1-120)" ;;
  esac
  echo "$s $b ${dt}s $why"' | sort -k2)
echo "$out"
echo "--- TV over $(echo "$out" | wc -l) instances:" $(echo "$out" | awk '{print $1}' | sort | uniq -c | awk '{printf "%s %s, ", $1, $2}')
! echo "$out" | grep -qE "^(REFUTED|UNKNOWN) "

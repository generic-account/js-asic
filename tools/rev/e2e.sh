#!/bin/bash
# e2e.sh E2E_EXE OUT_DIR [JOBS] -- every board test of dsl/interp/test
# against the barrel chip RTL (e2e/), one process per test, JOBS at a time
# (default: the CPUs). Writes OUT_DIR/<test>.log and OUT_DIR/e2e.txt (the
# "e2e ..." and "isa ..." lines of all tests) and OUT_DIR/times.txt (each
# test's wall seconds). The RTL's cycle cap per test: e2e/interp.ml
# long_tests (E2E_MAX_CYCLES overrides it for all).
set -e
EXE=$1; OUT=$2; JOBS=${3:-$(nproc)}
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$OUT"; rm -f "$OUT"/*.out "$OUT"/*.log "$OUT"/times.txt
# the test names: the (name, f) pairs of the test lists
TESTS=$(grep -ho '("[a-z0-9_]*", [a-z0-9_]*)' "$ROOT"/dsl/interp/test/t_*.ml "$ROOT"/dsl/interp/test/test_interp.ml | sed 's/("\([^"]*\)".*/\1/')
export OUT EXE
printf '%s\n' $TESTS | xargs -P "$JOBS" -I{} sh -c 's=$(date +%s); E2E_OUT="$OUT/{}.out" prlimit --data=3000000000 -- "$EXE" {} > "$OUT/{}.log" 2>&1 || true; echo "{} $(( $(date +%s) - s ))" >> "$OUT/times.txt"'
cat "$OUT"/*.out 2>/dev/null | grep '^e2e ' > "$OUT/e2e.txt" || true
grep -h '^isa ' "$OUT"/*.out 2>/dev/null | head -1 >> "$OUT/e2e.txt" || true
# a test whose program the checker refuses for the chip's capacity (Proto's
# "program X: ..." Invalid_argument: threads, slots, ports of the package)
# never reaches the RTL: a SKIP with the checker's reason, not a CRASH
for t in $TESTS; do
  grep -q "^e2e $t " "$OUT/e2e.txt" && continue
  r=$(grep -m1 -o 'raised Invalid_argument("program [^"]*' "$OUT/$t.log" | sed 's/^raised Invalid_argument("//' | sed 's/\\n/; /g')
  if [ -n "$r" ]; then echo "e2e $t - SKIP checker: $r" >> "$OUT/e2e.txt"
  else echo "e2e $t - CRASH $(tail -1 "$OUT/$t.log" | tr -d '\n')" >> "$OUT/e2e.txt"; fi
done
echo "e2e: $(grep -c ' PASS ' "$OUT/e2e.txt" || true) pass, $(grep -c ' FAIL ' "$OUT/e2e.txt" || true) fail, $(grep -c ' SKIP ' "$OUT/e2e.txt" || true) skip, $(grep -c ' CRASH ' "$OUT/e2e.txt" || true) crash"

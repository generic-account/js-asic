#!/bin/bash
# e2e.sh E2E_EXE OUT_DIR [JOBS] -- the e2e grid against the barrel chip
# RTL (e2e/, the core reference): every kept scenario (e2e/scenarios/
# <test>.scn) and every registered program's generated bench (gen:<name>,
# e2e/gen.ml: E2E_EXE list names them), one process each, JOBS at a time
# (default: the CPUs). Writes OUT_DIR/<test>.log and OUT_DIR/e2e.txt (the
# "e2e ..." and "isa ..." lines of all) and OUT_DIR/times.txt (each one's
# wall seconds). The RTL's cycle cap per test: e2e/caps.ml (the one table;
# E2E_MAX_CYCLES overrides it for all). Its tests run first, longest
# first, so the long ones overlap the rest; E2E_LONG=0 leaves out those
# over 1M cycles (ir_nec: ~25 min), a SKIP each. E2E_ONLY="t ...": those.
# The oracles (verif/oracle: sigrok's decoders, cocotbext) are cells too,
# oracle:<protocol>/<kind> (verif/oracle/e2e_cells.py), where their
# Python venv and sigrok are (ORACLE_PY, default ~/build-cache/verifvenv;
# E2E_ORACLES=0: none): run.py over the core programs on the interpreter
# and the RTL (ORACLE_TARGETS), after the tests; elsewhere one SKIP cell.
set -e
EXE=$1; OUT=$2; JOBS=${3:-$(nproc)}
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$OUT"; rm -f "$OUT"/*.out "$OUT"/*.log "$OUT"/times.txt
SCN=$(ls "$ROOT"/e2e/scenarios/*.scn | xargs -n1 basename | sed 's/\.scn$//')
GEN=$("$EXE" list)
TESTS="$SCN $GEN"
[ -n "$E2E_ONLY" ] && TESTS="$E2E_ONLY"
CAPS=$(grep -o '("[a-z0-9_]*", [0-9_]*)' "$ROOT/e2e/caps.ml" | sed 's/("\([a-z0-9_]*\)", \([0-9_]*\))/\2 \1/' | awk '{gsub("_", "", $1); print}' | sort -rn)
LONG=$(echo "$CAPS" | awk '{print $2}')
if [ "${E2E_LONG:-1}" = 0 ]; then SKIPPED=$(echo "$CAPS" | awk '$1 > 1000000 {print $2}'); else SKIPPED=""; fi
ORDER=$( (printf '%s\n' $LONG; printf '%s\n' $TESTS) | awk 'NF && !seen[$0]++' | grep -Fxv -f <(printf '%s\n' $SKIPPED "") || true)
ORDER=$(printf '%s\n' $ORDER | grep -Fx -f <(printf '%s\n' $TESTS) || true)
export OUT EXE ROOT
printf '%s\n' $ORDER | xargs -P "$JOBS" -I{} sh -c 's=$(date +%s); case {} in gen:*) a={} ;; *) a="$ROOT/e2e/scenarios/{}.scn" ;; esac; E2E_OUT="$OUT/{}.out" prlimit --data=3000000000 -- "$EXE" "$a" > "$OUT/{}.log" 2>&1 || true; echo "{} $(( $(date +%s) - s ))" >> "$OUT/times.txt"'
cat "$OUT"/*.out 2>/dev/null | grep '^e2e ' > "$OUT/e2e.txt" || true
grep -h '^isa ' "$OUT"/*.out 2>/dev/null | head -1 >> "$OUT/e2e.txt" || true
for t in $SKIPPED; do echo "e2e $t - SKIP E2E_LONG=0 (e2e/caps.ml: over 1M cycles)" >> "$OUT/e2e.txt"; done
if [ -z "$E2E_ONLY" ] && [ "${E2E_ORACLES:-1}" != 0 ]; then
  OPY=${ORACLE_PY:-$HOME/build-cache/verifvenv/bin/python}
  if [ -x "$OPY" ] && [ -d "$HOME/build-cache/libsigrokdecode" ]; then
    (cd "$ROOT" && "$OPY" verif/oracle/run.py --target "${ORACLE_TARGETS:-interp,rtl}" --jobs "$JOBS" --out "$OUT/oracles" > "$OUT/oracles.log" 2>&1) || true
    if [ -e "$OUT/oracles/results.json" ]; then "$OPY" "$ROOT/verif/oracle/e2e_cells.py" "$OUT/oracles/results.json" >> "$OUT/e2e.txt"
    else echo "e2e oracle:all - CRASH $(tail -1 "$OUT/oracles.log" | tr -d '\n')" >> "$OUT/e2e.txt"; fi
  else
    echo "e2e oracle:all - SKIP no oracle venv / sigrok here ($OPY, ~/build-cache/libsigrokdecode; docs/verification-oracles.md)" >> "$OUT/e2e.txt"
  fi
fi
for t in $ORDER; do
  grep -q "^e2e $t " "$OUT/e2e.txt" && continue
  echo "e2e $t - CRASH $(tail -1 "$OUT/$t.log" | tr -d '\n')" >> "$OUT/e2e.txt"
done
echo "e2e: $(grep -c ' PASS ' "$OUT/e2e.txt" || true) pass, $(grep -c ' FAIL ' "$OUT/e2e.txt" || true) fail, $(grep -c ' SKIP ' "$OUT/e2e.txt" || true) skip, $(grep -c ' CRASH ' "$OUT/e2e.txt" || true) crash"

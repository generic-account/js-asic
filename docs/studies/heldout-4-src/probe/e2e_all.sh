#!/bin/bash
# e2e_all.sh [CAPS]: every set-4 protocol's RTL e2e at CHIP_PKG=C, in
# parallel (one process per bench), from a worktree root. CAPS (default
# probe/e2e_caps.txt) lines: NAME MAX_CYCLES [VAR=value ...] (bench env). Output: $OUT/NAME.e2e
# (OUT = $BURST_OUT or h3build/e2e). Run on GCE:
#   burst run --backend gce --machine c2d-standard-16 --wait -- bash -c '. burst/env.sh && bash docs/studies/heldout-4-src/probe/e2e_all.sh'
set -e
P=$(cd "$(dirname "$0")" && pwd); CAPS=${1:-$P/e2e_caps.txt}
OUT=${BURST_OUT:-h3build/e2e}; mkdir -p "$OUT"
NAMES=$(awk '!/^#/ && NF {print $1}' "$CAPS")
for n in $NAMES; do bash "$P/mk.sh" "$n" > /dev/null; done
dune build $(for n in $NAMES; do echo ./h3build/$n/e/main.exe; done) 2>&1 | tail -30
echo "${BASE:-$(git rev-parse --short HEAD 2>/dev/null)}" > "$OUT/base.txt"
awk '!/^#/ && NF' "$CAPS" | xargs -P "${JOBS:-$(nproc)}" -L 1 bash -c \
  'n=$0; c=$1; shift; s=$(date +%s); env "$@" CHIP_PKG=C E2E_OUT=/dev/stdout E2E_MAX_CYCLES=$c timeout ${E2E_TIMEOUT:-6000} ./_build/default/h3build/$n/e/main.exe > "'"$OUT"'/$n.e2e" 2>&1; echo "exit $? secs $(( $(date +%s) - s ))" >> "'"$OUT"'/$n.e2e"'
for n in $NAMES; do echo "== $n"; grep -E "^e2e |exit " "$OUT/$n.e2e" | cut -c1-300; done | tee "$OUT/summary.txt"

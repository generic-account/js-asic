#!/usr/bin/env bash
# every refused program's witness replayed on the RTL (e2e wit:KEY), J at once
set -u
J=${J:-$(nproc)}
OUT=${OUT:-wit-all.txt}
dune build -j "$J" e2e/run/e2e_run.exe compile/core/bin/corec.exe || exit 1
D=$(mktemp -d)
printf '%s\n' "$@" | xargs -P "$J" -I{} bash -c 'timeout ${WIT_TIMEOUT:-3000} ./_build/default/e2e/run/e2e_run.exe wit:{} 2>&1 | grep -v "^  " > '"$D"'/{}.txt'
cat "$D"/*.txt > "$OUT"; rm -rf "$D"

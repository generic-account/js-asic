#!/bin/bash
# verify.sh [WORKTREE] -- round-2 per-item gate: dune build, hw tests (A/B/C),
# xcheck (A/B/C), compile tests, dsl tests, make formal, make prove (TV +
# spec layer, docs/verification.md). One line per step.
# SKIP="formal hwB" etc. to skip steps. Logs in $WT/_build/verify/.
WT=${1:-$PWD}; cd "$WT" || exit 2
export PATH=$HOME/.opam/js-asic/bin:$PATH:$HOME/.local/opt/oss-cad-suite/bin
L=$WT/_build/verify; mkdir -p "$L"
skip() { [[ " $SKIP " == *" $1 "* ]]; }
run() { local name=$1; shift; if skip $name; then echo "$name SKIP"; return; fi
  local t0=$(date +%s); "$@" > "$L/$name.log" 2>&1; local rc=$?
  echo "$name rc=$rc $(( $(date +%s)-t0 ))s $( [ $rc = 0 ] || tail -3 "$L/$name.log" | tr '\n' ' ' | cut -c1-300)"; }
run build dune build
for v in A B C; do run hw$v env BARREL_VARIANT=$v dune build @hw/test/runtest --force; done
for v in A B C; do run xcheck$v env BARREL_VARIANT=$v dune build @xcheck/runtest --force; done
run compile dune build @compile/test/runtest --force
run dsl dune build @dsl/runtest --force
formal() { mkdir -p _build/verify/src && _build/default/hw/bin/gen.exe --top barrel _build/verify/src formal && make formal; }
run formal formal
run prove make prove
skip prove || grep -E "^--- |^(REFUTED|STUB|UNKNOWN) " "$L/prove.log" | cut -c1-160
skip formal || echo "formal: $(grep -c 'DONE (PASS' "$L/formal.log") PASS, $(grep -c 'DONE (FAIL\|DONE (ERROR' "$L/formal.log") FAIL"
for v in A B C; do skip xcheck$v || grep -h 'instances' "$L/xcheck$v.log" | tail -1 | sed "s/^/xcheck$v: /"; done

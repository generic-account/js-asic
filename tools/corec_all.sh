#!/usr/bin/env bash
# corec over every board (HELDOUT=1: the held-out ones too), one board a
# process, J at once (default: the CPUs): the gate's "corec over every
# board" in minutes instead of an hour. Output: OUT (default
# corec-all.txt) in the registry's order, then corec's two lists over the
# whole run (-lists). Each board's time in OUT.times.
set -u
OUT=${OUT:-corec-all.txt}
J=${J:-$(nproc)}
EXE=./_build/default/compile/core/bin/corec.exe
dune build -j "$J" compile/core/bin/corec.exe || exit 1
D=$(mktemp -d)
"$EXE" -list > "$D/boards"
n=0
while read -r b; do n=$((n + 1)); printf '%04d %s\n' "$n" "$b"; done < "$D/boards" |
  xargs -P "$J" -L 1 bash -c 's=$(date +%s); timeout ${BOARD_TIMEOUT:-3000} '"$EXE"' "$1" > '"$D"'/"$0".txt 2>&1 || echo "$1: corec exit $?" >> '"$D"'/"$0".txt; echo "$1 $(( $(date +%s) - s ))s" > '"$D"'/"$0".time'
cat "$D"/[0-9]*.txt > "$OUT"
cat "$D"/[0-9]*.time > "$OUT.times"
"$EXE" -lists "$OUT" >> "$OUT" 2>/dev/null || true
rm -rf "$D"

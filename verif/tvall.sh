#!/bin/bash
# tvall.sh CERT_DIR [TIMEOUT_S] [JOBS] -- the all-boards TV survey
# (docs/verification.md "All boards"): tv on every certificate in
# CERT_DIR, one process each, TIMEOUT_S seconds each (default 60);
# prints one line per instance: board/instance STATUS time first-line.
TV=${TV:-_build/default/verif/tv/tv_main.exe}
DIR=$1; TO=${2:-60}; JOBS=${3:-4}
export TV TO DIR
ls "$DIR"/*.cert | xargs -P "$JOBS" -I{} sh -c '
  f={}; b=$(basename "$f" .cert); t0=$(date +%s.%N)
  out=$(timeout "$TO" "$TV" "$DIR" "$b" 2>&1); rc=$?
  t1=$(date +%s.%N); dt=$(echo "$t1 - $t0" | bc)
  if [ $rc = 124 ]; then echo "$b TIMEOUT ${dt}s"; else
    line=$(echo "$out" | grep -v "isa_sem" | grep -E "^(PROVED|REFUTED|STUB|UNKNOWN)" | head -1)
    st=$(echo "$line" | awk "{print \$1}")
    why=$(echo "$out" | grep -v isa_sem | grep -A1 -E "^(REFUTED|STUB|UNKNOWN)" | sed -n 2p | sed "s/^ *//" | cut -c1-220)
    bnd=$(echo "$out" | grep -E "paths cut by the exploration bound" | head -1 | cut -c1-80)
    echo "$b $st ${dt}s $why${bnd:+ [bounded]}"
  fi' | sort

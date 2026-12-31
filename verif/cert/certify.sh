#!/usr/bin/env bash
# make certify's validator step: cc on each certificate alone, under a
# timeout, its result printed as it lands (one line an image; a run cut
# short, e.g. by a burst task's limit, keeps every line so far).
#   bash verif/cert/certify.sh CC DIR [TIMEOUT_S]
# CC: the validator's command (cc.exe); DIR: corec -cert's output;
# TIMEOUT_S (default 1800): per image, a TIMEOUT line past it. Exit 1 if
# any image is not PROVED (cc's own exit, or a timeout), 0 else. The
# lines also go to DIR/cc.txt.
set -u
CC=${1:?cc}; DIR=${2:?dir}; TO=${3:-1800}
bad=0; n=0
: > "$DIR/cc.txt"
for f in "$DIR"/*.ccert; do
  [ -e "$f" ] || continue
  n=$((n + 1))
  t0=$(date +%s)
  out=$(timeout "$TO" $CC "$f" 2>"${f%.ccert}.err"); r=$?
  if [ $r = 124 ]; then out=$(printf '%-32s TIMEOUT after %d s' "$(basename "$f" .ccert)" "$TO"); fi
  if [ -z "$out" ]; then out=$(printf '%-32s ERROR exit %d after %d s' "$(basename "$f" .ccert)" $r $(( $(date +%s) - t0 ))); fi
  echo "$out" | tee -a "$DIR/cc.txt"
  [ $r = 0 ] || bad=1
done
echo "certify: $n images, $(grep -c ' PROVED (' "$DIR/cc.txt") PROVED" | tee -a "$DIR/cc.txt"
exit $bad

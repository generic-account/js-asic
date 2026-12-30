#!/bin/bash
# One GDS run: bash task.sh NAME. designs/NAME/ holds src/ (config.json and its files, TT layout: dir::../tt/
# is tt-support-tools) and info.yaml. Runs the LibreLane Classic flow through signoff, then the TT precheck,
# and writes $BURST_OUT/metrics.json (summary.py), logs, reports and the GDS.
# Optional designs/NAME/flow.env: LL_ARGS (extra librelane args, e.g. --to/--from), LL_TIMEOUT (s; keep it
# below burst --max-hours so the steps below still run). $OUT/live/ holds step reports copied while it runs.
set -uo pipefail
NAME="${1:?name}"
export HOME="${HOME:-/tmp/gdshome}"; mkdir -p "$HOME"
HERE="$(cd "$(dirname "$0")" && pwd)"
. "$HERE/env.sh"
OUT="${BURST_OUT:-$HERE/out/$NAME}"; mkdir -p "$OUT"
W="$HOME/w/$NAME"; rm -rf "$W"; mkdir -p "$W"
cp -r "$HERE/designs/$NAME/." "$W/"
ln -s "$E/tt" "$W/tt"
LL_ARGS=""; LL_TIMEOUT=26000
[ -f "$W/flow.env" ] && . "$W/flow.env"
LLP=$(cat "$E/ll.path")
cd "$W" && mkdir -p runs/wokwi
# librelane_plugin_*.py in the design dir (as tt_tool runs `python -m librelane` from the repo root)
export PYTHONPATH="$W${PYTHONPATH:+:$PYTHONPATH}"
echo "== $(date -u +%FT%TZ) librelane $NAME on $(nproc) cpus, $(free -g | awk '/Mem/{print $2}') GB"
# Live copy of each step's small reports and logs (STA summaries, GRT/DRT logs, DRC reports) into
# $OUT/live every 2 min: burst uploads $OUT when --max-hours stops the task, so these survive a stop
# that skips the end of this script.
live() {
  while sleep 120; do
    [ -d runs/wokwi ] || continue
    (cd runs/wokwi && find . -type f -size -8M \( -name '*.rpt' -o -name '*.log' -o -name '*.drc' \
       -o -name '*.json' -o -name '*.csv' \) -newer "$OUT/.live" -print0 2>/dev/null \
       | xargs -0 -r cp --parents -t "$OUT/live" 2>/dev/null)
    touch -d "-130 seconds" "$OUT/.live"
  done
}
mkdir -p "$OUT/live"; touch -d "2000-01-01" "$OUT/.live"
live & LIVE_PID=$!
t0=$(date +%s)
timeout --signal=INT --kill-after=300 "$LL_TIMEOUT" \
  "$E/bin/nix-portable" nix "${NIXOPTS[@]}" shell "$LLP" --command \
  librelane --pdk-root "$E/pdk" --pdk ihp-sg13cmos5l --run-tag wokwi --force-run-dir runs/wokwi \
  --hide-progress-bar $LL_ARGS src/config.json > "$OUT/librelane.log" 2>&1
rc=$?
t1=$(date +%s)
echo "librelane rc=$rc in $(( (t1-t0)/60 )) min"
kill $LIVE_PID 2>/dev/null
# TT submission layout + precheck (only if the flow wrote a final GDS)
pre_rc=""
TOP=$(python3 -c 'import json;print(json.load(open("src/config.json"))["DESIGN_NAME"])')
if [ -f "runs/wokwi/final/gds/$TOP.gds" ]; then
  mkdir -p tt_submission
  cp "runs/wokwi/final/gds/$TOP.gds" "runs/wokwi/final/lef/$TOP.lef" tt_submission/
  cp "runs/wokwi/final/nl/$TOP.nl.v" "tt_submission/$TOP.v"
  MAGIC=$(grep -- '-magic-vlsi-[0-9.]*$' "$E/closure.txt" | head -1)
  KL=$(grep -- '-klayout-[0-9.]*$' "$E/closure.txt" | head -1)
  (cd "$E/tt/precheck" && rm -rf reports && mkdir -p reports && PDK_ROOT="$E/pdk" PDK=ihp-sg13cmos5l \
     timeout 7200 "$E/bin/nix-portable" nix "${NIXOPTS[@]}" shell "$MAGIC" "$KL" --command \
     "$E/venv/bin/python" precheck.py --gds "$W/tt_submission/$TOP.gds" --tech ihp-sg13cmos5l) > "$OUT/precheck.log" 2>&1
  pre_rc=$?
  cp -r "$E/tt/precheck/reports" "$OUT/precheck_reports" 2>/dev/null
  echo "precheck rc=$pre_rc"
  gzip -c "tt_submission/$TOP.gds" > "$OUT/$TOP.gds.gz"
fi
# the final netlists (make eqy NETLIST=: gates vs RTL)
for v in nl pnl; do
  [ -f "runs/wokwi/final/$v/$TOP.$v.v" ] && gzip -c "runs/wokwi/final/$v/$TOP.$v.v" > "$OUT/$TOP.$v.v.gz"
done
# Fmax per corner: rerun the signoff STA on the routed design (RCX parasitics) at longer clock periods
if [ -f "runs/wokwi/final/gds/$TOP.gds" ] && [ -n "${FMAX_PERIODS-16.667 20 22.5 25 30}" ]; then
  RCX=$(ls -d runs/wokwi/*-openroad-rcx 2>/dev/null | tail -1)
  for P in ${FMAX_PERIODS-16.667 20 22.5 25 30}; do
    mkdir -p runs/fmax_$P
    timeout 1800 "$E/bin/nix-portable" nix "${NIXOPTS[@]}" shell "$LLP" --command \
      librelane --pdk-root "$E/pdk" --pdk ihp-sg13cmos5l --run-tag fmax_$P --force-run-dir runs/fmax_$P \
      --hide-progress-bar --only OpenROAD.STAPostPNR --with-initial-state "$RCX/state_out.json" \
      -c CLOCK_PERIOD=$P src/config.json > "$OUT/fmax_$P.log" 2>&1
    cp runs/fmax_$P/*-openroad-stapostpnr/summary.rpt "$OUT/fmax_$P.summary.rpt" 2>/dev/null
  done
fi
python3 "$HERE/summary.py" runs/wokwi "$OUT" --rc "$rc" --precheck-rc "$pre_rc" --minutes $(( (t1-t0)/60 )) --name "$NAME"
# logs and reports (small), not the big intermediate views
(cd runs/wokwi && tar czf "$OUT/run_logs.tgz" --exclude='*.odb' --exclude='*.gds' --exclude='*.def' \
   --exclude='*.spef' --exclude='*.sdf' --exclude='*.nl.v' --exclude='*.pnl.v' --exclude='*.mag' --exclude='*.lib' \
   --exclude='*.spice' --exclude='*.vh' --exclude='*.lef' --exclude='*.klayout.gds' --exclude='*.magic.gds' . )
cp runs/wokwi/final/metrics.json "$OUT/ll_metrics.json" 2>/dev/null
cp runs/wokwi/resolved.json "$OUT/" 2>/dev/null
# the routed DEF for diagnosis when routing failed
if [ ! -f "runs/wokwi/final/gds/$TOP.gds" ]; then
  d=$(ls -d runs/wokwi/*-openroad-detailedrouting 2>/dev/null | tail -1)
  [ -n "$d" ] && gzip -c "$d"/*.def > "$OUT/drt.def.gz" 2>/dev/null
fi
exit 0

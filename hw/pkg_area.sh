#!/bin/bash
# pkg_area.sh PKG OUT_DIR -- area and longest path (hw/barrel_area.sh's
# method) of the whole barrel chip of package PKG (hw/pkg/pkg.ml):
# OUT_DIR/tt_um_generic_account_js_asic.{stat,log,sta}
set -e
P=$1; D=$2; mkdir -p "$D/src" "$D/formal_unused"
ROOT=$(cd "$(dirname "$0")/.." && pwd)
GEN=${GEN:-$ROOT/_build/default/hw/bin/gen.exe}
CHIP_PKG=$P "$GEN" "$D/src" "$D/formal_unused" > /dev/null
BLOCKS="$D/src/tt_um_generic_account_js_asic.v" "$ROOT/hw/barrel_area.sh" true "$D"

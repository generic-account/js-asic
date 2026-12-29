#!/bin/bash
# check.sh OUT PKG -- structural checks of the silicon build of bchip
# (gen --top barrel) for package PKG (default or a hw/pkg/pkg.ml package):
# yosys check (multiple drivers, undriven), cdc.py (pad inputs: 2-flop
# synchronisers only; one reset source; every gated clock an ICG of clk
# and a low-transparent latch), loops.py (no purely combinational loop;
# latch loops listed). Needs BARREL_VARIANT, yosys, a built hw/bin/gen.exe.
set -e
OUT=$(realpath -m $1); PKG=$2
ROOT=$(cd "$(dirname "$0")/../.." && pwd); C=$ROOT/tools/chipcheck
mkdir -p $OUT/f
CHIP_PKG=$([ $PKG = default ] || echo $PKG) $ROOT/_build/default/hw/bin/gen.exe --top barrel $OUT $OUT/f > /dev/null
V=$OUT/tt_um_generic_account_js_asic.v
yosys -q -l $OUT/yosys.log -p "read_verilog $C/cells_beh.v; read_verilog $ROOT/src/RM_IHPSG13_1P_1024x16_c2_bm_bist.bb.v $ROOT/src/RM_IHPSG13_1P_1024x32_c2_bm_bist.bb.v $ROOT/src/RM_IHPSG13_2P_1024x16_c2_bm_bist.bb.v; read_verilog $V; hierarchy -top tt_um_generic_account_js_asic; proc; tee -o $OUT/check.txt check; flatten; opt_clean; tee -o $OUT/stat.txt stat; write_json $OUT/chip.json" > /dev/null 2>&1
echo "yosys check: $(grep -c 'multiple\|undriven\|conflict' $OUT/check.txt || true) driver problems; $(grep -E '\$adlatch|\$adff' $OUT/stat.txt | xargs)"
python3 -I $C/cdc.py $OUT/chip.json | grep -v '^ui_in\[\|^uio_in\[' || { echo CDC FAIL; exit 1; }
python3 -I $C/loops.py $OUT/chip.json || { echo LOOP FAIL; exit 1; }

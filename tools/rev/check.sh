#!/bin/bash
# check.sh HAND_BUILD_DIR OUT_DIR -- the checker (JS_ASIC_TARGET=barrel)
# per board. Declaring a process or program runs its checks and raises on
# the first failure, at module initialisation, so one executable per
# board: its protocol file(s) and the board's program (dsl/examples
# boards.ml's definition, or the fanout file's own). Writes
# OUT_DIR/check.txt: "check <board> <ok|FAIL> <first error>".
set -e
H=$1; OUT=$2
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
export PATH=$HOME/.opam/js-asic/bin:$PATH
export OCAMLPATH=${OCAMLPATH:-$HOME/.opam/js-asic/lib}
RT=hardcaml
mkdir -p "$OUT/check"; : > "$OUT/check.txt"
EX=$ROOT/dsl/examples; FO=$ROOT/dsl/fanout

one() { # board files... ; main text in $MAIN
  local b=$1; shift
  local d=$OUT/check/$b; rm -rf "$d"; mkdir -p "$d"
  for f in "$@"; do cp "$f" "$d/"; done
  printf '%s\n' "$MAIN" > "$d/main_check.ml"
  local mods=""; for f in "$@"; do mods="$mods $(basename "$f")"; done
  if ! (cd "$d" && ocamlfind ocamlopt -package $RT -linkpkg -w -a -ppx "$H/ppx/proto.exe --as-ppx" -I "$H/lib/protodsl" "$H/lib/protodsl/protodsl.cmxa" $mods main_check.ml -o chk) > "$d/build.log" 2>&1; then
    echo "check $b FAIL build: $(head -c 300 "$d/build.log" | tr '\n' ' ')" >> "$OUT/check.txt"; return
  fi
  if JS_ASIC_TARGET=barrel prlimit --data=3000000000 -- "$d/chk" > "$d/run.log" 2>&1; then
    echo "check $b ok" >> "$OUT/check.txt"
  else
    local m=$(grep -m1 -o 'exception .*' "$d/run.log" | sed 's/^exception //' | tr '\n' ' ' | cut -c1-600)
    echo "check $b FAIL ${m:-$(tail -1 "$d/run.log")}" >> "$OUT/check.txt"
  fi
}

# dsl/examples boards: the board's let%program block from boards.ml
ex_board() { # board files...
  local b=$1; shift
  MAIN="open Protodsl.Proto
$(awk -v b="$b" '$0 ~ "^let%program "b" =" {on=1} on && /^$/ {exit} on {print}' "$EX/boards.ml")
let () = print_string (Protodsl.Proto.summary $b)"
  one "$b" "$@"
}
ex_board spi_pair "$EX/spi.ml"
ex_board i2c_pair "$EX/i2c.ml"
ex_board uart_proxy "$EX/uart.ml" "$EX/glitch.ml"
ex_board probe_and_can "$EX/swd.ml" "$EX/can.ml"
ex_board ethernet "$EX/eth10.ml"
ex_board uart "$EX/uart.ml"

# dsl/fanout boards: the file's own programs (all_boards.ml's names)
fo_board() { # board file program
  MAIN="let () = print_string (Protodsl.Proto.summary $3)"
  one "$1" "$2"
}
fo_board biss $FO/biss.ml Biss.encoder_board
fo_board can_fd $FO/can_fd.ml Can_fd.can_fd_board
fo_board cec $FO/cec.ml Cec.cec_board
fo_board dali $FO/dali.ml Dali.dali_board
fo_board dmx512 $FO/dmx512.ml Dmx512.dmx512_board
fo_board dshot $FO/dshot.ml Dshot.quad
fo_board dshot_bidir $FO/dshot.ml Dshot.quad_bidir
fo_board hdlc $FO/hdlc.ml Hdlc.hdlc_board
fo_board i2s_slave $FO/i2s.ml I2s.i2s_slave_board
fo_board i2s_master $FO/i2s.ml I2s.i2s_master_board
fo_board ir_nec $FO/ir_nec.ml Ir_nec.ir_nec_board
fo_board jtag $FO/jtag.ml Jtag.jtag_board
fo_board lin $FO/lin.ml Lin.lin_board
fo_board mdio $FO/mdio.ml Mdio.mdio_board
fo_board modbus $FO/modbus.ml Modbus.modbus_board
fo_board onewire $FO/onewire.ml Onewire.onewire_board
fo_board ps2 $FO/ps2.ml Ps2.ps2_board
fo_board qspi $FO/qspi.ml Qspi.qspi_board
fo_board sd $FO/sd.ml Sd.sd_board
fo_board sent $FO/sent.ml Sent.sent_board
fo_board usb_ls $FO/usb_ls.ml Usb_ls.usb_ls_board
fo_board wiegand $FO/wiegand.ml Wiegand.wiegand_board
fo_board ws2812 $FO/ws2812.ml Ws2812.ws2812_board
echo "checker (barrel): $(grep -c ' ok' "$OUT/check.txt") ok, $(grep -c ' FAIL' "$OUT/check.txt") fail"

#!/bin/bash
# obuild.sh [OUT] [TARGET...] -- build the tree with ocamlfind alone (no
# dune: for sandboxes where dune cannot open its socket). Mirrors the dune
# files: libraries wrapped as dune wraps them (Lib__Mod + an alias module),
# the same ppx sets, the board copies of the dune copy_files rules.
# Executables land in OUT/bin (default _build/hand):
#   gen barrel_blocks jsc check run xcheck test_barrel_c e2e
# TARGET restricts the executables built (libraries always build, cached by
# file time). Native code, -O default.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT=${1:-$ROOT/_build/hand}
shift || true
WANT="$*"
case "$OUT" in /*) ;; *) OUT=$ROOT/$OUT ;; esac
export PATH=$HOME/.opam/js-asic/bin:$PATH
export OCAMLPATH=${OCAMLPATH:-$HOME/.opam/js-asic/lib}
OF="ocamlfind ocamlopt"
mkdir -p "$OUT/bin" "$OUT/ppx"
W="-w -a"   # dune's release profile: warnings are not errors here

want() { [ -z "$WANT" ] || [[ " $WANT " == *" $1 "* ]]; }

# newer DST than every SRC?
fresh() { local d=$1; shift; [ -e "$d" ] || return 1; for s in "$@"; do [ "$s" -nt "$d" ] && return 1; done; return 0; }

# ---- ppx drivers
ppx_driver() { # name packages...
  local n=$1; shift
  local exe=$OUT/ppx/$n.exe
  if ! fresh "$exe" "$0"; then
    echo "let () = Ppxlib.Driver.standalone ()" > "$OUT/ppx/$n.ml"
    # ocamlfind's own -package would also compute a preprocessor for these
    # (and want ppx_deriving): link from a plain query instead
    local q="-predicates ppx_driver,native,mt -r $(IFS=,; echo "$*")"
    ocamlfind ocamlopt $W -linkall $(ocamlfind query $q -i-format) $(ocamlfind query $q -a-format) \
      $(ocamlfind query $q -format "-ccopt -L%d") "$OUT/ppx/$n.ml" -o "$exe"
  fi
}
ppx_driver jane ppx_jane ppx_hardcaml ppxlib
ppx_driver metaquot ppxlib.metaquot ppxlib

# ppx_proto: the repo's own rewriter
PPD=$OUT/ppx/proto
mkdir -p "$PPD"
if ! fresh "$PPD/ppx_proto.cmxa" "$ROOT/dsl/ppx/ppx_proto.ml"; then
  cp "$ROOT/dsl/ppx/ppx_proto.ml" "$PPD/"
  (cd "$PPD" && $OF -package ppxlib -ppx "$OUT/ppx/metaquot.exe --as-ppx" $W -c ppx_proto.ml)
  (cd "$PPD" && $OF -a ppx_proto.cmx -o ppx_proto.cmxa)
fi
if ! fresh "$OUT/ppx/proto.exe" "$PPD/ppx_proto.cmxa"; then
  echo "let () = Ppxlib.Driver.standalone ()" > "$OUT/ppx/proto_main.ml"
  q="-predicates ppx_driver,native,mt -r ppxlib"
  ocamlfind ocamlopt $W -linkall $(ocamlfind query $q -i-format) $(ocamlfind query $q -a-format) -I "$PPD" "$PPD/ppx_proto.cmxa" "$OUT/ppx/proto_main.ml" -o "$OUT/ppx/proto.exe"
fi
PPX_JANE="-ppx \"$OUT/ppx/jane.exe --as-ppx\""
PPX_PROTO="-ppx \"$OUT/ppx/proto.exe --as-ppx\""

# ---- a wrapped library
# lib NAME DIR "PACKAGES" "PPX" "DEP_LIB_DIRS" -- every DIR/*.ml(i)
lib() {
  local name=$1 dir=$2 pkgs=$3 ppx=$4 deps=$5
  local B=$OUT/lib/$name
  local Cap="$(echo "${name:0:1}" | tr a-z A-Z)${name:1}"
  ls "$ROOT/$dir"/*.ml >/dev/null 2>&1 || return 0
  mkdir -p "$B"
  local srcs=$(ls "$ROOT/$dir"/*.ml "$ROOT/$dir"/*.mli 2>/dev/null)
  local depa=""; for d in $deps; do depa="$depa $OUT/lib/$d/$d.cmxa"; done
  if fresh "$B/$name.cmxa" $srcs $depa "$0"; then return; fi
  echo "lib $name"
  rm -f "$B"/*
  local incs=""; for d in $deps; do incs="$incs -I $OUT/lib/$d"; done
  # alias module
  local alias=$B/$name.ml
  : > "$alias"
  for f in "$ROOT/$dir"/*.ml; do
    local m=$(basename "$f" .ml); local M="$(echo "${m:0:1}" | tr a-z A-Z)${m:1}"
    echo "module $M = ${Cap}__$M" >> "$alias"
  done
  # copies named lib__mod
  for f in "$ROOT/$dir"/*.ml "$ROOT/$dir"/*.mli; do
    [ -e "$f" ] || continue
    local b=$(basename "$f"); cp "$f" "$B/${name}__$(echo "${b:0:1}" | tr a-z A-Z)${b:1}"
  done
  local P=""; [ -n "$pkgs" ] && P="-package $pkgs"
  (cd "$B" && eval $OF $P $W -no-alias-deps -c $name.ml)
  # order by ocamldep on the original names
  local order=$(cd "$ROOT/$dir" && ocamlfind ocamldep $P -sort $(ls *.mli *.ml 2>/dev/null))
  local cmx=""
  for f in $order; do
    local base=${f%.*} ext=${f##*.}
    local F="$(echo "${f:0:1}" | tr a-z A-Z)${f:1}" Base="$(echo "${base:0:1}" | tr a-z A-Z)${base:1}"
    local src=${name}__$F
    (cd "$B" && eval $OF $P $ppx $W $incs -I . -open $Cap -c $src) || { echo "obuild: $dir/$f failed"; exit 1; }
    if [ $ext = ml ]; then cmx="$cmx ${name}__$Base.cmx"; fi
  done
  (cd "$B" && $OF -a $name.cmx $cmx -o $name.cmxa)
}

# what ppx_jane + ppx_hardcaml expansions call at run time
RT=hardcaml,ppx_hardcaml.runtime,ppx_compare.runtime-lib,ppx_hash.runtime-lib,ppx_here.runtime-lib,ppx_sexp_conv.runtime-lib,sexplib0,base,ppx_enumerate.runtime-lib,ppx_inline_test.config,ppx_inline_test.runtime-lib,ppx_assert.runtime-lib,ppx_expect.config,ppx_expect.runtime,ppx_module_timer.runtime,ppx_string.runtime,fieldslib,variantslib,bin_prot,typerep,ppx_stable_witness.runtime,ppx_bench.runtime-lib,stdio
lib chip_pkg hw/pkg "" "" ""
lib js_asic hw/src "$RT" "$PPX_JANE" "chip_pkg"
lib protodsl dsl/src "hardcaml" "" "chip_pkg"
lib protointerp dsl/interp "hardcaml" "" "chip_pkg protodsl"
lib jscompile compile "hardcaml" "" "chip_pkg protodsl js_asic"
lib e2e e2e "hardcaml" "" "chip_pkg protodsl protointerp js_asic jscompile"

# ---- executables
# exe NAME "PACKAGES" "PPX" "LIBS" FILES... (in link order; copies into a build dir)
exe() {
  local name=$1 pkgs=$2 ppx=$3 libs=$4; shift 4
  want $name || return 0
  local B=$OUT/exe/$name
  local libfiles=""; local incs=""
  for l in $libs; do libfiles="$libfiles $OUT/lib/$l/$l.cmxa"; incs="$incs -I $OUT/lib/$l"; done
  if fresh "$OUT/bin/$name" "$@" $libfiles "$0"; then return; fi
  echo "exe $name"
  rm -rf "$B"; mkdir -p "$B"
  for f in "$@"; do cp "$f" "$B/"; done
  local mods=""; for f in "$@"; do mods="$mods $(basename "$f")"; done
  local order=$(cd "$B" && ocamlfind ocamldep -sort $mods)
  (cd "$B" && eval $OF -package $pkgs -linkpkg $ppx $W $incs $libfiles $order -o "$OUT/bin/$name")
}

EX="$ROOT/dsl/examples"; FO="$ROOT/dsl/fanout"
BOARDS_EX="$EX/glitch.ml $EX/uart.ml $EX/spi.ml $EX/i2c.ml $EX/can.ml $EX/swd.ml $EX/eth10.ml $EX/boards.ml"
BOARDS_FO=""
for b in biss can_fd cec dali dmx512 dshot hdlc i2s ir_nec jtag lin mdio modbus onewire ps2 qspi sd sent usb_ls wiegand ws2812; do BOARDS_FO="$BOARDS_FO $FO/$b.ml"; done

exe gen "$RT" "" "chip_pkg js_asic" "$ROOT/hw/bin/gen.ml"
exe barrel_blocks "$RT" "" "chip_pkg js_asic" "$ROOT/hw/bin/barrel_blocks.ml"
exe jsc "$RT" "$PPX_PROTO" "chip_pkg protodsl js_asic jscompile" $BOARDS_EX $BOARDS_FO "$ROOT/compile/bin/all_boards.ml" "$ROOT/compile/bin/jsc.ml"
exe check "$RT" "$PPX_PROTO" "chip_pkg protodsl" $BOARDS_EX "$EX/check.ml"
exe run "$RT" "$PPX_PROTO" "chip_pkg protodsl" $BOARDS_FO "$FO/run.ml"
exe xcheck "$RT" "$PPX_PROTO" "chip_pkg protodsl js_asic jscompile" $BOARDS_EX $BOARDS_FO "$ROOT/compile/bin/all_boards.ml" "$ROOT/xcheck/xcheck.ml"
exe test_barrel_c "$RT" "$PPX_PROTO" "chip_pkg protodsl js_asic jscompile" $BOARDS_EX $BOARDS_FO "$ROOT/compile/bin/all_boards.ml" "$ROOT/compile/test/test_barrel.ml"

# the e2e: the interpreter's board tests with Protointerp's Interp replaced
# by E2e's (as cosim/test/dune does)
if want e2e && [ -d "$ROOT/e2e" ]; then
  T=$OUT/exe/e2e_src; rm -rf "$T"; mkdir -p "$T"
  TF=""
  for f in "$ROOT"/dsl/interp/test/*.ml; do
    b=$(basename "$f")
    sed -e 's/open Protointerp/open E2e/' -e 's/Protointerp\.Interp/E2e.Interp/' -e 's/try f () with ex ->/try Interp.begin_test n; f () with ex ->/' "$f" > "$T/$b"
    TF="$TF $T/$b"
  done
  exe e2e "$RT" "$PPX_PROTO" "chip_pkg protodsl protointerp js_asic jscompile e2e" $BOARDS_EX $BOARDS_FO $TF
fi
exe test_trace "$RT" "" "chip_pkg protodsl js_asic jscompile" "$ROOT/e2e/test/test_trace.ml"
echo "obuild: done ($OUT/bin)"

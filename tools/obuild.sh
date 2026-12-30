#!/bin/bash
# obuild.sh [OUT] [TARGET...] -- build the tree with ocamlfind alone (no
# dune: for sandboxes where dune cannot open its socket). Mirrors the dune
# files: libraries wrapped as dune wraps them (Lib__Mod + an alias module),
# the same ppx sets, the protocol files of dsl/boards (by the same globs).
# Executables land in OUT/bin (default _build/hand):
#   gen barrel_blocks jsc check xcheck test_barrel_c e2e test_trace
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
# the library graph (directories, dependencies, what an executable links)
# is dune's: tools/dunelibs.py reads it from the dune files
DL() { python3 "$ROOT/tools/dunelibs.py" --inline protoboards,dut_e2e "$@"; }

# lib NAME "PACKAGES" "PPX" -- every DIR/*.ml(i), DIR and the dependencies
# from dune
lib() {
  local name=$1 pkgs=$2 ppx=$3
  local dir=$(DL dir $name) deps=$(DL deps $name)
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
  local P=""; [ -n "$pkgs" ] && P="-package $pkgs"
  # a library of one module named as the library: dune does not wrap it
  if [ "$(ls "$ROOT/$dir"/*.ml | wc -l)" = 1 ] && [ -e "$ROOT/$dir/$name.ml" ]; then
    cp "$ROOT/$dir/$name.ml" "$B/" && { [ -e "$ROOT/$dir/$name.mli" ] && cp "$ROOT/$dir/$name.mli" "$B/" || true; }
    (cd "$B" && { [ -e $name.mli ] && eval $OF $P $ppx $W $incs -c $name.mli || true; } && eval $OF $P $ppx $W $incs -c $name.ml && $OF -a $name.cmx -o $name.cmxa) || { echo "obuild: $dir/$name.ml failed"; exit 1; }
    return
  fi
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
# every library the executables below link (dune's closure, deps first);
# hw/src (js_asic) is the one under ppx_jane / ppx_hardcaml
for l in $(DL link e2e/test/dune:test_interp compile/bin/dune hw/bin/dune); do
  case $l in js_asic) lib $l "$RT" "$PPX_JANE" ;; chip_pkg) lib $l "" "" ;; *) lib $l "hardcaml" "" ;; esac
done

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
# every protocol file (dsl/boards/dune's globs) and the board list
# (boards.ml, which places the examples, after them: ocamldep does not see
# inside let%program)
BOARDS="$(ls "$EX"/*.ml | grep -v '/check\.ml$\|/boards\.ml$') $EX/boards.ml $(ls "$FO"/*.ml) $ROOT/dsl/boards/all_boards.ml"

exe gen "$RT" "" "$(DL link hw/bin/dune)" "$ROOT/hw/bin/gen.ml"
exe barrel_blocks "$RT" "" "$(DL link hw/bin/dune)" "$ROOT/hw/bin/barrel_blocks.ml"
exe jsc "$RT" "$PPX_PROTO" "$(DL link compile/bin/dune)" $BOARDS "$ROOT/compile/bin/jsc.ml"
exe check "$RT" "$PPX_PROTO" "$(DL link dsl/examples/dune)" $BOARDS "$EX/check.ml"
# xcheck/dune's executable: every module of its directory
exe xcheck "$RT" "$PPX_PROTO" "$(DL link xcheck/dune)" $BOARDS "$ROOT"/xcheck/*.ml
exe test_barrel_c "$RT" "$PPX_PROTO" "$(DL link compile/test/dune)" $BOARDS "$ROOT/compile/test/test_barrel.ml"

# the e2e: the interpreter's board tests on Dut = e2e/dut/dut.ml (the RTL),
# as e2e/test/dune links them
if want e2e && [ -d "$ROOT/e2e" ]; then
  exe e2e "$RT" "$PPX_PROTO" "$(DL link e2e/test/dune:test_interp)" $BOARDS "$ROOT/e2e/dut/dut.ml" "$ROOT"/dsl/interp/test/*.ml
fi
exe test_trace "$RT" "" "$(DL link e2e/test/dune:test_trace)" "$ROOT/e2e/test/test_trace.ml"
echo "obuild: done ($OUT/bin)"

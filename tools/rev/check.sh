#!/bin/bash
# check.sh HAND_BUILD_DIR OUT_DIR -- the checker (the barrel target)
# per board. Declaring a process or program runs its checks and raises on
# the first failure, at module initialisation, so one executable per
# board: its protocol file(s) and the board's program (dsl/examples
# boards.ml's definition, or the fanout file's own), after a first module
# that sets the barrel target (proto.mli: before any declaration). Writes
# OUT_DIR/check.txt: "check <board> <ok|FAIL> <first error>".
set -e
H=$1; OUT=$2
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
export PATH=$HOME/.opam/js-asic/bin:$PATH
export OCAMLPATH=${OCAMLPATH:-$HOME/.opam/js-asic/lib}
RT=hardcaml
mkdir -p "$OUT/check"; : > "$OUT/check.txt"
EX=$ROOT/dsl/examples; FO=$ROOT/dsl/fanout
# what a board's checker links: dsl/examples/dune's check executable (the
# library graph from dune, tools/dunelibs.py; its protocol files compiled in)
LIBS=""; for l in $(python3 "$ROOT/tools/dunelibs.py" --inline protoboards link dsl/examples/dune); do LIBS="$LIBS -I $H/lib/$l $H/lib/$l/$l.cmxa"; done

one() { # board files... ; main text in $MAIN
  local b=$1; shift
  local d=$OUT/check/$b; rm -rf "$d"; mkdir -p "$d"
  for f in "$@"; do cp "$f" "$d/"; done
  printf '%s\n' "$MAIN" > "$d/main_check.ml"
  echo 'let () = Protodsl.Proto.target := Protodsl.Proto.Barrel { sram_words = Protodsl.Proto.default_sram_words }' > "$d/barrel_target.ml"
  local mods="barrel_target.ml"; for f in "$@"; do mods="$mods $(basename "$f")"; done
  if ! (cd "$d" && ocamlfind ocamlopt -package $RT -linkpkg -w -a -ppx "$H/ppx/proto.exe --as-ppx" $LIBS $mods main_check.ml -o chk) > "$d/build.log" 2>&1; then
    echo "check $b FAIL build: $(head -c 300 "$d/build.log" | tr '\n' ' ')" >> "$OUT/check.txt"; return
  fi
  if prlimit --data=3000000000 -- "$d/chk" > "$d/run.log" 2>&1; then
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
# the board list: dsl/boards/all_boards.ml (the one list); a board's
# files are the protocol modules its program names
AB=$ROOT/dsl/boards/all_boards.ml
files_of() { # dir text -> the dir's .ml files for the modules the text names
  for m in $(printf '%s\n' "$2" | grep -o '\b[A-Z][A-Za-z0-9_]*\.' | tr -d . | sort -u); do
    f="$1/$(echo "${m:0:1}" | tr A-Z a-z)${m:1}.ml"
    [ -f "$f" ] && [ "$(basename "$f")" != boards.ml ] && echo "$f"
  done
}
for b in $(awk '/^let examples/ {on=1} /^let fanout/ {on=0} on' "$AB" | grep -o '("[a-z0-9_]*"' | tr -d '("'); do
  blk=$(awk -v b="$b" '$0 ~ "^let%program "b" =" {on=1} on && /^$/ {exit} on {print}' "$EX/boards.ml")
  ex_board "$b" $(files_of "$EX" "$blk")
done

# dsl/fanout boards: the file's own programs (all_boards.ml's names)
fo_board() { # board file program
  MAIN="let () = print_string (Protodsl.Proto.summary $3)"
  one "$1" "$2"
}
awk '/^let fanout/ {on=1} on' "$AB" | grep -o '("[a-z0-9_]*", [A-Z][A-Za-z0-9_]*\.[a-z0-9_]*)' | tr -d '(),"' |
  while read -r b prog; do m=${prog%%.*}; fo_board "$b" "$FO/$(echo "${m:0:1}" | tr A-Z a-z)${m:1}.ml" "$prog"; done
echo "checker (barrel): $(grep -c ' ok' "$OUT/check.txt") ok, $(grep -c ' FAIL' "$OUT/check.txt") fail"

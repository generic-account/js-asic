#!/usr/bin/env bash
# The interpreter's board tests (DIR = dsl/interp/test) for the oracle's
# executables (bin/, bin_rtl/), into the current directory: Protointerp's
# Interp and Vcd come from the tap the executable opens (-open), so
# `open Protointerp` goes; harness.ml becomes Harness0 (../ocaml/harness.ml
# wraps it); test_interp.ml's main becomes the list `tests`.
set -euo pipefail
d=$1
for f in $d/protos.ml $d/t_*.ml $d/harness.ml; do
  case $f in *.pp.ml) continue;; esac  # dune's preprocessed copies, when DIR is built
  b=$(basename $f); [ $b = harness.ml ] && b=harness0.ml
  sed -e '/^open Protointerp$/d' -e 's/Protointerp\.Interp/Interp/g' $f > $b
done
# test_interp.ml: "let () =\n  let tests =\n ... \n  in\n ..." -> "let tests = ..."
sed -e '/^open Protointerp$/d' $d/test_interp.ml | awk '
  /^let \(\) =$/ && !m { m=1; next }
  m==1 && /^  let tests =$/ { print "let tests ="; m=2; next }
  m==2 && /^  in$/ { m=3; next }
  m==3 { next }
  { print }' > test_basic.ml

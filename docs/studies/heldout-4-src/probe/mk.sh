#!/bin/bash
# mk.sh NAME [SRC]: probe build dirs for one held-out protocol, made under
# h3build/ at the worktree root (the name set 3 used, already in .gitignore; not committed: delete it before a gate,
# since dune builds every directory with a dune file).
#   SRC (default docs/studies/heldout-4-src) holds NAME.ml (the protocol,
#   defining [programs : (string * Protodsl.Proto.program) list]) and
#   NAME_test.ml (the bench, using Harness; [open Dut] and [module I = Interp]
#   as dsl/interp/test/t_*.ml do, so the same file links against the
#   interpreter (dut_interp) or the RTL (dut_e2e); defines [run : unit -> unit]).
#   h3build/NAME/i : interp bench (+ "-jsc": jsc -target barrel-a -v report
#                    of NAME.programs and the image build for CHIP_PKG)
#   h3build/NAME/c : the same with the barrel checker (h3build/barrel_target:
#                    a -linkall library that sets Proto.target first)
#   h3build/NAME/e : the same bench on the barrel RTL (E2e.Interp; run with
#                    E2E_OUT=/dev/stdout [E2E_MAX_CYCLES=n]). NOE2E=1 skips
#                    it (the lang-ext worktree, whose compiler refuses v2).
# SRC may be absolute (e.g. another worktree's heldout-4-src): then it is
# copied into h3build/NAME/src first.
# Run from the worktree to build in. Build: dune build ./h3build/NAME/i/main.exe (from the worktree root).
set -e
N=$1; SRC=${2:-docs/studies/heldout-4-src}
P=$(cd "$(dirname "$0")" && pwd); ROOT=$(git rev-parse --show-toplevel 2>/dev/null || pwd) # the worktree of the cwd (the cwd off git, e.g. on burst)
H=$ROOT/h3build; mkdir -p "$H"; cp "$P/jscrep.ml" "$H/"
D=$H/$N; mkdir -p "$D/i" "$D/e"
REL=../../../$SRC
case "$SRC" in /*) mkdir -p "$D/src"; cp "$SRC/$N.ml" "$SRC/${N}_test.ml" "$D/src/"; REL=../src ;; esac
cat > "$D/i/dune" <<EOD
(copy_files# $REL/{$N,${N}_test}.ml)
(copy_files# ../../../dsl/interp/test/harness.ml)
(copy_files# ../../jscrep.ml)
(executable (name main) (modules harness jscrep $N ${N}_test main)
 (libraries protodsl protointerp dut_interp jscompile hardcaml) (preprocess (pps ppx_proto)))
EOD
mkdir -p "$H/barrel_target" "$D/c"
echo '(library (name barrel_target) (libraries protodsl) (library_flags (-linkall)))' > "$H/barrel_target/dune"
echo 'let () = Protodsl.Proto.target := Protodsl.Proto.Barrel { sram_words = Protodsl.Proto.default_sram_words }' > "$H/barrel_target/barrel_target.ml"
sed 's/(libraries protodsl /(libraries barrel_target protodsl /' "$D/i/dune" > "$D/c/dune"
cat > "$D/i/main.ml" <<EOD
let () =
  if Array.mem "-jsc" Sys.argv then Jscrep.report ${N^}.programs
  else begin
    ${N^}_test.run ();
    Printf.printf "%s: %d failures\n" "$N" !Harness.failures;
    exit (if !Harness.failures > 0 then 1 else 0)
  end
EOD
cp "$D/i/main.ml" "$D/c/main.ml"
if [ -z "$NOE2E" ]; then
cat > "$D/e/dune" <<EOD
(copy_files# $REL/{$N,${N}_test}.ml)
(copy_files# ../../../dsl/interp/test/harness.ml)
(executable (name main) (modules harness $N ${N}_test main)
 (libraries protodsl protointerp jscompile js_asic e2e dut_e2e hardcaml) (preprocess (pps ppx_proto)))
EOD
cat > "$D/e/main.ml" <<EOD
let () = Dut.begin_test "$N"; ${N^}_test.run (); Printf.printf "%s (bench on interp side): %d failures\n" "$N" !Harness.failures
EOD
else rm -rf "$D/e"; fi
echo "made $D"

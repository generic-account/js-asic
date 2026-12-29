#!/usr/bin/env bash
# Compiler mutants for the certifying validator (verif/cert/cv.ml): each
# patches compile/barrel_lower.ml, recompiles the uart board with its
# certificate and runs cv on it; the patch is reverted after. A mutant is
# killed when cv refutes (it must print a counterexample), or when the
# compiler refuses the program.
#   bash verif/cert/mutants.sh OUTDIR [name...]
set -u
cd "$(dirname "$0")/../.."
OUT=${1:?outdir}; shift
F=compile/barrel_lower.ml
L=$(grep -n 'clamp st r (time_min b) ~up:true' $F | head -1 | cut -d: -f1)
declare -A M=(
  [keep-revert]='s/let keep = keep \&\& cont = None/let keep = keep \&\& false \&\& cont = None/'
  [tx-bit-order]='s/if fr.lsb then alu st SHL ch br (I 1)/if not fr.lsb then alu st SHL ch br (I 1)/'
  [rx-bit-order]='s/if not fr.lsb then alux st BREV t t/if fr.lsb then alux st BREV t t/'
  [tx-parity]='s/if p = `Odd then alu st XOR q q (I 1)/if p = `Even then alu st XOR q q (I 1)/'
  [rx-parity]='s/if p = `Odd then alu st XOR s s (I 1)/if p = `Even then alu st XOR s s (I 1)/'
  [tx-stop]='s/alu st OR ch ch (I (mask stop lsl (nbits - stop)))/alu st OR ch ch (I (mask (stop - 1) lsl (nbits - stop)))/'
  [read-point]='s/None -> alu st SHR t r (I (if l.coding = Manchester then 1 else 1))/None -> alu st SHR t r (I 2)/'
  [drop-clamp]="${L}s/(match b with Some b -> clamp st r (time_min b) ~up:true | None -> ());/ignore b;/"
)
names=${*:-keep-revert tx-bit-order rx-bit-order tx-parity rx-parity tx-stop read-point drop-clamp}
mkdir -p "$OUT"
for n in $names; do
  d="$OUT/$n"; mkdir -p "$d"
  cp $F "$d/orig.ml"
  sed -i "${M[$n]}" $F
  if cmp -s $F "$d/orig.ml"; then echo "$n: PATCH DID NOT APPLY"; continue; fi
  dune build compile/bin/jsc.exe verif/cert/cv.exe 2> "$d/build.txt" || { echo "$n: build failed"; cp "$d/orig.ml" $F; continue; }
  cp "$d/orig.ml" $F
  if ! ./_build/default/compile/bin/jsc.exe -target barrel-a -cert "$d" uart > "$d/jsc.txt" 2>&1; then echo "$n: KILLED (compiler refuses)"; continue; fi
  JS_SMT=${JS_SMT:-bitwuzla} ./_build/default/verif/cert/cv.exe "$d" uart > "$d/cv.txt" 2>&1
  if grep -q REFUTED "$d/cv.txt"; then echo "$n: KILLED"; else echo "$n: SURVIVED"; fi
  sed -n '/REFUTED/,/inputs/p' "$d/cv.txt" | head -12
done
dune build compile/bin/jsc.exe verif/cert/cv.exe

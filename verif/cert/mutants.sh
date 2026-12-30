#!/usr/bin/env bash
# Compiler mutants for the validator on the core (verif/cert/cc.ml, W6):
# each patches compile/core/core_lower.ml, recompiles the uart boards with
# their certificates (corec -cert) and runs cc on them; the patch is
# reverted after. A mutant is killed when cc refutes an instance, or when
# the compiler refuses the board. Run with CC_TAKE_WINDOW=24 for the
# receiver (docs/studies/certify.md section 3).
#   bash verif/cert/mutants.sh OUTDIR [name...]
set -u
cd "$(dirname "$0")/../.."
OUT=${1:?outdir}; shift
F=compile/core/core_lower.ml
BOARDS=${MUT_BOARDS:-uart}
declare -A M=(
  [narrow-drop]='s/if r.r_width < 16 \&\& not (match x with/if false \&\& not (match x with/'
  [in-align]='s/let al = if msb_of e p then B.Msb else B.Lsb in/let al = if msb_of e p then B.Lsb else B.Msb in/'
  [last-flag]='s/keep = read; last; rep;/keep = read; last = not last; rep;/'
  [out-count]='s/match n with K n -> (B.N n, n, n) | x ->/match n with K n -> (B.N (n + 1), n, n) | x ->/'
  [od-flip]='s/idle lor bit Tp.m_od c.od lor/idle lor bit Tp.m_od (not c.od) lor/'
  [idle-high]='s/| High -> bit Tp.m_idle_drv true lor bit Tp.m_idle_lvl true |/| High -> bit Tp.m_idle_drv true |/'
  [ltu-cc]='s/| Ltu -> C | Geu -> NC/| Ltu -> NC | Geu -> C/'
  [in-late]='s/| `R d -> emit e (B.In { r = d; p = k; n = N n; al }); narrow/| `R d -> for _ = 1 to 40 do emit e B.Nop done; emit e (B.In { r = d; p = k; n = N n; al }); narrow/'
)
names=${*:-narrow-drop in-align last-flag out-count od-flip idle-high ltu-cc in-late}
mkdir -p "$OUT"
for n in $names; do
  d="$OUT/$n"; mkdir -p "$d"
  cp $F "$d/orig.ml"
  sed -i "${M[$n]}" $F
  if cmp -s $F "$d/orig.ml"; then echo "$n: PATCH DID NOT APPLY"; continue; fi
  dune build compile/core/bin/corec.exe verif/cert/cc.exe 2> "$d/build.txt" || { echo "$n: build failed"; cp "$d/orig.ml" $F; continue; }
  cp "$d/orig.ml" $F
  if ! ./_build/default/compile/core/bin/corec.exe -cert "$d" $BOARDS > "$d/corec.txt" 2>&1 || ! ls "$d"/*.ccert > /dev/null 2>&1; then echo "$n: KILLED (compiler refuses)"; continue; fi
  ${MUT_TIMEOUT:+timeout $MUT_TIMEOUT} ./_build/default/verif/cert/cc.exe "$d"/*.ccert > "$d/cc.txt" 2>&1
  if grep -q REFUTED "$d/cc.txt"; then echo "$n: KILLED"; grep REFUTED "$d/cc.txt" | cut -c1-200 | head -3; else echo "$n: SURVIVED"; cat "$d/cc.txt"; fi
done
dune build compile/core/bin/corec.exe verif/cert/cc.exe

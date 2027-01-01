#!/usr/bin/env bash
# Compiler mutants for the validator on the core (verif/cert/cc.ml, W6):
# each patches compile/core (core_lower.ml; [FILE:]SED, several separated
# by ' ;; '), recompiles the uart boards with their certificates (corec
# -cert) and runs cc on them; the patches are reverted after. A mutant is
# killed when cc refutes an instance, or when the compiler refuses the
# board, or when its schedule check (core_time) fails at every slot
# count, so the image is unchecked and never certified
# (docs/studies/certify.md section 4).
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
  [drv-flip]='s/with `Low -> 0 | `High -> 1 | _ -> if rel_high/with `Low -> 1 | `High -> 0 | _ -> if rel_high/'
  [level-src]='s/| Level c -> B.src_level (centry e c)/| Level c -> B.src_fired (centry e c)/'
  [count-spill]='s/if r = 0 \&\& need e x > 1 then (/if false \&\& need e x > 1 then (/'
  [cond-clr]='s/reg = B.ca_clr; sub = 0; b = I (1 lsl centry e c)/reg = B.ca_clr; sub = 0; b = I (2 lsl centry e c)/'
  [on-drop]='s/List.iteri (fun i (ev, l) -> jump e (fun t -> B.On/List.iteri (fun i (ev, l) -> if false then jump e (fun t -> B.On/'
  [idle-level]='s/emit e ~m:(Mseg 0) (B.Drv { p = k; level = (match c.idle with Low -> 0 | High -> 1 | Released -> 2) })/emit e ~m:(Mseg 0) (B.Drv { p = k; level = (match c.idle with Low -> 1 | High -> 0 | Released -> 2) })/'
  [at-t-late]='s/| `T (At_t r) -> let x = opnd e 1 (R r) in emit e (B.Sett { ra = x })/| `T (At_t r) -> let x = opnd e 1 (Op (Add, R r, K 1)) in emit e (B.Sett { ra = x })/'
  [abort-drop]='s/^  emit e (B.Pabort { p = port e p });/  ignore (port e p);/'
  [out-late]='s/      emit e ~m:(Mword { n = nb; nhi; read; rep; last; alt }) (B.Out/      for _ = 1 to 300 do emit e B.Nop done; emit e ~m:(Mword { n = nb; nhi; read; rep; last; alt }) (B.Out/ ;; compile/core/core_time.ml:s/          if w > e - accept then (/          if false \&\& w > e - accept then (/'
  [coder-din]='s/| Some pc -> (0, \[ (Tp.x_coder, Linecoder.port_word pc) \])/| Some pc -> (0, [ (Tp.x_coder, Linecoder.port_word pc lxor 2) ])/'
  [in-late]='s/| `R d -> emit e (B.In { r = d; p = k; n = N n; al }); narrow/| `R d -> for _ = 1 to 150 do emit e B.Nop done; emit e (B.In { r = d; p = k; n = N n; al }); narrow/ ;; compile/core/core_time.ml:s/if lag > hi then raise/if false \&\& lag > hi then raise/'
)
# the boards a mutant is run on (default MUT_BOARDS, uart)
declare -A MB=([drv-flip]=qspi.flash_reader [level-src]=misc_fuzz.neg_edger [abort-drop]=misc_fuzz.wait_leader [count-spill]=i2s.audio_tx [cond-clr]=misc_fuzz.rx1_receiver [on-drop]=misc_paths.watcher [idle-level]="spi.spi_controller glitch.glitcher" [at-t-late]=mdio.mdio_controller [out-late]=misc_fuzz.chars_sender [coder-din]="coded.m_sender coded.stuff_sender")
names=${*:-narrow-drop in-align last-flag out-count od-flip idle-high ltu-cc in-late drv-flip level-src abort-drop count-spill cond-clr on-drop idle-level at-t-late out-late coder-din}
mkdir -p "$OUT"
for n in $names; do
  d="$OUT/$n"; mkdir -p "$d"
  B=${MB[$n]:-$BOARDS}
  files=(); bad=0
  spec=${M[$n]}
  while [ -n "$spec" ]; do
    one=${spec%% ;; *}; [ "$one" = "$spec" ] && spec= || spec=${spec#* ;; }
    case $one in compile/*:*) f=${one%%:*}; e=${one#*:} ;; *) f=$F; e=$one ;; esac
    k=${#files[@]}; cp $f "$d/orig$k.ml"; files+=("$f")
    sed -i "$e" $f
    cmp -s $f "$d/orig$k.ml" && { echo "$n: PATCH DID NOT APPLY ($f)"; bad=1; }
  done
  restore() { for ((k = ${#files[@]} - 1; k >= 0; k--)); do cp "$d/orig$k.ml" "${files[$k]}"; done; }
  [ $bad = 1 ] && { restore; continue; }
  dune build -j 2 compile/core/bin/corec.exe verif/cert/cc.exe 2> "$d/build.txt" || { echo "$n: build failed"; restore; continue; }
  restore
  # a board name corec does not know compiles nothing: not a kill
  ./_build/default/compile/core/bin/corec.exe -cert "$d" $B > "$d/corec.txt" 2>&1; rc=$?
  for b in $B; do grep -q "^$b[ .]" "$d/corec.txt" || { echo "$n: NO BOARD $b"; bad=1; }; done
  [ $bad = 1 ] && continue
  if [ $rc != 0 ] || ! ls "$d"/*.ccert > /dev/null 2>&1; then echo "$n: KILLED (compiler refuses)"; tail -n 2 "$d/corec.txt" | cut -c1-200; continue; fi
  ${MUT_TIMEOUT:+timeout $MUT_TIMEOUT} ./_build/default/verif/cert/cc.exe "$d"/*.ccert > "$d/cc.txt" 2>&1
  if grep -q REFUTED "$d/cc.txt"; then echo "$n: KILLED"; grep REFUTED "$d/cc.txt" | cut -c1-200 | head -3
  # the schedule check fails at every slot count: an unchecked image, never certified
  elif ! grep -q PROVED "$d/cc.txt" && grep -q 'the schedule check failed' "$d/cc.txt"; then echo "$n: KILLED (the schedule check: unchecked)"; grep -h UNCHECKED "$d/corec.txt" | cut -c1-200 | head -2; else echo "$n: SURVIVED"; cat "$d/cc.txt"; fi
done
dune build -j 2 compile/core/bin/corec.exe verif/cert/cc.exe

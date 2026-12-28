# F1 anchored timing: barrel lowering plan

Status: PLAN for a later job (lang-ext.md, section "Lowering"). Today the
engine compiler and the barrel checker refuse a process that uses any F1
construct (`Ir.extensions`: `~mark`, `~from`, `~at`, `~on_edge`).

Inputs: hw/src/bisa.ml (ISA A), docs/barrel-rtl.md (port W stage, `@T`),
minimal-changes.md M1 (rules 1-4), the interpreter semantics in
dsl/interp/interp.ml (the reference the lowering must match, up to the
windows' slack).

## Machinery that exists

| op | use here |
|---|---|
| `TIME rd` | rd := now (compute class: X slot, same word as the op it stamps) |
| `SETT ra` / `ADDT b, base` | T := ra; T := base + b, base 0 T, 1 now, 2 stamp (the cycle the last WAIT's source fired) |
| `WAIT src, src_t` | until src or T; Z := T fired |
| `OUT .. @T` / `PSTART p, 1` | a delay segment holding the pin, count T - w - 3: written by T - 4, the item by T - 3, its first level on the pin at exactly T |
| `PSTART p, 2, rs` | a receive started on watch slot rs (es: the grid from that edge; chars already use it) |
| `PSTAT r, p, 0` | the port's stamp (not on uo pads) |
| `PCFG`, rsy | unchanged |

## Anchors: registers

An anchor is a 16-bit register word (Proto counts one per marked anchor,
`needs.rf_words`), holding a cycle number mod 2^16. `previous` is no
register: it is T when the step before was lowered so that T is its end
(below), or the stamp after a WAIT (`ADDT base 2`).

| mark on | the value | exact? |
|---|---|---|
| `hold` / `wait` | `TIME a` in the X slot of the word whose Y is the hold's ADDT / the WAIT | yes (the step's first cycle is that word's issue) |
| `send ~at` | the register that set T (`a := base + lo; SETT a`) | yes |
| fresh `send`, no `~at` | `TIME a` with the first OUT, + the port's fixed lead (3) | yes, if the first item is not refused in W (a replay moves it: then `PSTAT 0`) |
| `receive` (theirs: chars, `~on_edge`) | `PSTAT a, p, 0` after the first IN | yes (the port's stamp is the start edge, as seen) |
| `receive` (ours) | as a send | yes |

Marks are live from the step to the last `~from` that names them: the
register allocator treats them as vars local to the transaction.

## Per construct

- **`hold ~from:a t`**: `ADD r, a, #t; SETT r; WAIT src_none, src_t`.
  (Plain `hold t` keeps today's `ADDT base 1`.) T is then the hold's end,
  so a following `~from:previous` is `ADDT #t, base 0`.
- **`wait ~from:a ~timeout:t`**: as today's `long_timer` with `SETT r` for
  `ADDT base 1` (r := a + t). Over 2^15: not allowed with `~from`
  (anchors are 16 bits; Proto should cap t, see Undone).
- **`send ~at:(window lo hi) ~from:a`**: `ADD r, a, #lo; SETT r`, then
  the first OUT with `@T`. When the run's best case already passes
  a + lo - 4, `@T` would start in the past: either the port's delay count
  saturates at 0 (then the start is w + 3, checked ≤ a + hi), or the
  compiler emits plain OUT when Barrel_model proves best(run) + 4 > a + lo
  and worst(run) + 3 ≤ a + hi. Open: check the delay subtractor in
  bit_port.ml for a negative count (it must not wrap to a long delay).
- **`receive ~at` (ours: a grid we time)**: `SETT r` (r := a + lo),
  `PSTART p, 1`.
- **`receive ~at ~else_` (theirs)**: `SETT a + lo; WAIT src_t; PSTART p,
  2, rs` (the start from a + lo on), then `SETT a + hi; WAIT src_port(p,
  start), src_t`; Z (T first): `PABORT p` and the `~else_` block. Needs a
  port event "the queued PSTART fired" (today's kinds: txr, rxv, any
  flag, pin low; rxv comes only after n bits). Without it: poll `PSTAT 2`
  in a loop with the T check, which the model can bound but costs a word
  pair per pass. Port/condition unit need: one event kind (started).
- **`receive ~on_edge:c`**: `PSTART p, 2, rs` with rs the watch slot of c
  (es; rsy if `~resync`). The first bit's change is the cycle the watch
  fires; the interp's `cond e c` is the same cycle once the watch is
  seen through the pin synchroniser (latency_in = 2), which xcheck must
  pin down with a test (es on PSTART on a raw frame).
- **`min_gap`**: no code; it is a promise Barrel_model uses (rule 3).

## What Barrel_model must check

1. Run overrun (Proto's `anchored_run` with barrel costs): for each
   anchored step, the worst-case issue of its timing op (the `SETT`,
   then `WAIT`/`OUT @T`/`PSTART`) relative to the anchor, plus its setup
   (@T: written by T - 4; WAIT on T: the wake-up, ≤ g - 1 plus the pipe),
   is ≤ hi (hold, timeout: < t). The anchor's own offset: 0 for a register
   mark; for `previous` after a WAIT, the stamp (exact).
2. Window slack: a start met by `WAIT src_t` then an op lands in
   [a + lo, a + lo + g - 1 + pipe]; must be ≤ a + hi. `exactly` needs the
   `@T` path (exact), so a theirs receive with `exactly` is a barrel error
   unless g = 1.
3. Rule 3 (min_gap): from a WAIT on an edge watch of p, the worst-case
   cycles until the same WAIT issues again (any path in the loop), plus
   the wake-up interval, < min_gap(p). A loop waiting on an edge of a pin
   without `~min_gap` is a barrel error (edges are not latched).
4. Anchor range: every `~from` distance (window hi, hold/timeout t, and
   the run between) < 2^15 cycles, so 16-bit arithmetic mod 2^16 is right.
5. The theirs-receive else_ race: a start seen at a + hi and T firing in
   the same cycle: the WAIT takes src0 first (Z clear), as the interp
   takes a start at a + hi.

xcheck: the interp's `Timing_violation` must never fire on a program the
model passes (run it under `JS_ASIC_JITTER` with extra = worst - engine
cost per step as the barrel's interval).

## Undone in F1 (language side)

- `wait ~from ~timeout:t` with t ≥ 2^15 is accepted by Proto; the barrel
  lowering needs a cap or a wide anchor.
- A send's first change under `~mark` with no `~at` is as issued (interp);
  the barrel's replay case needs `PSTAT` (above).

## Lowered (r4)

All five names are in `Barrel_model.lx_timing`. Code: `(* lx-timing *)`
blocks in compile/barrel_lower.ml (`lx_timed`, `lx_xfer`, the `lx_hooks`
before/after an op, `lx_tset` in `long_timer`, `lx_es` in `line_conf`)
and dsl/src/barrel_model.ml (`lx_step`, `lx_after_xfer`, `lx_gap_wait`,
`lx_machine_end`, `lx_need`). Anchors are data-page words (TIME, ST at
the mark; LD at the use; Barrel_opt forwards ST/LD).

Model: each anchor carries its time since the mark as `lf` fixed cycles
(holds, bit times) + `ln` ops (each `gap real k`); a run-time hold, a
host wait, a cond wait, the other side's start make it unbounded. Machines
seed each state's entry from the gotos to it (fixpoint). A check that
fails at every slot count is an issue (refusal); otherwise its least slot
count joins the instance's slots (`b_aslots`; the compiler takes it too,
compile/barrel.ml). So rule 1 (run overrun) is a slot floor.

| construct | lowering (ops) | model cost | e2e bench |
|---|---|---|---|
| `hold/wait ~mark` | TIME r; ST [a] | +2 words | hold_from100, wait_from100 |
| `hold ~from:a t`, `wait ~from:a ~timeout:t` (const t <= 2^15) | LD r; ADD r,#t; SETT r; then the timer's WAIT src_t (`long_timer`) | +2 words; `lf+ln*g + 3g + 1 < t` | hold_from100, wait_from100 |
| `send ~from:a ~at:(lo,hi)` (period line, const bit) | before its first OUT: LD; ADD lo-M-margin; TIME c; SUB; B N late; ADD margin; SETT; WAIT src_t; ADD M; SETT; ST; AT p. Late (out of line): PCFG p idle; TIME c; ADD D0; SETT now+D0 (if later than a+lo); AT p | +22 words; exact if `b <= lo-112`, else late `b+4g+96 <= hi` (b = run to the check) | answer (answerer), slots (anchored) |
| `send/receive ~mark` (ours, period) | PCFG p idle; TIME r; ADD D0; SETT; ST; AT p (the start at a known T) | +6 words | answer, slots |
| `receive ~mark` (theirs: chars / on_edge) | after the first IN: TIME r; SUB (bits-1)p+sample+sync+4; ST | +3 words; the anchor is inexact by 2g | answer (asker side: answerer) |
| `receive ~from ~at ~else_` (theirs, chars or on_edge) | LD; ADD lo; SETT; WAIT src_t; CLR fired k (k: a cond-unit fired watch of the start edge); LD; ADD hi; SETT; WAIT fired k, src_t -> else; else: PABORT p, its steps, JMP after | +10 words, a fired watch, the handler | window_rx |
| `receive ~on_edge:(rises/falls rx)` | the line's es bit in PSTART's config (the start edge) | none | on_edge (erx) |
| `pin ~min_gap` | none: a checker promise (rule 3) | from the edge wait to the next CLR of its watch: `2 + lf + ln*g + 2g < min_gap` | min_gap_q, min_gap |

Refused (the compiler `unsupported`, the model an issue, naming the
construct):
- `receive ~at` on a Manchester line, and `~at:(exactly n)` from a theirs
  receive's mark: the start is the other side's, the barrel sees it only
  as its first read (up to 2 op gaps late). Needs hardware ask 6 (a port
  start event / start stamp: PSTAT bit or a cond source "started", with
  the TIME of the start latched; ~16 flops a port for the stamp + 1 bit).
  The PSTAT-poll fallback is not bounded (a poll loop of >= 3 ops misses
  the start by up to 3g + the pipe), so it is not used.
- `~on_edge` of a condition other than rises/falls of the line's rx: needs
  a port start from a watch slot (PSTART p,2,rs; part of ask 6).
- `~from:previous` except after a hold (`ADDT T`); `~at` without a marked
  anchor; `~from` with run-time lengths; distances >= 2^15 (16-bit
  anchors); `~mark/~at` with ~hunt, on inverted lines, run-time bit times,
  or continuing the grid of the transfer before.
- Checks no slot count meets (e.g. `hold ~from:a 40`, `wait ~from:a
  ~timeout:50` in hold_from/wait_from: ~13 ops at 4 cycles pass 40/50):
  the model's issue "the run since the anchor may pass its end".

Ask 7 (the port's @T delay when T is past): no wrap. barrel.ml's AT guard
takes d = T - w - 3 signed; d <= 0 saturates to 1 and flags late, d >= 4096
to 4095 with late, a busy port queues it with late; e2e counts late as a
fault. The compiler never issues a late AT: the exact path checks the
time before its SETT (TIME/SUB/B N), the late path waits for the port to
be idle and sets T = now + D0 (D0 = 96 covers the ops to the AT).

e2e (test_ext, r4): PASS hold_from100, wait_from100, wait_from (x2),
hold_from (x2), answer/answerer (x2), window_rx (x3), on_edge/erx (x2),
slots/anchored (x2), min_gap_q, min_gap (1 of 2). FAIL as on r4-lang or
by design: hold_from's jitter case, answer/asker and on_edge/etx (first
change > 64 cycles: their plain send's start latency), slots/fixed (the
drift the bench shows), min_gap's counter read (a var promoted in a
forever loop is written back only at DONE). trace.ml (lx-timing block):
when the reference ends with an instance busy, the RTL's pin changes
after its last cycle are not compared (the RTL runs ~200 cycles on while
its host finishes).

Also: the v1 model now counts a transfer's PCFG words (+3 when its config
is not known); this raises checker word estimates only (boards' images
unchanged).

Open:
- Rule 1 comes from the IR model in both compiler and checker (the
  compiler does not measure its own code), so a compiler change that adds
  ops inside an anchored run must be matched in the model by hand.
- The exact @T path assumes the port idle at the AT (the transfer before
  done); not statically bounded, the late flag would show it (a fault).
- The theirs window opens ~1 op late (CLR after the WAIT on T): a start
  in that op is still seen (fired is a latch), one before a + lo too.
- Rule 3's "an edge wait in a loop without ~min_gap" is not an error yet.
- e2e start-latency FAILs on the asker/etx sides (first change > 64
  cycles; the same on r4-lang without this work); hold_from's jitter case
  and slots' "fixed" variant fail by design (they show the problem).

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

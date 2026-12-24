# Language extensions for the held-out gaps (IR version 2)

Status: DRAFT SPEC (the implementation contract for the lang-ext branch).

Inputs: minimal-changes.md (M1-M10), council-1.md, heldout-2.md.
Principle: small general mechanisms in the language, interpreter and
checker; nothing per protocol. A program that uses none of them builds
exactly the version 1 IR (new record fields at their defaults), so every
existing board, backend and test sees no change. `Ir.extensions p` lists
the version 2 constructs a process uses: the engine compiler
(compile/compile.ml) and the barrel checker refuse a process that uses
any, naming them, until a later job lowers them (section "Lowering").

## Constructs

### F1 Anchored timing (M1)

| syntax | meaning |
|---|---|
| `let%anchor slot = anchor` | a named point in time |
| `~mark:slot` on `send`, `receive`, `hold`, `wait` | names the step's start: a hold or wait's first cycle; a send's first change as issued; a receive's first bit start as seen (an edge it waits for: where it is seen) |
| `previous` | the predefined anchor: the end of the timed step before (the cycle after its last; the transaction's start) |
| `hold ~from:a t` | ends exactly `t` after `a` (the next run starts at a + t). Without `~from`, `hold t` is unchanged: `t` after the run |
| `wait ~from:a ~timeout:t c` | the timeout counts from `a`, not from the wait's start |
| `send ~at:(window lo hi) ?from l f` | the first bit's change lands in [a + lo, a + hi] (a = `~from`, default `previous`): this side starts it at a + lo, or as the run ends if later; past a + hi is late |
| `receive ~at:(window lo hi) ?from ~else_ l f` | the first bit starts in the window: a grid this side times starts at a + lo (as a send); a start the other side makes (a chars start bit, `~on_edge`, a symbol) is taken only from a + lo, and none by a + hi runs `~else_` |
| `exactly t` | `window t t` |
| `receive ~on_edge:c l f` | (period lines) the first bit's change is the cycle the engine sees `c` (a watched 1-bit condition, e.g. `falls rx`); the grid starts there, not at the end of the run |
| `let%pin a = min_gap (ns 500) input` | the other side's promise: at least this between two edges of the pin |

Checker (language rules, both targets): an anchored step whose run (engine
costs; barrel: the model's worst case) may end after its window's `hi` is
a build error naming the run and its cost; `~at` needs a fresh transfer
(a continuing grid is already placed); `~on_edge` only on a fresh period
receive; `~from` names an anchor marked earlier on every path in the
transaction; rule 3: a loop that waits on an edge of a pin with
`~min_gap` must come back to the wait within the gap (engine costs).

Interpreter: `Interp.create ?jitter:(seed, extra)`, or the environment
variable `JS_ASIC_JITTER=seed:extra`: every run step takes its cost plus a
random 0..extra cycles, so a program that is only right under engine
step costs fails its bench. A late anchored step, a continuing grid's bit
that is late, or an input that breaks its `~min_gap`, raises
`Interp.Timing_violation`.

### F2 Line alphabets (M2, M10 inversion)

| syntax | meaning |
|---|---|
| `line ~coding:(Coding.cells ~n ?states f)` | each bit is n cells of p/n; `f ~bit ~state` gives the cells and the next state; a reader decodes with the same table, a pattern in no entry of its state is a code violation (`coded`'s `~else_`) |
| `Coding.biphase_mark` | library coding (S/PDIF, AES3) |
| `cells ?else_ "111000"` | raw cells, bypassing the coding (sync, violations, preambles); read: compared, `~else_` on a difference |
| `Timing.pulses ~zero ~one ?others ?tol ?read ()` | symbols may start at either level; `~others` are further symbols (sync, stop, a trit); `~tol:t`: a reader matches each segment's length within +-t instead of sampling at `~read` |
| `sym ?else_ s` | one symbol of the alphabet: sent; read and checked |
| `syms ~into:v ?else_ [s0; s1; s2]` | sent: the one `v` indexes; read: the first that matches, its index into `v`; none: `~else_` |
| `chars ~data:9 ...` | 5 to 9 data bits a character (MDB 9-bit, SDI-12 7E1) |
| `line ~inverted:true` | every level on tx and rx is the other one on the wire (idle, start bits, data, symbols); released stays released |
| `coded ~else_ [items]` | a code violation in the items' bits (a cells pattern in no entry; on a `~tol` line, a bit matching neither symbol) runs `~else_` |

Lowering plan: lang-ext-alpha.md.

Interpreter fix: a pulses symbol whose first level is `released` is read
as starting high (it read it as low).

### F3 Data: accumulators, FIFOs, tables, loops, shared vars (M4, M6)

| syntax | meaning |
|---|---|
| `let%acc pec = crc_acc ~width:8 ~poly:0x07 ?init ?xor_out ()` | a CRC accumulator (its state is a var) |
| `let%acc chk = sum_acc ~width:8 ?word ?op ?init ()` | a sum of `word`-bit words (line bit order): `` `Add `` mod 2^width, `` `Add_carry `` (end-around carry), `` `Xor `` |
| `feed acc [items]` | the items' data bits go into the accumulator (wire order, before coding, framing and stuffing); across items, frames and transfers |
| `reset acc` | a step: back to its init |
| `value acc` | an expression: its current value (a CRC: xor_out applied) |
| `checksum ?ok ?else_ acc` | an item: sends the value; read and compared into `ok` / `~else_` |
| `peek ?at:i ch ~into:x` | the word `i` places after the oldest not removed, without removing it (waits as `pop` does) |
| `stream ~keep:true ch` | a sender leaves the words it read in the FIFO (a later transfer sends them again) |
| `commit ch` | removes the words kept streams read |
| `let%table crc_lo = table ~width:8 [ ... ]` | a constant table |
| `let%table buf = array ~len:16 (bits 8)` | a var array (0 at reset); `~host:true`: written by the host while idle |
| `t.%(i)` | an element (an index past the end reads 0) |
| `buf.%(i) <- v` | a step: stores (past the end: nothing) |
| `loop ?index:i n [steps]` | the steps n times (a constant or a register count), `i` = 0, 1, ...; no `goto` out of it; it may take no time |
| `let%shared link = bits 1` | a program-wide var: one process writes it, any read it (seen by others the cycle after); not in `~on`, `stable` or `~until` |

### F4 Clocks we drive and line properties (M5, M10)

| syntax | meaning |
|---|---|
| `Timing.clocked ~read:t` | rx is read `t` after the bit's first edge (before its sample edge: HD44780's E-high window, PDM) |
| `park c` | constant bits, each driven only until its read: on a line we clock tx releases at the sample edge (RFFE bus park, cJTAG turnaround) |
| `~sample:Both` (clocked, clocked_by) | a bit per clock edge (DDR) |
| `Timing.clocked_by ~preload:true` | a fresh send drives its first bit as it starts (PS/2 host) |
| `field ~order:Lsb_first x` | the field's own bit order |
| `line ~de:pin` | a driver enable, high from a transfer's first bit this side drives until tx releases (RS-485) |

## Lowering (barrel ISA): plans for a later job

(filled in per construct)

- F1: docs/studies/lang-ext-timing.md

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

Each group's plan is in its own note. The index and the hardware asks are
below. Protocols: set 1 is from minimal-changes.md §3, set 2 from
heldout-2.md.

| group | plan | needs new hardware? |
|---|---|---|
| F1 anchored timing | lang-ext-timing.md | one port event (asks 6, 7) |
| F2 line alphabets | lang-ext-alpha.md | none required. The cell table and invert bits are optional speed-ups (asks 4, 8, 9) |
| F3 data | lang-ext-data.md | 3 ISA/channel changes (asks 1-3), 1 optional (ask 5) |
| F4 clocks, line properties | lang-ext-clock.md | 1 small port change (ask 10), 1 conditional (ask 11) |

### Hardware asks (ISA ops, port features), deduplicated

These are what the owner decides on for the ISA and the port. "Fallback"
means what the compiler does if the ask is not taken.

| # | ask | kind | constructs | held-out protocols | fallback if not taken |
|---|---|---|---|---|---|
| 1 | `STX rs, [ra + imm]`: an indexed store (M format, ST's write path) | ISA, new op | `array` stores (`buf.%(i) <- v`) | none of the probes needs it (general buffers) | none: var arrays stay barrel-refused |
| 2 | POP with a "peek at index" flag (`POP rd, ch, peek, ri`), or a channel head/count read (`CSTAT`) | ISA + bchan | `peek` | IO-Link COM3 (set 2) | none: `peek` stays barrel-refused |
| 3 | Channel read cursor separate from the head; the end of a frame moves the head by the takes, or keeps them (kept = max). Plus `CCOMMIT ch` (or a POP flag) | ISA + bchan.ml end-of-frame | `stream ~keep`, `commit` | none of the probes needs it (retransmit on NAK) | none: keep/commit stay barrel-refused |
| 4 | OUT/IN `raw` flag: bypass the port cell table | ISA flag | raw `cells "..."` | S/PDIF preambles, 1553 sync, FlexRay FES (set 1) | only needed if ask 8 is taken; else raw cells are plain NRZ at the cell rate |
| 5 | A chip-wide soft-flag bank that every thread's watch slots can read (today `SFLG` is per thread) | ISA/condition unit, optional | `wait` on a 1-bit `let%shared` | SpaceWire full duplex, dual 1553 RT (set 1) | a poll loop (LD, B) with latency of one thread interval, which the model counts |
| 6 | A port event "the queued PSTART has started" as a WAIT source | port + condition unit | `receive ~at:(window ..) ~else_` when the other side makes the start (chars start bit, `~on_edge`, a symbol) | 1553 RT response, UPDI guard time, PS/2 host, LIN response (set 1); KNX response windows, Commodore IEC deadlines (set 2) | poll `PSTAT 2` in a loop with the T check: bounded, but a word pair per pass, so wider windows |
| 7 | @T with a count already in the past: the delay subtractor in bit_port.ml must saturate at 0, not wrap to a long delay | port, check/fix | `send ~at`, `receive ~at` (ours) | as ask 6 | the compiler emits plain OUT when the model proves the run passes a + lo − 4 |
| 8 | Port cell table + coding state (2 × states × n bits, n ≤ 4, states ≤ 4; about 140 flops), loaded by a PCFG field; a pattern in no entry sets the sticky violation event (4p+2, shared with mon/arb) | port, optional | `Coding.cells`, `Coding.biphase_mark`, `coded ~else_` | S/PDIF/AES3, 1553 no-middle, ARINC RZ (set 1); KNX TP1 3-cell bits (set 2); data-strobe also needs M7 | software: LDX per bit + IN/compare decode, about 4 ops a bit (slow rates only). council-1's `rel`/`inv` mode bits are a cheaper option for biphase-mark TX |
| 9 | Invert bits per port, tx and rx (XOR at the pin after the od decision), set by PCFG | port, optional (2 flops a port) | `line ~inverted` | S.BUS (set 1); SDI-12 (set 2) | 1 XOR per word on OUT/IN; DRV levels and TSMP/watch slots mapped in the compiler |
| 10 | ck mode with both erise and efall: every edge is E_read, and E_change = E_read + a (a 2-input term in the edge logic) | port, small | `clocked_by ~sample:Both` (their clock) | QSPI DTR target, SpaceWire RX (set 1, which also needs M7) | none: Both on their clock stays barrel-refused. Both on our clock needs nothing |
| 11 | A "release at E_read / at the next E_change" item flag (a P-format spare bit), if a seg/release item cannot already wait for a ck edge | port + ISA flag, conditional | `park` on `clocked_by`, `clocked_by ~release_at_edge` | MIPI RFFE bus park, cJTAG turnaround (set 2); SMBus ACK release (set 1) | none if tport's seg item can already start on E_read/E_change (to check). Note: the P spare bits are also M8's od-per-item flag |

The lowerings also rely on these existing bisa ops. A frozen ISA must
keep them: `TIME`, `SETT`/`ADDT` (base 0/1/2, the WAIT stamp), `OUT @T`,
`PSTART p,1` and `p,2,rs` (es), `PSTAT` (port stamp), watch slots on an
rx change, `LDX`, `EXT`/`INS`, `BREV` (`field ~order`), `ADDC`
(`Add_carry` sums), the CRC op with the 4-entry poly table
(`crc_acc`: distinct (width, poly) count toward it), and `DRV`. council-1
warns that some of these may not be in the silicon ISA. The asks above
assume they are.

No hardware needed: hold/wait `~from`, `min_gap` (a checker promise),
`~on_edge` (es), alphabets/`~tol`/`sym`/`syms` (DRV/WAIT/stamp software),
`chars ~data:5..9`, accumulators, loop, constant tables, shared vars
(poll), `Timing.clocked ~read` and `park` on our clock (data port a/b),
`~sample:Both` on our clock, `~preload` (port ck preload exists),
`field ~order`. `line ~de` costs a third port and a pin per RS-485 line
(Modbus RTU, DMX, PROFIBUS), but no new feature.

Interfaces, not ISA: the host image (bhost.ml) gains constant tables in
data SRAM, the base/width/length of each host array per thread,
shared-var addresses, and (ask 8) cell tables. Barrel_model gains the
costs listed in each plan: run overrun and window slack, the min_gap
rule, cells per bit, symbol segment costs, feed, peek, LDX/STX, loop
passes, the shared poll, the half-period due, and the BREV op.

# A programmable line coder per port (study, r4-linecode, 2026-12-29)

Question (owner, 2026-12-30 direction): can one programmable line-coding
table per port replace today's special line features? It would be a
transmit coder (state x data bit -> output symbol + next state) and a
receive decoder (NRZI, destuffing with a stuff error, Manchester, inversion).
The owner's rules: push complexity into the compiler, keep the hardware
small and general, avoid special-case DSL features, and spend more area
only on a primitive that replaces several special ones.

Base: `origin/dsl-v4` (d640727, Tport 3, no F2). Today's line features
are measured on `origin/r4-tier2-ahead` (Tport 5: F2 stuff / nrzi / lend /
pair, F8 + F9 ahead, R6' odr), the branch that has them. Docs only: no
design file changes. The prototype is in `docs/studies/linecode-src/`
(section 10).

## 0. Answer

**Adapt and adopt.** The coder is a small Mealy machine that runs at
the cell rate on the port's existing bit grid. It is not a per-bit phase
table, which is what the old code table was.

- **The coder.** A line is `din -> table -> dout -> inv -> pin / aux`.
  - The table has 8 states x 2 inputs. Each entry is {cell level y, aux
    level z, take t, next state n}: 6 bits, so a row is 12 bits.
  - din and dout are optional "relative to the previous cell" stages, so
    CAN's equal-bit stuffing and NRZI cost no table states.
  - inv inverts the whole port.
- **Transmit and receive from one table.** In a data row the two cells
  differ, so the cell read names the bit. In a constant row both cells
  are the same, so the reader checks the level: a mismatch is a violation
  (flag mis), and the row's other entry says how to recover.
  - One rule (W2: a constant cell takes only a bit it shows), which the
    compiler checks, makes decode(encode(bits)) = bits for every table.
    The proof is one paragraph (section 1); the compiler does not have to
    prove anything per code.
- **What it covers.** Measured on the prototype: every code below fits in
  ≤ 8 states and round-trips. NRZ, inversion, NRZI / NRZ-M, Manchester
  (802.3 and II, re-aligning), biphase mark / space (S/PDIF, USB PD, LTC),
  differential Manchester, Miller, and stuffing for USB (6 ones, with
  NRZI), HDLC (5 ones, flag and abort detection) and CAN (5 equal bits,
  din + dout). Pulse codes: WS2812, DShot, NEC, SIRC, DCC, joybus, PECI
  and KNX. Pin-pair codes: ARINC 429, SpaceWire data-strobe, AMI, and the
  USB D+/D- pair. A carrier can gate the marks.
- **What it does not cover.** 4B5B / 8b10b / HDB3 (they need lookahead),
  multi-level and FSK codes, run-time pulse widths, pulse codes that need
  more than 8 cells, and tolerance-matched alphabets. Section 3 lists them
  with their workarounds.
- **Area.** On the prototype RTL block, measured with the
  hw/barrel_area.sh method:
  - the coder is **5,578 µm²** (121 latches, 5 flops, 2.16 ns block path);
  - the features it replaces on package C's port 1 come to **1,558 µm²**
    (stuff, nrzi, pair, manch). manch on each other port is 143-145;
  - net for C: **+3.6k µm²** with the coder on port 1 alone (manch
    dropped everywhere, an inv bit on every port), or **+9.1k** with the
    coder on the lead port as well;
  - freeze.md's C plan has 12.6k of margin, so +3.6k fits and +9.1k only
    with a routed run.
- **Hardware it removes.** The x6 stuff register, x9's rel / inv / pair
  bits, mode bit 3 (manch), and the old line-code table (x2..x5,
  `Tport.Code`). The package tokens `+stuff +nrzi +pair` and `-code` go,
  and so does the tport_props ghost's per-feature cases. lend, keep (F9),
  ahead, hunt, rsy, es, ck, co, od / odr, mon / arb, stamp and lanes stay
  (they are framing and timing, not coding). Two small things are added:
  OUT's free aux bit 3 marks a **raw** word (the table is bypassed), and
  lend gets one more end source (the coder's violation).
- **DSL features it removes.** The `coding` variants (Nrzi, Manchester,
  Cells), `Coding.cells`, `Coding.biphase_mark`, `line ~inverted` and the
  `stuffed` item all become one `?coder:Coder.t` value. `Coder.t` is built
  by OCaml library functions on a single core constructor,
  `Coder.table`. The existing `cells` (raw) and `coded ~else_`
  (violations) items stay.

## 1. The primitive

**State and storage** (per coder port):
- the table T[s][x], s < 8, x in {0, 1}. Entry = {y, z, t, n}: 6 bits,
  so a row is 12 bits (one 16-bit CFG register per row, x16..x23);
- the config register x15:

  | bits | field |
  |---|---|
  | 0 | on |
  | 1 | din |
  | 2 | dout |
  | 4:3 | aux: off / ~level / z |
  | 5 | car |
  | 7:6 | car's net |
  | 10:8 | m |
  | 13:11, 14 | ends, ends on |
  | 15 | inv |

- the coder state s (3 flops) and pl, the previous cell's level before
  inv (1 flop). din and dout share pl.

A row is a **data row** if its two cells differ (y0 ≠ y1; on a pin-pair
coder TX also compares z), and a **constant row** otherwise.

**TX**, for one cell (its E_change and E_read are the port's own bit
events):
- x = (constant row) ? y0 : d ^ (din & pl). Here d is the bit at the head
  of the word, not yet shifted.
- At E_change: level = T[s][x].y ^ (dout & pl), then ^ inv.
- aux = ~level (a differential pair), or T[s][x].z (a pin-pair code).
- At E_read: if T[s][x].t, d is taken (shifted, counted in the word's n).
  Then s := T[s][x].n and pl := the level.
- A data row that does not take *peeks* at the bit: Manchester's first
  half, DShot's three high-or-low cells.

**RX**, for one cell read c at E_read:
- c' = c ^ inv ^ (dout & pl).
- x = (constant row) ? c' : (y1 == c').
- violation = constant row & c' ≠ y0. It sets mis, and T[s][~y0] is the
  recovery entry.
- If T[s][x].t, emit the bit x ^ (din & pl).
- s := T[s][x].n and pl := c ^ inv.
- In hardware: x = c' ^ (~const & ~y1).

**Resets:**
- fresh: an item from idle, after a segment, or after a raw word. Then
  s := 0 and pl := the line's level.
- A hunt's match sets s := m.

**Well-formedness**, checked by the compiler and again by the validator
(`Coder.check`; all of it is by enumeration):
- W1: at most 8 states.
- W2: a constant row's TX entry (T[s][y]) takes a bit only when TX
  arrives there knowing the bit (peeked by a data row) and that bit equals
  y. The compiler finds this by walking (state, known bit) pairs.
- W3: every cycle of TX's graph takes a bit. So a frame always ends, and
  each bit costs a bounded number of cells; `cells_per_bit` gives the
  checker the min / max.

**Theorem (decode is the inverse of encode).** For a table with W2, with
the reader starting where the sender started, the reader emits exactly
the bits sent, and no violation, on the sender's cells.

Proof, one cell at a time, by induction on the state:
- In a data row, y0 ≠ y1, so the cell read gives x = d, the same entry,
  the same take, and the same next state.
- In a constant row, the cell read equals y, so the reader takes the
  entry T[s][y], the same one the sender took. If it takes, W2 says the
  bit equals y = c', which the reader emits.
- din and dout are the same XOR with pl on both sides, and pl stays
  equal on both sides. inv cancels.

So the receive needs no table of its own, and its correctness is a
property of the table that the compiler checks once. It is not a
property the hardware has to prove per code. The prototype checks this
on 25 codes (section 10).

## 2. How it composes with the port and the cond unit

The coder changes what a bit of the port's grid is, not how the grid is
timed. A **cell** is one bit of today's timer: E_change, E_read a later,
the next E_change b later.

- **Bit grid.** A cell is a bit of the plain timer (with the tick
  select), of ck (the cell is the clock period: synchronous HDLC with
  NRZI and stuffing on a clocked line becomes possible), or of co (our
  clock per cell). The DSL's period is the bit time; the coder's
  cells-per-bit unit u sets a + b = period / u. That is 2 for Manchester,
  3 for WS2812, 8 for DShot, and 1 for variable-length codes, whose period
  is the cell.
- **Word ends and underrun.** A word owns its cells from its first one
  until the coder next needs a bit beyond its n, that is, a data row with
  no bits left. The constant cells after a word's last take belong to the
  word: USB's and HDLC's trailing stuff bit, DShot's low tail. F2's `trl`
  special case therefore becomes the general rule.
  - At a data row, the next word must be accepted 2 cycles before that
    cell's E_change, as today's successor rule says. Otherwise the port
    underruns (or ends, with `last`).
  - After a frame's last bit, the constant cells run only up to state
    `ends`. This stops WS2812, BMC and DCC before the next bit's leading
    cell, and it gives NEC its stop burst.
- **Timing contract.** Word lengths are data-dependent, by up to the
  table's cells per bit. The earliest successor-due and deposit times use
  the minimum, and the latest use the maximum. Both come from
  `cells_per_bit`, exactly as F2's stuffing does.
- **rsy (resync).** It works with the coder now (the old table did not
  allow it): an edge re-times the current cell.
  - That gives Manchester and BMC per-edge tracking. heldout-3's gap 15
    is that cell codings do not resync: USB PD was lost at 0.25 %, and
    Oregon was lost at ±2 %.
  - It also gives USB's DPLL as F2 has it, and the pulse codes resync on
    their leading edges.
- **es (start on edge).** It is unchanged: a cell receive starts at the
  edge (KNX, NEC and SIRC receive).
- **Hunt (hs).** It compares the last n cells c' (after inv and dout's
  inverse, before the table). At the match, s := m, which the compiler
  computes by running the encoder over the pattern (USB: SYNC ends in run
  1). The cell history also runs while hunting. There is no special case
  (F2's "a hunt's matching read counts in the run" is gone).
- **lend and keep (F9), and ahead (F8).** Unchanged, and checked first:
  a read that sees net[esel] ends the word before the table steps (USB's
  SE0 wins over a pending stuff check). The next item starts fresh.
  - New: lend's esel gets the code "the coder's violation". A receive
    then ends at the first violation, with its partial word deposited and
    lost set.
  - HDLC's closing flag ends a frame of any length: its sixth 1 is the
    stuff state's violation. The DSL already says that "HDLC's closing
    flag is a stuffing error".
  - The same mechanism ends a CAN frame at its EOF.
- **Raw words.** A word with f[12] = raw (OUT and OUTC aux bit 3) bypasses
  the table: each cell is a data bit, and din, dout and inv still apply.
  After it, s := 0. Raw words serve the cases the DSL writes as `cells`:
  - HDLC's flags (NRZI-coded, not stuffed);
  - CAN's tail (CRC delimiter, ACK delimiter, EOF);
  - 1553's and DP AUX's sync violations on a Manchester line (heldout-4
    dpaux gap 1);
  - S/PDIF preambles.

  f[12] is the raw segment's flag today, so a word can use it with no new
  bit.
- **Segments.** They set absolute levels, as today. The aux follows F2's
  rule (~level, or the level with mon: USB's SE0). After a segment the
  coder starts fresh, with pl := the segment's level.
- **mon and arb.** These read back every cell; lost is set only on a
  take cell. After lost, the word goes on as a receive on the same table
  and in the same state. That is CAN's arbitration loss with destuffing
  carried on seamlessly; F2's compiler lowering had to exclude it.
- **The cond unit.** Its nets (the LUT outputs) feed:
  - lend's end (USB's SE0 = ~D+ & ~D-);
  - the carrier gate (marks driven as level & net);
  - rnet reads, so a half-duplex line pair uses one coder port: TX on its
    pin, RX words read the other pin's net. Ethernet half duplex, 1553
    and DALI need one coder port, not two.

  Two-pin receives (ARINC, SpaceWire) are read through cond LUTs and ck
  (the clock is D ^ S, or A | B) rather than through the table.
- **Not with** lanes or stamp, as for the old table.

## 3. What it covers, exactly

These come from `linecode-src/coder.ml`. Every row round-trips (400
random frames, from both idle levels, except the pin pairs). Every row
marked "ref" also matches an independent encoder written from the spec
over 300 random frames. coder.v matches the model cell for cell (section
10). "Cells / bit" is the spacing between two takes.

| code | states | din | dout | aux | cells / bit | checked |
|---|---|---|---|---|---|---|
| NRZ, inverted NRZ (inv) | 1 | | | | 1 | rt |
| NRZI (USB / HDLC: 0 = change), NRZ-M | 1 | | x | | 1 | rt, ref |
| Manchester 802.3 / II (re-aligns on a violation) | 3 | | | | 2 | rt, ref, one-cell slip test |
| biphase mark (S/PDIF, AES3, USB PD BMC, LTC) / space (FM0) | 2 | | x | | 2 | rt, ref (BMC) |
| differential Manchester | 2 | | x | | 2 | rt |
| Miller | 5 | | x | | 1..3 | rt |
| USB LS / FS: stuff 6 ones + NRZI, D- = ~D+ | 7 | | x | ~ | 1..2 | rt, ref, stuff error, decode after the SYNC hunt (m = 1) |
| HDLC / SDLC / AX.25: stuff 5 ones (NRZ or NRZI), flag = violation, abort | 7 | | (x) | | 1..2 | rt, ref, closing flag ends at its 6th 1 |
| CAN 2.0: stuff 5 equal bits | 6 | x | x | | 1..2 | rt, ref, stuff error |
| WS2812 (cells of T/3) | 3 | | | | 3 | rt, ref |
| DShot (cells of T/8) | 8 | | | | 8 | rt |
| NEC IR (cells of 562.5 µs, the stop burst included) | 4 | | | | 2..4 | rt, ref |
| Sony SIRC (cells of 600 µs; carrier) | 3 | | | | 2..3 | rt |
| DCC (cells of 58 µs) | 4 | | | | 2..4 | rt, ref |
| N64 / GameCube joybus (cells of 1 µs) | 5 | | | | 4 | rt |
| PECI (quarter bits, a run-time a / b) | 5 | | | | 4 | rt |
| KNX TP1 (thirds, inv) | 3 | | | | 3 | rt |
| ARINC 429 (pin pair, RZ) | 2 | | | z | 2 | ref |
| SpaceWire data-strobe (D, S) | 4 | | | z | 1 | ref |
| AMI (pin pair, half-bit RZ) | 4 | | | z | 2 | ref |

Also covered by the same rules, not written as tables:
- 1553 and DP AUX (Manchester plus raw sync cells);
- RC5, DALI, PSI5 and Oregon (Manchester);
- S/PDIF and USB PD (BMC, raw preambles; USB PD's 4b5b stays in software,
  below);
- IrDA's and S.BUS2's inversion (inv, on any port);
- X10 bursts and SIRC / NEC with a carrier (the car gate);
- CAN FD's arbitration and data phases (CAN's table). The FD CRC field's
  fixed stuff bits are raw words that the thread computes.
- AS-i APM (heldout-4 asi gaps 1-2) is probably 6-8 states on the pin
  pair (TX); this is not checked.

**Not covered, and what does them instead:**

| code | why not | instead |
|---|---|---|
| 4B5B (USB PD, FDDI), 8b10b, 5B6B, 64b66b | a block code: the first cell depends on later bits (lookahead), or needs > 8 states | LDX on a 16- or 32-entry data-SRAM table: 1-2 ops a nibble or byte, then the coder for the line code (USB PD: BMC) |
| HDB3, B8ZS | zero substitution needs 4-8 bits of lookahead | software |
| MLT-3, PAM, 2B1Q | more than 2 levels | not on digital pins |
| FSK (HART / Bell 202), PSK | frequency or phase, not levels | segments for TX; stamps for RX (heldout-4 hart's form) |
| servo PWM, CPPM, run-time pulse widths | the width is data | segments (DRV / AT) |
| IrDA SIR's 3/16 pulse, codes needing > 8 cells a bit | over 8 states | segments (as today) |
| tolerance-matched alphabets with unrelated lengths (PT2262 at its tolerances, 1-Wire slots, ~tol readers) | a cell reader samples on a grid; it does not match lengths ± t | segments / stamps; a `pulses` alphabet whose lengths share a cell maps to the coder in the compiler |
| a frame that switches between two coded regimes in one item stream (CAN FD's CRC field) | one table a CFG, and CFG only while idle | raw words for the odd part |
| Ethernet's edge-blanking Manchester reader (manch mode) | the coder's reader is a cell grid re-timed by rsy, not "an edge, then ignore edges for 3/4 bit" | cells + rsy; at P = 6 (3-cycle cells) this needs the eth10 e2e (risk, section 9) |
| two coded lines at once on one coder port | one table a port | the second coder port (the lead), or manch kept elsewhere |

## 4. Size and area

### 4.1 The coder block

Prototype `linecode-src/coder.v`, run through hw/barrel_area.sh:
yosys + abc area script, CMOS5L typ, OpenSTA with no wires. The table and
config are sg13cmos5l_dlhrq_1 latches, one clock gate per register, as
tport's config is.

| variant | µm² | latches | flops | path (ns, block) |
|---|---|---|---|---|
| **8 states, z, carrier (proposed)** | **5,578** | 121 | 5 | 2.16 |
| 8 states, z, no carrier | 5,431 | 118 | 5 | 2.12 |
| 8 states, no z, carrier | 4,818 | 105 | 4 | 1.89 |
| 8 states, no z, no carrier (lean) | 4,669 | 102 | 4 | 1.93 |
| 16 states, z, carrier | 10,795 | 257 | 6 | 2.23 |
| 4 states (no stuffing: USB / HDLC / CAN need 6-7) | 3,126 | 59 | 4 | 1.81 |

- Storage is about 60 % of the area (113 table and config latches at
  27.2 µm²). The rest is the 8:1 row mux (12 bits) and the fit logic.
- The z bit costs 0.76k: ARINC, SpaceWire, AMI and AS-i on two pins.
- The carrier costs 0.15k: SIRC, NEC TX and X10.
- 16 states would double the area for nothing on the list in section 3:
  din and dout keep every code there within 8 states.
- In tport the coder sits between the word's head bit and the level flop,
  and between the read and the shift. uio's path today is 5.49 ns, and
  the coder adds about 2.2 (60 MHz: 16.7).

### 4.2 Against today's line features

Package C's classes as built on r4-tier2-ahead: barrel_blocks with
`CHIP_PKG=C TPORT_VARIANTS=1`, and two scratch variants added locally.
`nocoded` is the class without stuff, nrzi, pair and manch; lend, ahead,
odr and hs stay.

| class (C) | as built | without the coded features | replaced |
|---|---|---|---|
| uio (port 1: stuff, nrzi, lend, pair, odr, ahead, hs, manch) | 15,735 | 14,177 | 1,558 |
| lead (port 0: manch) | 13,727 | 13,584 | 143 |
| uo (ports 2-5: manch) | 11,147 | 11,002 | 145 each |

Whole C chip: the coded features come to 2,281 µm². Earlier measurements
of single features: stuff 1.1-1.4k, nrzi 0.28k, pair 0.22-0.38k
(usb-fs.md, tport.ml section 9). The old code table is not on any
package; on a uio port it was +3.57k (+2.9k for TX only), with no
stuffing and no resync.

### 4.3 Placement on package C (lead, uio, 4 uo)

| placement | adds | removes | net (yosys) | Manchester / coded lines a image |
|---|---|---|---|---|
| **P1: coder on port 1; manch dropped; inv on the other 5 (~0.06k each, est.)** | 5,578 + 300 | 2,281 | **+3.6k** | 1 coded line (half duplex with rnet: one port per line pair) |
| P1': coder on port 1, manch kept on the others | 5,578 + 300 | 1,558 | +4.3k | 1 coded + Manchester elsewhere |
| P2: coder on lead and port 1; manch dropped | 11,156 + 240 | 2,281 | +9.1k | 2 (any two coded lines; eth TX + RX full duplex) |
| P2': lean coder on the lead (no z, no carrier) | 10,247 + 240 | 2,281 | +8.2k | 2 (pin pairs and carrier on port 1 only) |
| all 6 ports | 33,468 | 2,281 | +31.2k | 6: does not fit |

Against freeze.md's C plan (Tier 1 + 2 = +16.2k, 12.6k of margin to
350k LibreLane, at about 0.97 LibreLane per yosys µm²):
- P1 leaves about 9.1k of margin;
- P2 leaves about 3.8k, which needs a routed run (GDS) to decide.

The block numbers are ±20%: the prototype is the whole coder, but its
integration into the word logic (counting takes, `need` / `stop` into the
word end) is not built. That logic takes the place of stuff's
`stf` / `pend` / `trl` gating, whose area is on the "removes" side.

### 4.4 The register map, and the ISA

- **tport** (version +1):
  - x15 is the coder config; x16..x23 are the rows.
  - Freed: mode bit 3 (manch), x2..x5 (the code table), x6 (stuff), and
    x9 bits 0, 1, 5 (rel, inv, pair). x9 keeps end / esel / keep (lend,
    F9), and esel gains the code "coder violation".
  - A word's f[12] is raw.
- **Bisa** (version +1): OUT and OUTC aux bit 3 is raw (it is free for
  OUT today; IN already uses aux 3 for its own raw). W sets f[12] on the
  word. No format change.
- **Cond unit**: unchanged. Its nets already reach every port.

## 5. The spec and ghost (tport_props): one table semantics

Today the ghost (r4-tier2-ahead hw/src/tport_props.ml, 865 lines) has
per-feature cases, about 127 lines in all:
- nrzi's cell and read formulas (rel, inv);
- stuffing's run, the stuff bit, `pend`, `trl` and the stuff error;
- pair's dominance;
- manch's TX and RX;
- the code table's registers and decode.

tport.ml has about 250 lines on the same features, including
`Tport.Code` (147 lines) and sections 7 to 9.

With the coder:
- **One step function** is written once, as a functor over
  `Hardcaml.Comb.S`, as `Ir_eval` already is (certify.md section 3(4)):
  `Coder.tx_cell` / `Coder.rx_cell` in `coder.ml`, about 30 lines.
  - The ghost uses it over `Signal`, the interpreter over `Bits`, and
    the certifying validator over `Smt_comb`. That follows the
    single-source rule: there is one executable definition.
- **One property**: at every E_change the pin and aux equal the ghost's
  level and aux. At every E_read the take or emit, the bit, mis and the
  next state equal the ghost's.
  - The table is free config: its latches are symbolic in the proof. So
    one k-induction run covers every code, where today each feature
    needs its own case.
  - F2's `tport_line.sby` instance becomes `tport_coder.sby`.
- The word-end rule (`need` / `stop`) replaces the stuffing special cases
  ("a word whose last data bit completes a run gets its stuff bit",
  "the hunt's matching read counts in the run") with one general rule.
- What stays per feature is what is not coding: lend, keep, ahead, the
  hunt, rsy, es, ck, co, mon / arb.

## 6. The DSL: one concept

The coder is the line concept of the core. The DSL core study (r4-dslcore,
`docs/studies/dsl-core-src/core.ml`, draft not yet pushed) has a `coder`
record with `code = Nrz | Manchester | Table of string`, plus `stuff` and
`until` fields. For that study, the proposal is:
- `code` becomes the one coder value (`Coder.t`, below);
- `stuff` is removed: it is in the table;
- `until` stays (lend) and gains `Violation`;
- `start_on`, `resync`, `hunt` and `read_from` stay as they are (timing,
  not coding).

The core exposes:

```ocaml
module Coder : sig
  type t                      (* <= 8 states, din / dout / inv, aux; cells per bit u *)
  type cell = bool            (* the level; with ~aux:`Own, (level, aux) *)
  val table :                 (* the one core constructor *)
    states:int -> ?din:bool -> ?dout:bool -> ?aux:[ `Off | `Complement | `Own ] ->
    ?unit:int -> ?ends:int -> ?recover:(state:int -> level:bool -> int) ->
    (state:int -> bit:bool -> cell * [ `Take | `Peek ] * int) -> t
  val inverted : t -> t       (* the port's inv bit: segments, idle and reads too *)
end
val line : ?tx:_ -> ?rx:_ -> ?idle:_ -> ?bit_order:_ -> ?coder:Coder.t -> ?de:_ -> timing -> line
val cells : ?else_:_ -> string -> item         (* raw cells: the table bypassed (OUT raw) *)
val coded : else_:_ -> item list -> item       (* code violations: stuff errors, bad cells *)
```

The library is OCaml, not the core:
- line codes: `Coder.nrz`, `nrzi`, `nrzm`, `manchester`, `manchester_ii`,
  `biphase_mark`, `biphase_space`, `diff_manchester`, `miller`;
- `stuffed ~after ?ones base`: the product with the base. It keeps dout,
  and for CAN it builds din + dout, so USB is `stuffed ~after:6 ~ones:true
  nrzi` in 7 states;
- `pulses ~zero ~one`: cell patterns, variable lengths included;
- `cells ~n f`: today's `Coding.cells`, unrolled into states;
- `pair`, `ami`, `arinc`, `spacewire`, and `carrier net`.

A build error names the state count when a product exceeds 8.

**What the DSL loses:**
- the `coding` type and its variants Nrzi, Manchester and Cells;
- the `Coding` module (`cells`, `biphase_mark`);
- `line ~inverted`, which becomes `Coder.inverted`;
- the `stuffed` item. Stuffing becomes a property of the line's coder:
  - the unstuffed parts of a frame are `cells` (HDLC's flags, CAN's
    tail), which the DSL already has;
  - a stuff error is a violation, caught by `coded ~else_` or by `until
    Violation`.
- `Manchester`'s own reader rule (an edge, then 3/4 bit) becomes the
  table reader with resync (a semantic change, bounded by rsy; it is the
  risk in section 9).

`chars` stays: it is framing with an edge start, not a coding.
`Timing.pulses` stays for segment alphabets; the compiler maps one onto
the coder when the lengths share a cell and it fits in 8 states.

**How the compiler fills the table** (`Coder.regs : t -> (x, value)
list`, written with the line's PCFG while the port is idle):
- state numbering: state 0 is the start;
- m: the encoder run over the hunt pattern, from state 0;
- ends;
- x15 and the rows;
- checks W1-W3;
- `cells_per_bit` for the checker's due and deposit bounds;
- the hunt pattern in cells (the encoder's y sequence of the pattern's
  bits).

The image builder gives the line a port whose class has the feature
(`coder`, as `pin_feat` does today), or refuses with the pin named.

## 7. The certifying validator (docs/studies/certify.md, origin/r4-cert2)

- **The certificate** carries `coder p <x15> <row0..row7>`. The validator
  checks three things:
  1. the ISA's PCFG writes of p equal these words;
  2. the IR's line coder gives the same words through the shared
     `Coder.regs`, a pure function (single source);
  3. `Coder.check` (W1-W3) holds, which is a finite enumeration.
- **The observables become cells.** Each line slot is a cell. Both sides
  compute their cells with the same `Coder.tx_cell` / `rx_cell` over
  `Smt_comb`, so the obligation for a slot reduces to two equalities, one
  for the data bits and one for the coder state, plus the time window. A
  cell's level never needs a solver proof of its own.
- **The relation R at a cut** gets the port's (s, pl) equal to the IR
  line's coder state. This is a new term in `home` (`home coder p` = the
  IR line's state), like the port config's `tcfg`.
- **Timing.** The cells in a word depend on the data. The validator
  unrolls `tx_cell` over a word's n ≤ 16 bits (at most 16 x 8 = 128
  table lookups, as an ite chain on a 96-bit constant table). Or it
  splits modes on s at the cut, as it splits the port's queue shapes
  today.
- **Receive.** The IR side of a receive is defined by `rx_cell`, the
  same function. So the DSL property "the receive reads what was sent"
  is the theorem in section 1, and it holds for any table with W2: it is
  not an obligation per program.
- **Trusted base.** It gains `Coder.step` (about 30 lines, proved equal
  to the RTL by tport_props for every table) and `Coder.check`. It loses
  the per-feature port cases (stuffing, NRZI, Manchester), which certify.md
  section 8 would otherwise have to add one by one ("per board, extend
  ... NRZI, stuffed ...").

## 8. What it unlocks, by board

These follow from the composition rules in section 2. Except for USB,
whose port side F2 already measured, they are not yet compiled.

| board / held-out | today | with the coder (port 1) |
|---|---|---|
| usb_fs, usb_ls | F2 (stuff, nrzi, pair) | the same port-side work; the table instead of 3 features |
| can, can_fd | software stuffing, 1-3 slots; F2's lowering excludes arbitration frames | stuffing with arbitration in the port (loss goes on as RX in the same table), the tail as raw cells: compiler work |
| hdlc | software stuffing: > 8 slots (transmitter) | flags as raw words, stuffing and the closing flag (violation end) in the port |
| eth10, dali, mil1553, psi5, rc5, oregon | manch mode | Manchester table + rsy (eth10 at P = 6 to validate) |
| spdif, USB PD (heldout-3 #1: refused, 1094 words) | software BMC | BMC table + rsy; 4b5b by LDX |
| heldout-4: sirc, x10 (carrier), irda (inv), dpaux (raw sync on Manchester), peci (quarters), asi (pin pair), ltc (BMC + rsy) | workarounds or refused | direct forms |
| ws2812, dshot, ir_nec, dcc, joybus (pulses) | segments, one item a segment | optional: the coder, one word a 16 bits (compiler) |

## 9. Recommendation

**Adopt the coder (8 states, z, carrier) on package C's port 1 (P1),
and drop the special line features it replaces.** Take the lead port as
well (P2) only if drop 2's routed run leaves the margin.

**Replacement list:**

| removed | where | replaced by |
|---|---|---|
| stuff (x6), package token `+stuff` | tport, pkg.ml | the table (run states) |
| nrzi (x9 rel, inv), token `+nrzi` | tport, pkg.ml | dout (rel); inv (port-wide) |
| pair (x9 pair), token `+pair` | tport, pkg.ml | aux mode ~level; the segment aux rule kept |
| manch (mode bit 3), on every class | tport | the Manchester table + rsy |
| the line-code table (x2..x5, `Tport.Code`, features code / code_rx), token `-code` | tport, pkg.ml | the coder |
| F2's ghost cases and section 9's stuff / nrzi / pair text; section 7 | tport_props, tport.ml | `Coder.step`, one property |
| `coding` (Nrzi, Manchester, Cells), `Coding.*`, `line ~inverted`, `stuffed` | proto.mli | `?coder:Coder.t` (library) |

Kept: lend (with the violation source), keep / ahead, hs, rsy, es, ck, co,
od / odr, mon / arb, stamp, lanes. Added: raw words (OUT aux 3 / f[12]),
x15..x23, and inv on every port.

**Risks:**
1. **eth10 without manch.** The edge-blanking Manchester reader handles
   ±0.5-cycle jitter on 3-cycle half bits; cells + rsy have to show the
   same in the eth10 e2e. manch costs 0.14k a port. If it fails, keep
   manch on port 1 only (+0.16k) until the coder passes. manch is not on
   the critical path.
2. **Schedule.** This is a bigger RTL change than F2, which is built and
   proven:
   - RTL in tport (the word end counts takes; the table): about 1.5
     agent-days;
   - the ghost and props: 1.5;
   - the compiler (`Coder.regs`, raw words, lowering usb / can / hdlc /
     Manchester onto it): 2-3;
   - e2e on usb_fs, can, eth10 and dali.

   It must land in drop 2 (by 01-07). If it slips, ship F2 as is: the
   coder is not taped out, and F2's area is already in the plan.
3. **One coded line an image (P1).** A combo with two coded lines at once
   (USB + CAN) is refused with the pin named, as F2 on port 1 is today.
   Half-duplex pairs need one port (rnet).

**Owner decisions:**
- (a) P1 or P2.
- (b) z and carrier, together 0.9k (the pin pairs and IR carriers of the
  held-out sets): take them or go lean.
- (c) Drop manch everywhere now, or after eth10 passes.
- (d) The DSL break: `stuffed`, `~inverted` and `Coding` go into
  `Coder`; that is the dsl-core study's call.

**Rejected alternatives:**
- the old phase table (3 phases per bit, 2-bit LUT): 3.6k with no
  stuffing and no resync;
- 16 states: 2x the area, and nothing in section 3 needs it;
- 4 states: 3.1k, but stuffing does not fit;
- the table on all 6 ports: +31k;
- a chip-wide shared table: it saves 3k on P2, but then both ports must
  use the same code.

## 10. The prototype (`docs/studies/linecode-src/`)

- `coder.ml` is the reference:
  - the step functions, `encode` / `decode`, `check` (W1-W3) and
    `cells_per_bit`;
  - the library (25 codes);
  - the independent reference encoders;
  - the tests (all PASS): round trips, references, USB stuff error and
    SYNC hunt, HDLC closing flag, CAN stuff error, Manchester
    re-alignment;
  - `ocaml coder.ml DIR` writes the testbench vectors.
- `coder.v` is the RTL block. `cells_sim.v` holds the latch models for
  simulation, and `tb.v` is the testbench.
- `check.sh` runs the model, then coder.v against it on every code. On
  random frames, TX and RX with cells flipped at random:
  - 7,105 cells and 149 violations, 0 errors;
  - three injected mutants (the read rule, the sender's constant-row
    rule, the violation rule) give 2,183, 53 and 833 errors.
- `area.sh` gives the variants' area (asks/area.sh's method). The
  section 4 numbers are hw/barrel_area.sh's run of the same files (paths
  included).
- The section 4.2 numbers come from
  `CHIP_PKG=C BARREL_VARIANT=C TPORT_VARIANTS=1 barrel_blocks` on
  r4-tier2-ahead, with two variants added locally (`nocoded` = f0 without
  stuff, nrzi, pair and manch; `f0nomanch`), and BLOCKS of the
  tport_{uio,lead,uo} variants through hw/barrel_area.sh. They are not
  committed: the branch is not mine.

## 11. Shared coders

[linecode-2.md](linecode-2.md) (2026-12-29) takes this coder to every
port at once. One bank of code rows is shared by the chip (R = 8), and
each port has its own row mux and stepper. That is 16.0k µm² for 6 ports,
against 33.6k for 6 copies of this coder, with the same step function.
It also changes the resync rule, which 10BASE-T on the coder needs.
It supersedes section 4.3 (placement) and section 9's per-port choice.

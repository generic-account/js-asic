# Minimal general changes for the held-out protocol gaps

Status: design study only; no code changed. Input: the held-out probe (13
protocols, gaps ranked in its reply; sources not in the repo). Read with:
proto.mli (language), barrel-checker.md and barrel_model.ml (checker),
compile/barrel*.ml (compiler), bdecode.ml and bisa.ml (ISA), tport.ml §1-3
(port), barrel-rtl.md, prior-art.md.

Rule used throughout: put a feature in the port or ISA only if no
instruction stream can do it at the protocol's standard speed. The port and
ISA freeze at tape-out. The language and compiler can change after it,
because programs load over SPI. Area figures are rough estimates, not
measurements. Headroom: the core is at 59.6% and the budget is ~65%, which
leaves about 65k µm².

## 0. The answer

| # | mechanism | layer | gaps closed (probe numbering) | freeze? |
|---|---|---|---|---|
| M1 | **Anchored timing**: timed steps start at a time relative to an anchor, with a checked window. Runs have no defined duration. | language, checker, compiler, interp | 1 (all 6), and the UPDI guard time | no (uses the existing @T, es and rsy) |
| M2 | **Line alphabets**: user-defined cell codings, raw `cells` items, pulse symbol sets with tolerances, framing strings | language, compiler (software tables); port LUT optional | 2 (all 5), 3 (all 4 on TX and RX), 4 (DCC, joybus, 1553 no-middle), 10 (chars without stop, run-time segments, autobaud, inversion) | no |
| M3 | **Routines**: `let%routine`, lowered to CALL/RET. ISA: `JR ra` and `CALL L` that writes its link into a register | language, compiler, small ISA | 5 (all 3); computed `goto` | **yes** (2 opcodes) |
| M4 | **CRC accumulators** as first-class values | language, compiler | 6 (all 3) | no |
| M5 | **Both-edge timing** (`~sample:Both`) | language, compiler | 7 (both) | no |
| M6 | **Shared vars** in the data SRAM | language, compiler | 8 (both) | no |
| M7 | **Input conditioning**: each of the 4 nets is f(pin a, pin b); a majority-of-3 filter per pad | chip (pad and nets) | 3 (data-strobe RX), 4 (FlexRay vote) | **yes** |
| M8 | **Open-drain per item** (one item flag) | port, ISA | 9 (I3C, including an I3C target) | **yes** |
| M9 | **Fractional bit timer**: b alternates between b and b+1 | port | 10 (S/PDIF TX rate; also I2S/TDM audio rates) | **yes, optional** (the fallback is the board clock) |
| M10 | **Semantics fixes**: preload on a clocked_by send, release at the next change edge, per-field bit order, `~budget` waits, inverted lines, no transaction limit on barrel | language, compiler, checker | 10 (PS/2 host, SMBus ACK/STOP, ARINC order, SMBus cumulative, S.BUS, UPDI) | no |

Unsupported, by design (§6): QSPI DTR and SpaceWire at their full
standard speeds, and the I3C 3-cycle readback.

## 1. Gap 1: timing that depends on step costs (soundness)

**The problem.** In proto.mli, "Time" gives every step in a run a fixed
cycle cost (engine microcode). A fresh transfer then starts at the end of
the previous timed step plus the run's cost. On the barrel target, a run
costs ops × issue gap, plus the pipe, plus the WAIT wake-up phase. The
barrel checker (barrel_model.ml `step`) checks only inside transfers. It
never checks where a fresh transfer's grid lands relative to the event the
program waited for. So S/PDIF RX, 1553, joybus, SpaceWire RX, the PS/2
host and the UPDI guard time pass the checker, but are correct only under
engine step costs. LIN (`slot_end` in lin.ml) and onewire (the presence
sample after `hold i`) rely on run cycles in the same way.

**The fix: make the window explicit (M1), and reject anything left
implicit.**

| piece | semantics / syntax sketch |
|---|---|
| run duration | A run takes some time in [best, worst]. The target's model gives the interval; the language promises only order. `summary` prints the interval per run. |
| anchor | Every timed step has an anchor: by default, the end of the timed step before it (the cycle its condition was seen, or its last read). A `~mark:m` on a timed step names its start, so `~from:m` can chain from it without drift (LIN slots). |
| `hold t` | Ends exactly t after the anchor, not after the run. A run that may be longer than t is a build error that names the run, its worst case, and the slots or speed that would fit. |
| `~at` | `send ~at:(exactly (us 4)) l [...]` or `receive ~at:(window (us 4) (us 12)) l [...]`: the transfer's first change or read lands in the window. `exactly t` is `window t t`. `~timeout` counts from the anchor in the same way. |
| edge start | `receive ~on_edge:(falls rx) l [...]`: the grid starts at the edge (port mode es). This is exact in hardware and needs no run budget. |
| other side's promise | `let%pin clk = input ~min_gap:(ns 500)`: the shortest time between edges the other side may produce. |

**Checker rules (all targets; build errors):**
1. An *unanchored fresh grid*: a fresh `receive` on a `period` or `pulses`
   line with no `~at`, `~on_edge`, `~hunt`, `chars` or hard sync (`~resync`).
   Its bit grid would float by the run's interval. Also, a fresh `send`
   whose line or frame declares a response window, with no `~at`.
2. Run overrun: for each anchored step, worst(run) + setup ≤ hi. On barrel,
   setup is the @T delay segment written by T−4 and the item by T−3. If
   best(run) < lo, the compiler pads to lo with @T, so only upper bounds
   need checking and xcheck stays one-sided.
3. Missed edge: a `wait` on an edge of pin p, reached again in a loop (or
   after a step that consumed an edge of p), must re-arm within
   `min_gap(p)` minus the wake-up interval. A pin with no `~min_gap` that
   such a loop waits on is an error on barrel. Edges are not remembered.
4. Wake-up interval (barrel): a WAIT sees its source at its next issue.
   Resume lies in [e+1, e+g] plus the pipe, where g is the issue gap. Slots
   are static, so the interval is exact. The checker stays exact; it now
   computes intervals instead of points.

**Interp:** a jitter mode (the CI default for barrel) draws each run's
length from the checker's interval. Tests then catch any reliance on step
costs that is left.

**Lowering (no new hardware).** An `exactly`/`window` from the previous
timed step's end becomes SETT/ADDT and `OUT/PSTART @T`. An anchor that is
already exact (an @T step, or a mark) gives an exact start. An anchor at a
WAIT's wake-up is quantised to the slot, and the checker includes that
jitter (≤ g−1) in the window. `~on_edge` becomes PSTART with es (and rsy
if resyncing). Every held-out case fits these rules:

| case | written as | exact? |
|---|---|---|
| S/PDIF RX, 1553 RX, joybus RX | `receive ~on_edge` (cell coding, M2) | yes (es) |
| 1553 response 4-12 µs, UPDI guard ≥ 2 bits | `send ~at:(window ..)` | jitter ≤ g−1, inside the window |
| SpaceWire RX (wait loops) | M7 net + clocked_by; or a loop with `~min_gap` | rule 3 checks it |
| PS/2 host start bit | M10 preload | yes (port ck preload) |
| LIN slots | `send ~mark:s` / `~at:(exactly slot_len) ~from:s` | yes (chained T) |

Optional hardware: a port-side "last edge stamp" readable while items run.
It would give exact TX anchors on edges of *another* pin (~300 µm² per
port, ~6k total). No held-out protocol needs it, because windows absorb
the jitter, so leave it out unless the LUT job adds a stamp path anyway.

## 2. Mechanisms

### M1 Anchored timing (see §1)
- Simplifies: LIN (`slot_end` disappears), onewire (presence sample
  `~at`), CEC/DALI (start-bit and break timing written as windows), glitch
  (exact delays without counting runs).
- Cost: checker interval propagation (~300 lines in barrel_model and the
  engine model); compiler @T lowering (~150 lines, ops exist); interp
  jitter (~100); a migration lint listing the 49 instances' implicit
  anchors.
- Proof: the checker stays exact (intervals, static slots). Port proof
  unchanged. xcheck adds the run interval bound.

### M2 Line alphabets (one construct for codings, violations, symbols)
| part | syntax sketch | semantics |
|---|---|---|
| cell coding | `Coding.cells ~n:2 ~state:1 (fun ~bit ~state -> cells, state')`; library: `manchester`, `biphase_mark`, `bipolar_rz ~partner`, `data_strobe ~partner`, `inverted c` | Each bit is n cells at n× the bit rate, on tx (and on a partner pin if given). The build tabulates the function. A cell pattern read that is not in the table runs the item's `~else_` (no middle, code violation). |
| raw cells | `cells ~else_ "11101000"` (with `~relative:true`: xor with the current level) | Cells sent or expected as given, bypassing the coding: S/PDIF preambles, the 1553 sync (`"111000"`), the FlexRay end sequence. `field ~cells` reads raw cells into a var (preamble kind). |
| symbols | `Timing.pulses ~symbols:[ zero, [low, us 1 -- us 2; ...]; one, ...; stop, ... ] ()`; items `sym stop`, `width ~into:v` | Any number of symbols. Each segment is a nominal length with a min-max read tolerance. A read outside every symbol runs `~else_`. Segment lengths may be `cycles_of`. |
| framing | `chars ~start:"10" ~stop:"" ~parity [...]` | Constant bits before and after every 8 data bits. UART is `~start:"0" ~stop:"1"`. FlexRay BSS is `"10"`, followed by `reserved` FES bits. |

- Lowering, with no new port feature. Cells: NRZ port words at the cell
  rate, encoded and decoded through nibble tables in the data SRAM
  (16-64 words each; LDX, EXT, INS: about 6-8 ops per 16 cells). RX uses
  rsy at the cell rate, so drift and fractional rates resync on edges.
  Symbols: segment items on TX (count from a register for run-time
  lengths); `~on_edge` plus TIME/TSMP width compares on RX. Framing: as
  `chars` today, with a constant start/stop table.
- Speed check (estimates): S/PDIF TX at 48 kHz is 6.144 Mcell/s (~9.8
  cycles a cell), 160 cycles per 16 cells against ~64 at 1 slot. The 1553
  cells are 30 cycles. ARINC 429 is slow. SpaceWire DS TX at 10 Mbit/s is
  ~22 ops per 96 cycles at 2 slots, which is tight; the LUT option helps
  there.
- Simplifies existing protocols: `dmx512.ml`'s "GAP" (a break and MAB
  become symbols in the frame), LIN break, CEC start bit, DALI break,
  onewire reset/presence, the IR NEC leader and repeat code, DSHOT/WS2812
  (same form), usb_ls NRZI (a 1-state cell coding).
- Cost: language M (alphabet types, tables at build time); compiler M (the
  table lowering replaces per-bit soft code; S/PDIF chip-coded goes from
  1559 words to tens); checker: tables cost op counts like any loop.
- Proof: none in hardware. The checker stays exact (table ops are fixed).
  A round-trip property (decode ∘ encode = id) per coding, at build time,
  over all table entries.

### M3 Routines
- `let%routine r = [steps]` / `call r`: no timed steps across a call
  boundary except whole transfers. The compiler lowers it to CALL/RET.
  Nesting and bit subroutines inside a routine need a second link, so the
  ISA gets `CALL L, rd` (the link goes into a GPR, spilled to the page by
  the compiler) and `JR ra` (PC := ra). Free opcodes: 21-23, 31, 39, 43-47,
  59-63 in bdecode.ml. `JR` also gives computed `goto` (machine dispatch
  on a var: jump tables) and returns at any depth.
- The checker drops the engine's 8-transaction class limit under barrel
  (a transaction is an entry PC).
- Closes: UPDI (1584 → <1024 expected), SMBus, chip-coded S/PDIF (with M2).
- Cost: ISA decode plus a PC-mux input from ra (~200 µm²). Compiler: S
  (outlining exists; add user routines and nesting via a spilled link).
- Proof: barrel.sby gains the PC-from-register path; isolation is
  unchanged. The checker costs a call as its ops (+2), exactly.

### M4 CRC accumulators
- `let%crc pec = crc_acc ~width:8 ~poly:0x07 ~init:0`; items
  `feed pec [ ... ]` (feeds these bits; can appear in several frames and
  transfers, and can skip ACK slots); steps `reset pec`; items
  `crc_field pec` (send, or read and check `~ok`). Today's `crc` is sugar
  for reset + feed + crc_field. Nesting kinds is allowed (FlexRay CRC-11
  inside CRC-24). Parity over lanes is `~width:1` fed from two lanes.
- Compiler: one register pair per live accumulator (spilled to the page
  between transfers). The CRC op exists. Chip check: distinct polys ≤ 4
  (the host's poly table, 0x3050).
- Simplifies: CAN/CAN-FD (CRC over stuffed regions stays one region), SD
  (per-lane CRC16), HDLC.
- Cost: language S, compiler S. Proof: none in hardware.

### M5 Both-edge timing
- `Timing.clocked ~sample:Both` / `clocked_by ~sample:Both`: one bit per
  clock edge. On their clock, the port reads on erise and efall (it does
  already). On our clock, the compiler times the data port at half the
  period, started on the same @T as the clock port.
- Closes QSPI DTR (one controller on the lane leader, not 3 processes) and
  SpaceWire RX (with M7). Cost: compiler S, checker S (half-period due
  rule). Proof: none in hardware.

### M6 Shared vars
- `let%shared link_up = bits 1` (declared per program; one writer
  process, any readers). These are words in a common data-SRAM page, read
  with LDX at an absolute address. A word is atomic: one SRAM access per
  cycle, and only the thread in X uses port A. A `wait` on a shared var is
  a polling loop; the checker reports its latency bound. Shared vars may
  not appear in `~on` or `stable` (no cross-thread events).
- Closes SpaceWire full duplex and the dual-redundant 1553 RT. Cost:
  language S, compiler S. Proof: none in hardware; timing stays per-thread
  exact (no blocking).

### M7 Input conditioning (freeze)
- Nets: each of the 4 chip-wide nets becomes `lut2(pin a, pin b)`, from a
  second pin select and a 4-bit truth table. XOR gives the data-strobe
  clock and quadrature; AND/OR gives Wiegand and either-line-active.
  Language: `clocked_by (net (d ^: s))`.
- Filter: an optional majority-of-3 per pad, after the synchroniser, which
  adds 2 cycles. This is FlexRay's voting, I2C's 50 ns spike filter and
  general noise rejection. Language: `input ~filter:Maj3`. The checker
  uses 3 + 2 as that pin's "seen late" time.
- Cost: nets ~4 × 300 = 1.2k µm²; filter ~80 µm² × 20 pads = 1.6k µm².
- Proof: tport is unchanged (nets and pin_s are inputs). Add a chip test
  and the checker's per-pin pin-time constant.

### M8 Open drain per item (freeze)
- Item flag `od` (P-format spare bits 3:0 to tport f[9]): pin_oe =
  drv & ~((od_mode | od_item) & lvl). DSL: `push_pull [items]` /
  `open_drain [items]` regions on an `inout` line.
- Without it, a line we clock could pause the clock and PCFG between
  phases (compiler only). An I3C *target* (their clock) cannot, so the
  flag is needed there.
- Cost: ~20 µm² per uio port. Proof: one more term in the tport pin
  property.

### M9 Fractional bit timer (freeze, optional)
- Mode register 3 (CFG field 3, free) gets an 8-bit fraction. Each bit's b
  phase is b or b+1, from an accumulator carry. Language: `period (hz
  6_144_000)` (and `cycles_frac`). Jitter is 1 cycle.
- Alternative with no hardware: `program ~clock_hz:61_440_000` (TT
  demo-board clock is programmable). It is exact, but sets one clock for
  the whole chip.
- Cost: ~470 µm² per port; uio and uo only (15 ports) is ~7k µm².
- Proof: the tport reference model gains the accumulator; event times
  become b or b+1 by a known function, and k-induction extends.

### M10 Semantics fixes (language and compiler only)
| fix | closes |
|---|---|
| A fresh `clocked_by` send drives its first bit as it starts (port ck preload exists) | PS/2 host (a bit before the first clock edge) |
| Tx driven in a transfer's last bit, `by_receiver` included, releases at the next change edge of the line's grid (a queued release item) | SMBus ACK released while SCL is high |
| `field ~order:Lsb_first` per field (BREV) | ARINC labels |
| `wait ~budget:acc`: the timeout is the remaining budget, and `~elapsed` is subtracted from it | SMBus cumulative clock-low |
| `line ~inverted:true`: the compiler flips edges, idle level and words (1 XOR per word) | S.BUS (no external inverter) |
| barrel: no transaction-count limit | UPDI |

## 3. Coverage: each gap and what closes it

| gap (probe) | protocols | closed by | needs freeze |
|---|---|---|---|
| 1 step-cost timing | S/PDIF RX, 1553, SpaceWire RX, joybus, PS/2 host, UPDI | M1 (+M10 preload) | no |
| 2 violations/extra symbols | S/PDIF, 1553 sync, joybus stop, FlexRay FES, PS/2 start | M2 raw cells/symbols, M10 | no |
| 3 line codings | biphase-mark, ARINC RZ, data-strobe, S.BUS | M2 cell coding; DS RX also needs M7 | M7 |
| 4 validity | DCC width, joybus cells, 1553 no-middle, FlexRay vote | M2 tolerances and table invalids; M7 filter | M7 |
| 5 code size | UPDI, SMBus, S/PDIF chip-coded | M3, M2 tables | M3 (ISA) |
| 6 CRC scope | SMBus PEC, FlexRay nested, ARINC lane parity | M4 | no |
| 7 both edges | QSPI DTR, SpaceWire RX | M5 | no |
| 8 shared state | SpaceWire FD, 1553 dual | M6 | no |
| 9 od/pp switch | I3C | M8 | M8 |
| 10 singles | S/PDIF rate; ARINC order; DCC run-time; SMBus cumulative; UPDI autobaud; FlexRay stop; SMBus STOP; I3C round trip | M9 or clock; M10; M2; M10; M2 `width`; M2 framing; M10; unsupported | M9 (optional) |

## 4. The port line-coding LUT (being A/B tested elsewhere)

The LUT is not needed for coverage: M2 does every held-out coding in
software at standard speed. It buys speed (no table ops per 16 cells) and
code size, mainly for SpaceWire TX and fast Manchester variants. If it is
taken, it must include:

| must have | why |
|---|---|
| inputs: data bit, cell index (≥ 2 cells a bit), previous output level, 2 state bits | biphase-mark (level), DS (strobe), bipolar RZ (phase) |
| outputs: level, oe, **partner pin level and oe**, next state | ARINC RZ and DS drive 2 pins. Today only the lane leader drives a neighbour, so the partner path must reach every uio pair. |
| per-item **raw** bypass (the item's bits are cells, sent as given) | code violations, preambles, sync, the FES |
| per-item state **set** (or the od bit as a state output) | preamble polarity; the I3C od/pp switch (it then subsumes M8) |
| RX: **inverted read path**, and a cell-pair decode (prev cell, c1, c2) → bit plus a sticky **violation flag** (flag 4 in PSTAT) | S.BUS at speed; biphase-mark RX; 1553 no-middle in the port |
| table loads through CFG with an index (CFG has one free field; 64+ bits need f[3:2] as an index) | the table is wider than one 16-bit write |
| works with rsy and es | cell-rate resync, edge-anchored grids (M1) |

The compiler keeps M2's software lowering as the fallback. The LUT is just
a faster lowering of the same `Coding.cells` table, so the language does
not change either way.

## 5. Ranking (value/cost)

**Before freeze (ISA / port / chip):**

| rank | item | area | why it must be now |
|---|---|---|---|
| 1 | M7 nets as lut2 + pad majority filter | ~2.8k µm² | DS RX is impossible in software at 10 Mbit/s; filters can't be added later |
| 2 | M8 od item flag | ~0.2k | an I3C target can't pause the other side's clock |
| 3 | M3 `JR ra`, `CALL L, rd` | ~0.2k | unbounded routine nesting and jump tables after freeze |
| 4 | M9 fractional timer (uio+uo) | ~7k | audio rates; skip it if area is tight and document the board-clock fallback |
| 5 | LUT decision (other job) with the §4 must-haves | per that job | speed/code size only, not coverage |
| — | tests/proofs of existing features M1/M2 rely on: es+rsy on a period RX at cell rate; @T then a segment item; segment count from a register; PCFG between items on a paused our-clock port | 0 | they become contract, so prove them now |

Total for ranks 1-3: ~3.2k µm²; with M9, ~10k (well inside the 65k
headroom).

**After freeze (language/compiler/checker), in order:**
1. M1: soundness first. Until it lands, mark barrel passes of fresh
   unanchored grids as "unchecked" (rule 1 alone is a small change and can
   land first).
2. M2 (cell codings, symbols, framing).
3. M4, M3 (language part), M10.
4. M5, M6.

Precondition: fix the 3 broken xcheck bounds (commit ba64c59). Also, the
compiler lowers to bisa.ml's study port (32-bit FIFOs, hunt, TSMP), not
tport. M1/M2's lowering must target the tport contract, or xcheck cannot
bound it (barrel-checker.md, "Where the models disagree").

## 6. Hardwiring avoided, and what stays unsupported

| tempting per-protocol feature | general alternative |
|---|---|
| biphase-mark / DS / bipolar-RZ / inverted port modes | M2 cell codings (software tables), or the generic LUT |
| S/PDIF preamble or 1553 sync detectors | raw `cells` items, `field ~cells` |
| FlexRay BSS/FES or 8× strobe logic | framing strings, the majority filter, rsy |
| SMBus/I2C timeout counters in hardware | `wait ~budget` (TIME arithmetic) |
| UPDI/LIN autobaud hardware | `width ~into` + `cycles_of` |
| a data-strobe receiver block | net = lut2(d, s) plus the existing ck mode |
| CRC per protocol in the port | M4 accumulators on the existing CRC op |

Stays unsupported:
- QSPI DTR at standard clock rates (≥ 4 cycles a bit at 60 MHz; M5 gives
  correctness at ~4-7.5%), and SpaceWire above ~10 Mbit/s (6 cycles a bit;
  the synchroniser and issue rate bound it).
- The I3C 3-cycle readback round trip: the 2-flop synchroniser and output
  register are needed for metastability. Accept the 4% loss.
- More than one thread driving one pin's port (the QSPI 3-engine
  workaround): use M5 instead.
- Cross-thread events (an `~on` on another thread's var). M6 gives polling
  only. Real events would need per-thread hardware, and no held-out case
  needs them.

## 7. Follow-up jobs

1. Checker rule 1 (unanchored fresh grid) and rule 3 (missed edge) on the
   barrel target. These are small, and reject the 6 gap-1 programs today.
2. M1 in full (language, interp jitter, @T lowering, migration lint over
   the 49 instances).
3. RTL: M7 + M8 + M3 ISA ops, with tport/chip tests and proofs; measure
   area; decide M9.
4. M2 prototype: `Coding.cells` and table lowering. Bench S/PDIF TX/RX,
   1553 and ARINC against the probe's numbers; feed the results to the LUT
   A/B.

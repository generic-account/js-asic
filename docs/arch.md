# The architecture (r5, phase 1)

**History:** the phase-1 design record (r5-arch). The old DSL, its
interpreter, jsc, xcheck, TV and the packages other than R5 it names
were removed at W10c (2a9cbf0, 007efaa); "today" below is that flow's.
The current flow: dsl/README.md, docs/flow.md, docs/verification.md.

The chip runs protocol programs written in a small core (section 2). The
core's semantics is the hardware's own contract: a thread's statements in
zero time, plus the port's contract, plus the condition entry's, plus
FIFOs. So the reference interpreter, the certifying validator and the
hardware proofs share one definition of each part, and the compiler's only
freedom is where a window allows it (section 2.4).

Base: dsl-v4 f89b719 + r4-dslcore + r4-coder2 + r4-fit (22bd017). Target:
package C (4 threads, 6 ports, any-pin mux, 1P data SRAM, 8 slot entries,
issue variant C, up to 1 issue a cycle). Prototype: dsl/core (core,
interpreter), compile/core (compiler), hw/coder + tport (coder bank).

## 0. Answer

- **The core** (dsl/core/core.ml, version 1): 15 statements over 16-bit
  words, one coder record of 11 fields (each a port feature), two items,
  condition entries. Its semantics is executable: `Core_eval`,
  `Port_spec`, `Cond_spec` (functors over Comb.S), `Core_interp` (the
  reference, with interp.mli's interface), `Core.Window` (the target's
  only freedom, one definition for interpreter, validator, comparator).
- **It runs.** Core boards for uart, spi target, i2c, usb_ls, Manchester
  and NRZI compile (compile/core) to images the existing chip loads, and
  pass end to end on the RTL where today's do, and more: i2c, i2c_register_arbitration
  and arb_rw pass on every side (today FAIL, >8 slots; the core needs 2,
  with F11 as library composition), usb_ls fits the program (913 words vs 1167), NRZI rx needs 1 slot (today 8), Manchester and NRZI run
  through the **coder bank on package R5**. Words are within ±20% of
  today's on the small boards. Port_spec equals the tport RTL on random
  streams (200 x 3000 cycles), with the coder too.
- **The hardware**: package C's barrel, 4 threads, 8 slot entries, issue
  C, unchanged; ports gain the shared coder bank (all 6 ports, R = 8,
  measured +21.4k) and lose Manchester and the code table; channels go
  8 -> 6 power-of-two rings (-14.3k); the condition unit stays (no
  stamps, no filters; cascade kept). Target **~341k µm²** (owner guide
  ~350k). F11, F13, F15 need no new block; F17 is one AND term.
- **Verification follows**: the interpreter, the hardware proofs' ghosts
  and the validator share Port_spec / Cond_spec / Core_eval / Window
  (with r4-cert2's tport_contract and issue_rule merged into them, W1-W2),
  so the validator proves only the thread side.
- **Migration**: 10 work items (section 6), parallel after W1; the old
  DSL, interpreter and compiler (~25k lines) go at W10.
- **Owner decisions** (section 7, accepted 2026-12-30): the ~345k plan
  with F8 on all ports, host byte packing, 6 channels, the rsy rule
  everywhere.

## 1. Principle: the core is the machine's contract

| layer | one executable definition | instantiated as |
|---|---|---|
| expression | `Core_eval.Make (Comb.S)` (ALU ops: `Bisa_sem`) | interpreter (Bits), validator (Smt_comb), lowering's folding |
| port (a pin under a coder) | `Port_spec.Make (Comb.S)`: tport's contract as a pure next-state function; the cell step is `Linecoder.Step` | interpreter (Bits), tport's ghost (Signal: the RTL refines it, SBY), validator (Smt_comb) |
| condition entry | `Cond_spec.Make (Comb.S)` | the same three |
| thread | the core statements (`Core_interp`) | the interpreter; the validator's IR side |
| ISA | `Bisa_sem.Make` / `Bisa_step.Make` (exists) | barrel RTL proof (formal-isa), ISA interpreter, validator's ISA side |
| timing freedom | `Core.Window` | interpreter (earliest point), validator (proves inside), e2e comparator (checks the RTL inside) |

What this removes from the verification stack:
- the interpreter's own timing language (Cost, run rules, pin-time
  rules, Timing.* readers): the port spec is the timing;
- the validator's port model (certify.md section 4): it runs the same
  `Port_spec` symbolically, so it proves only the thread side (the ISA
  path issues each port command inside its window);
- tport_props' hand-written ghost: the ghost is `Port_spec` over Signal;
- the comparator's tolerances as semantics: the RTL is compared with an
  interpreter of the same port contract, so the only slack left is the
  Window (start latency, deadlines, clock stretch).

Fuzzing then targets only the trusted base: the port spec vs the RTL
(formal covers it; fuzz as a smoke check), the ISA, the validator.

## 2. The core

`dsl/core/core.ml` (types and the semantics text), version 1.

Fifteen statements over 16-bit words, one port configuration record (the
coder), two item kinds. The semantics text is at the top of core.ml; its
executable parts are `Core_eval`, `Port_spec`, `Cond_spec` and
`Core_interp` (dsl/core). Prototype rulings (core.ml "rules settled")
are part of it.

| # | statement | meaning | ISA A | hardware it needs |
|---|---|---|---|---|
| 1 | `Set r e` | r := e | ALU, LDI, LD/ST (spill) | barrel ALU, RF |
| 2 | `Store t i e` | t[i] := e | STX / ST | data SRAM |
| 3 | `Crc r spec e n` | the barrel CRC step | CRC | CRC unit |
| 4 | `If e a b` | branch | Bcc / BI | |
| 5 | `Goto l` | jump (loops pass a blocking stmt) | JMP | |
| 6 | `Config p c` | the port's coder; waits for idle | PCFG(I) | port config regs, x15 coder word |
| 7 | `Put p item (At t)?` | queue an item; exact start at t | OUT / DRV (+ SETT, AT) | port queue, timer, AT segment |
| 8 | `Get p r n` | the oldest result | IN | port result |
| 9 | `Abort (Port p / Cond c)` | drop items, result, flags / clear fired | PABORT / cond CLR | |
| 10 | `Wait evs deadline` | first event or the deadline | WAIT (2 sources) + ADDT / SETT | event mux, thread timer T |
| 11 | `On [ev, l]` | preemption; fires once, at once if it holds | ON / OFF | ~on entries (2 a thread) |
| 12 | `Push ch e` | blocks while full | PUSH | bchan |
| 13 | `Pop ch r` | blocks while empty | POP | bchan |
| 14 | `Stamp r` | a cycle >= now (window) | TIME | thread time base |
| 15 | `End e?` | Done / Fail e | DONE / FAIL | |

Expressions: K, R, Op (Add Sub And Or Xor Andn Shl Shr Eq Ne Ltu Geu),
Ext, Par, Rev, Idx (a table), Pin, Ev (an event's level). Over Comb.S
with Bisa_sem's operators.

**The coder** (11 fields; each a port feature, none protocol-named):

| field | values | port feature (tport) | protocols |
|---|---|---|---|
| timing | `Rate {a; b}` (exprs) / `Clock_in {clock; sample; hold}` / `Clock_out {clock; a; b; cpol; cpha; od_clock; stretch}` / `Edges e` | timer (a, b, tick), ck, co, stamp | every timed line / spi target, i2s, ps2 / spi host, jtag, sd, mdio, qspi, biss / LTC, PECI rx, timers |
| code | `Linecoder.t`: nrz, nrzi, manchester, biphase, miller, usb, hdlc, can, ws2812, dshot, nec, sirc, dcc, arinc, spacewire, ami, apm, eth, `inverted`, `hunt ~pattern` | the coder bank + stepper | every coded line |
| od, idle, msb | | od, idle_lvl / drv, OUT msb | |
| start_on | edge | es | uart family, modbus, midi |
| resync | edge | rsy (new rule) | can, eth10, bmc, dali |
| hunt | bool | hs (lead, uio) | usb sync, hdlc flag, biss / sd start |
| read_from | pin | rnet | jtag tdo, spi host miso |
| until | cond | lend + the gated-segment rule | usb eop, spi frame on cs |
| lanes | [] / 3 pins | lanes (lead) | qspi, sd 4-bit |

Items: `Word {v; n; drive; read; check = No|Mon|Arb; rep; last; raw}` and
`Seg {level = Low|High|Released|Follow c; len}`. Conditions: `{a; b; lut;
mode = Plain | Held t | Count | Count_to n}` (no filter field: a held
entry of t cycles is the glitch filter). Events: Fired, Level, Taken,
Result, Flag, Data, Room.

**What left the language** (became library functions, lib.ml): send /
receive / field / chars / stream / expect / crc ~ok / machine ~on /
forever / stable / hold / wait ~elapsed / pulses / stuffed / coding /
~inverted / by_receiver / monitored / arbitration / within. The 20
constructs dsl-core.md section 1 marked REMOVE go with the old DSL.
Fields check (fields as the new keywords): the coder has 11, each a port
feature used by >= 3 protocol families; `stretch` is the only field with
no hardware (a bound the validator proves and the comparator checks).

## 3. Hardware primitives

Measured on package C at this tree (docs/studies/arch-src/area-c.md,
hw/barrel_area.sh method; C = **332.8k µm²**, 8.64 ns). Owner's guide:
about 350k by hw/pkg_area.sh (dvC, the one routed point), soft.

### 3.1 Threads, slots, issue (the barrel, 150.6k)

4 threads, a slot table of 8 entries, issue variant C (up to 1 issue a
cycle), ISA A. Every statement needs it; nothing here is protocol-shaped.

| part | µm² | core constructs | note |
|---|---|---|---|
| register file (4 x 16 latches) | 29.5k | Set, every expr | |
| per-thread contexts (PC, flags, T, LR, ~on) | 14.9k | all | ~12k a thread in all |
| CRC (+ poly latches 4.4k) | 19.5k | Crc | CAN, USB, SD, eth, modbus, ... |
| event-source mux, 4 copies | 10.8k | Wait (2), On (2) | the copies, not the list, cost |
| ALU (no CRC) | 9.1k | Set, If | |
| decode + 161 D->X bits | 11.3k | | X-stage decode: -5.2k, path 7.73 ns |
| W-stage port bus | 7.8k | Config, Put, Get, Abort | |
| slot table / issue | 6.2k | | yield (F3) built (W3b): token `yield` of C / R5, the rule `Issue_rule.Yield`; area within synthesis noise (R5 without it measured 1.7k larger) |
| thread timer (T, T reached, AT guard) | 7.9k | Wait deadline, Put At, Stamp | 16 bits (H1 stays: long times are library deadline chains) |
| ~on entries | 8.7k | On | 2 a thread |
| host tables, read-back, prog staging | 14.4k | host | |
| OUTC stash | 1.5k | none | **retire** (OUTC / INC unused by both compilers) |

ISA trim (Bisa 9, r5 ISA1; the op histogram over every registered core
program, the 61 held-out protocols included: docs/studies/heldout-5.md,
"ISA evidence" and its ISA1 re-run): removed, never emitted: INC, POP
nowait, the PUSH / POP pair hints, SAR, TST, ADDC / SUBC / CMPC, SEL,
INS, CIN's counter read (cnt) and the pin-low event sources (OUTC and
CHK left at Bisa 6). Kept, emitted by the core compiler: RDP (the `Pin`
expression), EVT (a Wait over more than 2 events, an `Ev` in an
expression), WAIT with two events, BREV (`Rev`: ARINC 429), CALL / RET
(shared code: the word budget), DBNZ, IN raw (qspi's lanes), PCFG from a
register (run-time rates). The ALU is 16-bit (wide arithmetic is
library code); the wide CRC stays.

### 3.2 Ports (6, 66.8k in place) and the coder bank

A port = the core's `Port_spec`: a queue (one running, one queued item),
one result, a timer, flags, and the coder. Base (drive only) 7.6k a port,
56-69% of each.

| feature | Δ a port (lead / uio / uo) | core | protocols | decision |
|---|---|---|---|---|
| timer + tick (u = 1/16/256) | 1.0-1.3k | Rate, Seg len | every timed line; long phases (dali, cec, ir) | keep, exact (a shared strobe saves 3.7k on 6 but is exact only to u: rejected) |
| ck (clocked by a net) | 0.3k | Clock_in | spi target, i2s, ps2, hdlc | keep |
| co (clock out) | 0.3k | Clock_out | spi host, jtag, sd, mdio, qspi, biss | keep; `stretch` is semantics only |
| mon / arb | 0.3-0.5k | Word check | can, i2c multi-master, 1-wire | keep |
| rsy | 0.13-0.16k | resync | can, eth10, bmc | keep, **new rule** (Tport bump) |
| es | 0.17k | start_on | uart family | keep |
| stamp | 0.23-0.29k | Edges | LTC, PECI rx, timers (F13) | keep (on every class) |
| rnet | 0.15-0.23k | read_from | jtag, spi host | keep |
| hs (lead, uio) | 1.7-1.9k | hunt | usb sync, hdlc, biss / sd | keep on lead + uio (short patterns can be coder rows) |
| lanes (lead) | 0.6k | lanes | qspi, sd 4-bit | keep |
| manch | 0.05-0.19k (1.0k on C) | none | | **retire** (coder: manchester rows + rsy) |
| code table (off at C, +3.4k a port) | | none | | **delete from the RTL** |
| coder: bank (R = 8 x 13 bits) + stepper a port | +3.25-3.37k a port, bank + glue 1.5k (R5 measured) | code | 25 codes, 6 at once (linecode-2.md) | **add** (decided) |
| lend + gated-segment rule (F17) | ~0.3k a port est. (vend measured inside the coder) | until | usb eop, spi cs frames | add |
| Seg follows a net (F15) | ~0.05k est. a port | Seg `Follow` | copies, uart_proxy, usb D+ copy, gated carriers | add |
| result register apart from the queue (F8) | +0.72k a port (r4-intC, uio) | Put / Get uncoupled | biss, ssi, fb_rx, sd, usb_fs | **add** (decided b) |
| second rate pair (tport 7 alt) | +10.5k on R5's 6 ports with shadow (pkg_area) | Rate alt, Word alt | CAN FD BRS, I3C, PECI | **add** (r5 W3d, owner A) |
| shadow word (tport 7) | ~0 (with alt) | Word drive false + Mon | CAN FD TDC, echo compares | **add** (r5 W3d) |
| idle follows net 3 (tport 7 ifol) | +0.1k | coder follow | uart_proxy's copy from load | **add** (C1) |

The broadcast bus to each port is 81 shared bits (80 before tport 7's f[13]) (+ wr, rd, pin_s): the
wire cost that dominates routing. wd_q / f_q (29 bits) are the latch data
a cycle late; folding them is a later routing lever, not a semantic one.

### 3.3 Condition unit (33.8k)

8 entries (~2.8k each: 2 sources + previous values, 16-bit LUT), 4
12-bit counters with a tick (~2.9k each). Core: `cond` (Fired, Level,
Held, Count, Count_to), `until`, Seg `Follow`, soft flags. Protocols:
i2c START / STOP, usb SE0, stable / timeouts, quadrature, carrier gates.

| item | µm² | decision |
|---|---|---|
| entries x 8, 2 sources | 22.4k | keep (1 source would save 10.9k but loses every two-pin event) |
| counters x 4 | 11.7k | keep, exact tick (shared strobe -2.7k, inexact: rejected) |
| cascade (F4) | +1.4k (W3b, R5 measured) | built (W3b): token `cascade` of C / R5; a core `Held t` past one entry's reach (4095 x 256) takes a pair (`Cond_spec.pair`), exact at u = 1 up to 16.7M cycles: long holds without software (dali, dmx512, lin) |
| stamps (0 at C) | (+1.0k each) | none: F13 is `Edges` on a port |
| filters (0 at C) / netf (F10) | (+0.36k each / +1.0k) | none: `Held t` is the filter |

### 3.4 Channels (bchan, 47.5k)

The core has `Push` / `Pop` of 16-bit words on FIFOs (rings in the data
SRAM). The cost is per channel (~5k), not the ring arithmetic.

| variant | µm² | path |
|---|---|---|
| today, 8 channels, any size | 47.5k | 4.78 |
| 8, power-of-two rings (aligned base, mask) | 43.9k | 4.09 |
| 6, power-of-two | 33.3k | |
| 4, power-of-two | 23.5k | |

Decision: power-of-two rings (the library rounds a depth up; -3.6k, a
shorter path). Channel count: 6 (decided, section 7 d). cursor
(F6), bytes (F7) and thresh (F5) are **not built**: a retransmit keeps
its frame in a table (Store / Idx), bytes are packed by the host driver
(decided, section 7 c), a room threshold is a thread's poll of the level.

### 3.5 Host interface (host_spi 4.4k, data1p 6.0k, glue)

Load (program, data, rings, CRC polys, cond entries, nets, **the coder
bank and each port's coder word**), params / results / vars by page word,
push / pop, status, start / stop. Kept: hsnap (R5: untorn reads; built in
W3b, token `hsnap` of C / R5, ~0 measured at R5: 17 flops), the 1P yield
(F3, built in W3b), odr (R6': od oe from the next state; built in W3c, tport 6, +0.69k
measured at R5), the chip ID. Glue (pin mux, clock nets, pin drivers, sync) ~19.9k.

### 3.6 Budget

| design | µm² (pkg_area) | from |
|---|---|---|
| C today | 332.8k | measured |
| + coder bank on 6 ports, manch off | 353.2k (+21.4k; C with the new rsy rule 331.7k) | measured (r5-coder, package R5) |
| + lend / F17, Seg follow, cascade, hsnap, odr | +~4.8k | r4-intC measurements + est.; W3b measured yield + cascade + hsnap together +1.2k at R5 (338.1k -> 339.3k on dsl-v4 029a6f6) |
| - OUTC stash | -1.5k | measured |
| bchan 8 -> 6 power-of-two | -14.3k | measured (variant) |
| per-row data flags in the bank | -1.2k | est. (r5-coder) |
| **r5 target** | **~345k** (F8 included) | |
| F8 on 6 ports (decided b) | +4.3k | r4-intC x 6 |
| (option) X-stage decode | -5.2k (path 7.73) | measured |

## 4. Held items and removals, decided

| item | decision | why |
|---|---|---|
| F11 clock-out hold / stretch | **No new port hardware.** Our own pauses: `Clock_out.stretch` (per line; None = unbounded, SMBus 35 ms), defined in `Core.Window` and checked by the validator and the e2e comparator. A data change t_hold after our clock edge: the library puts the clock on its own port (pins = ports anyway) and clocks the data port from that pin's net (`Clock_in {hold}`). A target that stretches an open-drain clock: a Wait on the clock's level (these lines are <= 1 MHz). `od_clock` keeps co's open-drain clock without a read-back. | cohold was 1.64k for one port; the composition costs no area and no field |
| F15 copy path | `Seg {level = Follow c}`: a segment whose level is a condition entry's output | copies, uart_proxy, usb_ls's D+ copy, inverted or gated copies (the LUT), all one mux a port; the copy entry was 3.0k |
| F13 timestamps | No cond stamps. Exact edge times: a port in `Edges` timing (stamp mode, every class). Our own times: `Stamp` + `At` | 0 area; timers' `~elapsed` = a stamp port on the pin |
| F17 gated segment | The core's queue rule: an item queued behind a repeating read that ends by `until` starts at that end | one AND term; speculation (USB FS turnaround) is a library function |
| Tier tokens (r4-intC, not merged) | keep yield, cascade, hsnap, odr; retire F2 (the coder bank); generalise netf into `Held`; ahead (F8) generalised to every port (decided b); do not build cursor, bytes, thresh | section 3 |
| Removed hardware | manch (all ports), the code table (RTL and Tport.Code), cond stamps and filters (0 at C; delete the options), OUTC stash + OUTC / CHK (Bisa 6); INC, POP nowait / pair, SAR, TST, ADDC / SUBC / CMPC, SEL, INS, CIN cnt, the pin-low sources (Bisa 9; RDP and EVT stay: the core emits them), bchan 8 -> 6 power-of-two | measured, section 3 |
| fit.md H1 (16-bit time) | stays 16 bits; long anchors are library deadline chains (exact when each step is < 2^15) | a wider T / anchor costs every thread |
| fit.md until_odd | a word ended by `until` deposits its bits so far; the count: open (a port flag field) | core.ml "open" |
| fit.md od_fall | the port spec is the spec: the release is at the port's event; the library places it | single source |
| fit.md flag_stable_start | library: Stamp, then the drive At t and the deadline from t | no hardware |
| Proto.Barrel.stamps | gone with the old compiler | |
| Pause-tolerant comparison | e2e: for a Clock_out pin, data compared at the clock's sample edges, intervals by `Window.interval` (may only stretch, within `stretch`), worst stretch reported | owner-approved, one definition |
| fuzz.md rulings (F4, F6/F8, G5) | F4 in core.ml (On acts at once); F6/F8 (rest at end, fail; a skip releases tx) and G5 (mux past list) become library functions' definitions | the core has no rest / skip / mux constructs |

## 5. Prototype: measured

All runs on the RTL (bchip in Cyclesim, the image over SPI), the old
benches unchanged. "old ref" = today's interpreter as the closed-loop
reference; "core ref" = Core_interp (E2E_REF=core). The core image is
compile/core's (E2E_CORE=1); "today" is jsc's.

| bench | core stmts | core words / slots | today words / slots | C, core image, old ref | C, core ref | today at C |
|---|---|---|---|---|---|---|
| uart tx / rx (uart, uart_duplex, uart_after_framing, stop_bit) | 8 / 15 | 19 / 1, 25 / 1 | 17 / 1, 28 / 1 | PASS | PASS (load-time Config, r5-fix) | PASS |
| spi target (spi_write, spi_read, spi_pair, tt_spi) | 30 | 54 / 1 | 40 / 1 | PASS (spi_pair: C overrun, as today) | PASS | PASS |
| i2c node (i2c, i2c_register_arbitration, arb_rw, i2c_pair) | 168 | 448 / 2 | 325 / >8 | i2c, i2c_register_arbitration, arb_rw PASS (all sides; today FAIL); i2c_pair FAIL as today (two nodes on one pin pair) | PASS (same) | FAIL |
| usb_ls device | 441 | 913 / >8 | 972-1167 / >8 | SKIP at C (8 slot entries > 7: the software NRZI / destuffing loop); default: SETUP, data, ACK timing match, then D- fresh level on the old code table path | | SKIP |
| Manchester tx / rx (coder bank, R5) | | 8 / 1, 10 / 1 | 7 / 1, 11 / 2 | PASS / PASS at R5 | PASS / PASS | PASS at C; SKIP at R5 (no manch) |
| NRZI tx / rx (coder bank, R5) | | 10 / 1, 11 / 1 | 35 / 1, 38 / 8 | PASS / PASS at R5 | PASS / PASS | tx PASS, rx SKIP (8 > 7 entries) |

Other measurements:
- Port_spec vs the tport RTL (Cyclesim, every output each cycle, random
  legal commands): 200 seeds x 3000 cycles PASS at the default features,
  with hs, and with the coder on (R5 features, random banks, raw words);
  the old rsy rule as a mutant is caught. Cond_spec vs cond RTL: 300 / 300.
- Coder bank: 231 port runs over 15 packed banks, 6 ports, 0 failures, 4
  mutants caught; 10BASE-T on tport 4 (rsy rule): 0 payload errors at
  ±3% skew and ±0.5 cycle jitter, 1500-byte frames; tport proof PASS at
  default and R5 (coder off in the props: W2/W3).
- Area: R5 (C + coder on 6 ports, manch / code off) **353.2k** vs C
  331.7k (+21.4k: ports +3.25-3.37k each, bank + glue 1.5k); path 9.90
  ns (bank latch to port), ports 6.6 ns.
- W3 (tport 5, Bisa 7, Bhost 12; the chip is R5): the tport proofs PASS
  with the coder on (default props, R5's tport / lead / uio / uo), the
  bank a free input held constant, the coder's state and its "all bits
  taken" (dn) tied to the ghost's (Linecoder.Step in both). Port_spec vs
  RTL: random streams at default / hs / coder / lanes and at the props'
  features (until 1 config in 3, Follow segments, es + rsy). e2e at R5
  (core image; old and core refs): no PASS -> FAIL vs W2 (spi_pair FAIL
  -> PASS, mskip SKIP -> PASS, i2c_pair FAIL -> SKIP at 8 slot entries;
  the manch boards were SKIP at R5 before). Area (hw/pkg_area.sh R5):
  **345.2k** vs 336.8k at the base (+8.4k: F8's result register and the
  until n on every port, until / Follow; manch, the code table,
  stuff / psel / hs1, car / vend out); path 9.21 ns (9.41). Open: Follow
  is refused by the compiler until the image places an entry on net 3; a
  repeating coded TX word does not rotate after all its bits are taken.
- i2c's controller by the F11 decision (SCL on its own port, SDA `Clock_in`
  on SCL's net with the hold, a stretching target as a Wait on SCL, our
  falls and START At-timed from SCL's rise): PASS at C and default with
  both references. Cost: SCL's pin takes a port (it was a clock-out pin),
  4 cond entries.
- Core interpreter vs the old interpreter (dual bench, same stimulus):
  uart, spi_write, spi_read, stop_bit, tt_demo traces PASS; the benches'
  own timing checks differ by design (1 cycle pin latency, zero-time
  statements, no thread-side FIFO underrun).

First causes found on the way (each fixed or ruled in core.ml):
hunt pattern order (wire order; the compiler reverses), CRC form (the
barrel op's), the coder's fresh level (the line's idle), a register
allocation bug (Sethi-Ullman on page vars), On acts at once (fuzz.md F4).
W7d (usb_ls at R5, 4 slots: the check passed, the RTL overran dm at
cycle 2423): the schedule check (core_time) dropped a port's items at
an Abort with no obligation, so a repeating read left running after the
token's last Get deposited twice before the PABORT landed (22 cycles
late at 4..7 slots). Now an Abort carries the overrun obligation of the
oldest untaken result (as a Get does), and an On handler's root keeps a
running repeating read (a deposit at the event, untaken) instead of
assuming the handler aborts first. Residual, stated in core_time: an
external event is taken at lnow, which for these obligations is the
best case; a read racing an external end (usb's EOP on a cond) has an
unbounded window the check cannot see, so the library stops the read at
a port-timed point (usb_ls: Abort after the token's last bit) and
`until` (W3) is the sound form. Second hole, same board: an At from a
Stamp (SETT) was never checked (SETT forgot T); core_time now follows
TIME and its constants (registers, page spills) so the At's 5-cycle
rule is checked and a deadline from one resumes at it (i2c node: 2 -> 4
slots, its START stamp after the first word's Put; usb_ls 4). Also: a
coded line's Released segment
has the level High (DRV 3), so a word after it starts from the line's
idle as one from idle does; Core_interp's host push splits a wide value
into its 16-bit words as the RTL host does.
Open: the hunt prefill on a
dout line (W3: prefill with the idle cell), lend (`until` on a cond) in
the RTL (W3), raw words from OUT (Bisa bump, W3).

Gate of r5-arch (c8e2420) vs dsl-v4 d1560bb: build, hw / xcheck / compile /
dsl tests, make formal (6/6) and make prove (55/55 proved) green. make rev
e2e at C: 93 PASS / 55 FAIL / 38 SKIP / 1 CRASH (base 87 / 58 / 34 / 7), no
PASS -> FAIL; gains long_timer, modbus, tnrzi, 4 fuzz CRASH -> SKIP. At R5
(old programs, no baseline) 89 PASS: vs C, 4 PASS -> SKIP, all manch users
the R5 mux refuses (m_tx / m_rx PASS on the core at R5; dali_monitor, mskip
port in W7c / W7d).

## 6. Migration plan

Each item is one agent's branch off dsl-v4 (after r5-arch merges), with
its gate. "Deletes" is what the item removes when it lands. The old DSL,
interpreter and compiler stay until W10.

| # | item | depends | size | delivers | deletes |
|---|---|---|---|---|---|
| W1 | **core + reference** (dsl/core) | - | M | core.ml v1 final (open items: until count, lanes in Port_spec), Core_interp as `Interp` for every bench and as `Core_interp.Make (D)` (r4-cert2's Interp.Make pattern: D hooks only at blocking statements, so the validator reuses it), E2E_REF=core the default where the board is ported; **Port_spec and r4-cert2's hw/src/tport_contract.ml become one module** (tport_contract's durations / event times are Port_spec's timer; issue_rule.ml stays the issue model) | dsl/core/port_spec.ml as a second file |
| W2 | **port and cond specs as the proofs' ghosts** | W1 | L | tport_props and cond_props instantiate the port contract (Port_spec = tport_contract) / Cond_spec over Signal; SBY at C and R5; the ghosts' own cycle machines go (r4-cert2's remaining second definition) | tport_props' ghost (710 lines), cond_props' ghost |
| W3 | **coder bank RTL + proofs + Tport bump** (r5-coder continued) | W2 | L | the coder ghost (r5-coder's list), lend (`until` on a cond net) + F17, Seg follow (F15), F8 if (b) A, raw words from OUT (Bisa bump), hunt prefill with the idle cell, per-row data flags in the bank; e2e rerun of rsy users (can, dali, usb pd); package R5 becomes the chip | manch, the code table (x2..x5, Tport.Code), their props cases |
| W4 | **bchan 6 power-of-two + ISA trim** | - | M | bchan_var into bchan (proved: bchan_props), OUTC / INC / CHK / RDP / EVT / pair ops out of bisa, bdecode, barrel, formal-isa | the OUTC stash, decode cases |
| W5 | **compiler on the core** (compile/core) | W1 | L | lowering 1:1 + register allocation + schedule check (Barrel_model.issue) + image (Barrel_image kept), shared subroutines, the window obligations as certificate lines | barrel_lower.ml (8.9k lines), barrel_time, barrel_outline, Proto's Barrel checker, barrel_model.ml (3.1k) |
| W6 | **validator on the core** (verif/cert) | W5, W2 | L | the IR side is Core_interp's thread rules symbolically, ports and conds are the port contract / Cond_spec over Smt_comb; obligations are Window membership; times as stamp + constants (no max chains: cv's 10-75 s became ~20 min with them); Push / Pop block both sides with pkg.ml's FIFO depth, host times adversarial; op facts and Barrel_model's pipe figures from Bisa_step / issue_rule only | certify.md's per-construct cases, its port model |
| W7a-e | **library + boards per family** (dsl/core/lib + boards) | W1, W5 | M each, parallel | (a) async serial: uart, lin, dmx512, modbus, midi, sbus, sdi12; (b) clocked: spi, qspi, jtag, swd, mdio, sd, i2s, biss / ssi; (c) open drain: i2c, smbus, onewire, cec, dali, ps2; (d) coded: manchester, eth10, usb_ls / fs, can / can_fd, hdlc, dshot / ws2812 / nec / sirc; (e) timed / misc: timers, copies, pulses (sent, wiegand, ir), tt demo. Each board passes its bench on Core_interp and the RTL | the family's Proto constructs (section 2 list) as their last user goes |
| W8 | **e2e + harness** | W1 | M | reference = Core_interp; the stretch comparison (Window.interval) for Clock_out pins; a host driver library (byte packing, owner c); the per-test caps | Trace's interval tolerances as semantics |
| W9 | **held-out sets 1-4** on the core (acceptance) | W7 | M | heldout-*.md rerun: expressible / fits / e2e per protocol | - |
| W10 | **retirement** (done at W10c: 2a9cbf0, 007efaa; docs/old-dsl-removal.md) | all boards pass | S | delete dsl/src (proto, ir, ir_eval, cond_net, barrel_model, limits, trace's old parts), dsl/interp, compile/barrel_lower etc., the docs' old sections (proto.mli, lang-ext studies stay as history) | ~25k lines |

Order: W1 and W4 now; W2, W5, W8 after W1; W3 after W2; W6 after W5;
W7a-e in parallel once W5 compiles uart; W9 then W10. W3 and W4 land the
new package (R5 + bchan 6) with one area/route run (make pnr).

## 7. Owner decisions (decided 2026-12-30)

All five accepted as recommended:

| | decision | numbers |
|---|---|---|
| a | build the ~341k design; route once after W3 + W4 (make pnr) | R5 353.2k measured, -14.3k bchan, -1.5k OUTC stash, -1.2k bank flags, +4.8k kept / added features |
| b | F8: a result register apart from the queue, on all 6 ports (the port holds 2 items and 1 result, uncoupled) | +0.72k a port (r4-intC), ~+4.3k: ~345k |
| c | channels carry 16-bit words; bytes are packed by a host driver library; no `bytes` hardware | saves r4-intC's +6.5k |
| d | 6 channels, power-of-two rings (aligned base, mask) | 33.3k vs 47.5k |
| e | the rsy rule (an edge in the read's own cycle re-times it) on every package | CAN / DALI / USB PD rerun in W3 |

Levers held for routing, measured: X-stage decode -5.2k (path 7.73
ns), 4 channels -10k, shared prescalers -6.4k (inexact).

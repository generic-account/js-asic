# Held-out probe, set 4 (16 protocols, 2026-12-29)

The list was proposed on 2026-12-28 and approved by the owner on 2026-12-29. It was kept outside the repository. At the probe its SHA-256 still matched the recorded value: `a69c5f356bb66abf384bead05f930111fe8277417244cb73b546f013a948cbe6`.

**Base.** dsl-v4 at d640727 (r4-noflags), package C (`CHIP_PKG=C`: 4 threads, 6 ports, any-pin mux, 2 `~on` entries, 1P data SRAM), issue variant C. r4-intC (the Tier 1+2 hardware merged into C, with C as the default) had **not landed** when the probe finished. So the barrel and e2e columns are for today's package C, and they should be rerun once it lands (`probe/e2e_all.sh`).

**Method.** This follows set 3 (heldout-method.md). Four agents probed four protocols each. They wrote each protocol from its standard and cited the source for every timing. They changed no language, compiler, checker, interpreter, hardware or e2e file.

The files are in `heldout-4-src/`: NAME.ml, NAME_test.ml and results_NAME.md, plus `_wa` variants where only a second form reaches the chip.

The probe tooling in `heldout-4-src/probe/`:
- `mk.sh` builds three executables per protocol: i/ (the interpreter bench, plus `-jsc` for the barrel-a report and the package's image build), c/ (the bench under the barrel checker) and e/ (the bench on the RTL).
- `e2e_all.sh` runs every e2e at package C in parallel on one GCE VM, with the per-bench cycle caps in `e2e_caps.txt`.

**Spec caveats.** Most values were written from memory, without the standard at hand:
- No official spec exists for SIRC or CPPM.
- IEC 62026-2 (AS-i), the X10 numbers, IrPHY 1.4, the PECI framing, and all of ISO 7816-3, DP AUX, LTC, POCSAG, LocoNet and MS/TP are from memory.
- The HX711 values come from its data sheet. HDQ comes from TI SLUA408A Table 1, except the R/W bit value. The PECI timings come from Microchip DS00002372A Table 3-1.

Each source header and results file says which.

## Summary

- **Interpreter:** all 16 benches pass, as do the 3 `_wa` variants.
- **Expressible (dsl-v4):**
  - As-is: 3 (HX711, HDQ, the IrDA receiver).
  - Workaround: 13.
  - In part not expressible on any target without a new construct: 4 (PECI's variable-rate pulse alphabet, AS-i's signed pulses, LTC's speed-following biphase decode, SIRC's carrier). Each has a workaround in the interpreter.
- **Barrel checker:** 10 pass. 9 are refused, counting the 3 `_wa` variants: PECI, the POCSAG decoder, ISO 7816, AS-i (both forms), X10 (both forms), HDQ (direct form) and BACnet at 2 slots. Most refusals are anchors over 2^15 cycles, or the next item being late across the steps between transfers.
- **Package-C image:** 15 boards fit; 4 are refused (asi, asi_wa, x10, hdq), plus CPPM at 8 servos (8 outputs, 6 ports). Two of the 15, x10_wa and the POCSAG decoder, fit only because the image builder counts slots differently from jsc (gap C2). The 6-servo CPPM fits.
- **Speed vs standard on barrel:** 11 reach 100% (SIRC, HART, DP AUX, LTC, LocoNet, BACnet at 4 slots, IrDA, CPPM at 6 servos, HX711, PSX, HDQ as `hdq_wa`); POCSAG only on its transmitter. PECI has none (refused at every bit time; the interpreter reaches 14% of 2 MHz). The POCSAG decoder, ISO 7816, AS-i and X10 are refused (ISO 7816 still passes e2e). BACnet's 100% needs 4 slots; at the checker's 2 it is 73%.
- **RTL e2e at package C** (d640727 + the probe, one GCE run, `probe/e2e_all.sh`): full PASS for 3 (ISO 7816 both conventions, HDQ as `hdq_wa`, the POCSAG transmitter). Partial for 3: the IrDA receiver PASSes while its TX fails, HX711 case 1 PASSes while case 2 fails, and SIRC shows no pin difference up to the 10.3M-cycle cap. FAIL for 9 (HART, DP AUX, LTC, LocoNet, BACnet, PECI, CPPM, PSX, x10_wa). SKIP for 4 (AS-i both forms, X10, HDQ direct), plus the cells and anchored forms.

## Results

Words are the checker's estimate / the compiled barrel-a count.

| # | protocol | dsl-v4 | interp | checker engine / barrel | image C | slots | words | barrel speed vs standard | e2e (RTL, C) |
|---|---|---|---|---|---|---|---|---|---|
| 1 | Sony SIRC + 40 kHz | workaround (carrier as constant NRZ cells; 45 ms by padding each frame to 75 T, because anchors stop at 32,704 cycles); `Coding.cells` form interp only | pass (12/15/20-bit frames, carrier 1500/500 cycles, frames exactly 2,700,000 apart) | pass / pass | fits (215) | 1+1 | tx 189/108, rx 167/100 | 100% | to the cap: no pin difference over 10.3M cycles, 4 of 5 codes (the 5th after the cut); cells form SKIP |
| 2 | HART / Bell 202 FSK | workaround (FSK as NRZ half periods; 8O1 framing by hand); `Coding.cells` form interp only | pass (loopback; ideal source at ×0.99/1.00/1.01) | pass / pass | fits (321) | 1+1+1 | tx 774/282, demod 16/10, rx 38/18 | 1200.96 baud (+0.08%, whole cells per bit), tones within ±1%, phase-continuous | FAIL ×4 (uio0: first change 617k cycles in, want driven low from 0); cells form SKIP |
| 3 | ISO 7816-3 T=0 reader | workaround (session in one transaction, no `drive ~keep`; error signal read by `wait ~timeout`; no WT bound on the chip; inverse convention by complement + MSB-first) | pass (direct and inverse convention; anchored form too) | pass / **refused** (a receive's first item 32 cycles late) | fits (402), but jsc says >8 slots | >8 (jsc), 2 (image) | -/380 | etu exactly 5952 cycles = 372 clocks of 3.75 MHz; refused on barrel | **PASS** ×2 (direct, inverse; 3.4M and 1.6M cycles, 430k pin changes) although the checker refuses it; anchored form SKIP |
| 4 | DisplayPort AUX source | workaround (Manchester cells as an NRZ half-UI line plus a nibble table; sync end found by timing the high phases; data popped into an array and sent as one frame) | pass (native read, I2C write/read with MOT, DEFER, 400 µs timeout; sink UI 0.45-0.6 µs) | pass / pass | fits (301) | 1 | 862/271 | 100% | FAIL (reply byte 0xff, want 0x00: the receive starts past the first bit's middle) |
| 5 | SMPTE LTC reader (+ generator) | workaround (edge-to-edge decode with `wait ~elapsed`; `biphase_mark` cannot follow speed; generator as NRZI half-bit cells) | pass (0.1×-10×, ramps, reverse) | pass / pass | fits (read 197; loop 438) | 1 / 1+1 | reader 503/197, gen 468/232 | 0.1×-10× | FAIL ×2 (bit length 0x8a4 = 2212 read, want 2500: `~elapsed`) |
| 6 | POCSAG 512/1200 | workaround (32-bit sync as a 16-bit hunt + 16-bit expect; BCH syndrome and 1-bit correction in steps; 2 batches a frame) | pass | pass / decoder **refused** (first item 63/2959 cycles late) | tx fits (649); rx "fits" although jsc needs >8 slots | tx 1, rx >8 | tx -/634, rx -/261 | tx 100%; decoder none | tx **PASS** (264k cycles); decoder not built (refused) |
| 7 | LocoNet | workaround (2 processes on one open-drain pin; CSMA by pop + `wait stable`; variable length as 7 in-frame streams) | pass | pass / pass | fits (338) | 1+1 | rx 373/183, tx 151/94 | 100% | FAIL ×2 (first start bit 12,499 cycles late: `stable ~for_:(cycles_of r)`) |
| 8 | BACnet MS/TP master | workaround (windows as silence timers on `machine ~on`; length as 9 in-frame streams) | pass | pass / refused at 2 slots (fits at 56.4 kbit/s) | fits (757, 4 slots) | 2 (checker) / 4 (jsc) | -/724 | 100% at 4 slots; 73% by the checker | FAIL (DE 123 cycles late; in the spec window) |
| 9 | IrDA SIR 115.2k | RX as-is; TX workaround on barrel (no invert bit: symbols written at wire level; n characters in one counted frame) | pass (521-cycle bit, 98-cycle pulse; reads 85-134-cycle pulses at ±0.87%) | pass / pass | fits (50) | 1+1 | tx 31/24, rx 34/14 | 100% | RX **PASS**; TX ×3 FAIL (first edge 3654 cycles late) |
| 10 | Intel PECI originator | workaround (4 NRZ quarter bits a bit on a run-time `period` line; a table; bit-wise client reads; software CRC-8; an external inverting shifter for the wired-OR bus) | pass (client-stretched MTN, AW FCS good/bad) | pass / **refused** at every quarter of 52-1000 cycles | fits (547), but jsc says >8 slots | >8 | -/540 | none on barrel (interp: tBIT 3.47 µs, 14% of 2 MHz) | FAIL ×5 (no bus edges after the first; jsc >8 slots) |
| 11 | CPPM decoder + servo PWM | decoder as-is; generator workaround (run-time widths padded by run costs; 20 ms by a `stable`) | pass (8 servos; 6 under the checker) | pass / pass at 6 servos | 6 servos fit (222); **8 refused** (6 ports) | 1+1 | dec 315/84, gen6 244/118 | exact (period 1,200,000) | FAIL (6 servos: the 3rd output rises 105 cycles late; decoded frames pending at the 2.6M cut) |
| 12 | HX711 | as-is | pass | pass / pass | fits (59) | 1 | 74/51 | 100% (at 1 µs SCK; at 0.2 µs the checker wants 2 slots) | case 1 **PASS**; case 2 FAIL (power-down 5729 cycles late: stop during a wait) |
| 13 | PlayStation pad host | workaround (/SEL rest level only); mode 3 LSB-first, /ACK timeout and variable length as-is | pass | pass / pass | fits (81) | 1 | 155/69 | 100% | FAIL ×2 (/SEL never returns high) |
| 14 | AS-Interface slave | interp only (2-pin lanes, software APM check); `asi_wa` (4 open-drain lanes on uio0-3) too slow | pass (both) | pass / **refused** (lanes not the chip's 4-pin group); wa: answer 3241 cycles late | **refused** (both) | - | - | none | SKIP (both forms: lanes) |
| 15 | X10 transmitter | as-is plus a 1-cycle hold before each anchored burst; `x10_wa` (an anchor chain of `hold ~from`) | pass (60 Hz, 3-phase) | pass / **refused** (anchor > 32,704); wa: jsc >8 slots | x10 refused; x10_wa "fits" (208, 1 slot) | >8 (jsc) | -/201 | none on barrel | x10 SKIP (anchor); x10_wa FAIL (uo0 underrun at 9115) |
| 16 | TI HDQ host | as-is (pulse alphabet with the break as `~others`; answer as an anchored window); `hdq_wa` (wait with timeout, bit 0 by hand) | pass (both) | pass / hdq **refused** (anchors only on period lines; window 112,800 > 2^15); wa: pass | hdq refused; hdq_wa fits (269) | 1 | wa 357/245 | 100% (wa) | hdq SKIP (anchor on pulses); hdq_wa **PASS** ×2 |

## RTL e2e at package C

One GCE run (c2d-standard-32, 21 min, $0.28) of `probe/e2e_all.sh` at `CHIP_PKG=C` on r4-heldout4 cd3ef47, which is dsl-v4 d640727 plus the probe files. r4-intC had not landed, so this is today's package C; rerun after it lands. The per-bench cycle caps are in `probe/e2e_caps.txt`.

| result | protocols |
|---|---|
| PASS | ISO 7816 (direct and inverse convention); hdq_wa (read and no-device); POCSAG transmitter; IrDA receiver case |
| partial | HX711 (reads PASS, power-down FAIL); SIRC (no pin difference up to the cap: 4 of 5 codes popped, the 5th after the cut) |
| FAIL | HART, DP AUX, LTC, LocoNet, BACnet, PECI, CPPM (6 servos), PSX, x10_wa, IrDA transmitter |
| SKIP (image refused) | AS-i, asi_wa, X10, HDQ; the `Coding.cells` forms of SIRC and HART; ISO 7816's anchored form |

First failures and their causes (gap C3 unless noted):
- **Rest and first levels.** PSX's /SEL never returns high after `fail`. HART's FSK output first changes 617k cycles in, where the reference drives it from cycle 0. The IrDA transmitter's first edge is 3654 cycles late in all three TX boards. All three look like a line's rest level not being applied at a transaction's start or end. Only PSX is diagnosed; HART and IrDA are tentative.
- **Run costs before a hold (C3, H1, F4).** DP AUX reads its reply inverted. BACnet's DE is 123 cycles late. CPPM's third servo is 105 cycles late.
- **Timers.**
  - LTC: `~elapsed` reads 2212 for a 2500-cycle bit.
  - LocoNet: the run-time `stable` starts 12,499 cycles late.
  - HX711: a host stop is deferred during a `wait`.
  - x10_wa: the port underruns inside a long `reserved`.
- **PECI:** jsc needs more than 8 slots, but the image is built at fewer (C2), and the bus stops after its first edges.
- **ISO 7816 passes on the RTL although the barrel checker refuses it** (its receive is "32 cycles late"). The checker is conservative here, which is the other side of C2.

## Gaps by layer, most widespread first

Each gap is tagged with its layer: language, compiler, checker, hardware capacity or hardware feature. "Bug" marks a defect rather than a missing construct.

### Compiler

- **C1. The next transfer's first item is not queued ahead across the steps between transfers** (set 3 gap 1, still open). Affects 7:
  - IrDA: a character per frame needs >8 slots;
  - PECI: frames that continue a grid are refused at every bit time;
  - the POCSAG decoder: refused;
  - ISO 7816: a receive 32 cycles late;
  - LocoNet: per-byte receives;
  - BACnet: costs 2 slots;
  - DP AUX: a send per byte is 27 cycles late inside a 15-cycle half cell.

  This is still the most widespread gap. Smallest fix, as in set 3: issue the next transfer's first port item before the steps between, and let `hold` absorb them.
- **C2. Slot counts disagree between the checker, jsc and the image builder** (set 3 gap 2). Affects 5:
  - ISO 7816, the POCSAG decoder, PECI and x10_wa: the image builder says "fits, slots used 1-2" while jsc's program check needs >8 (a bug: one of them is wrong);
  - BACnet: the checker refuses at 2 slots, the compiler fits at 4;
  - x10_wa also: the junction check counts `hold ~from` time as 0.

  Fix: one slot model, from the compiler's count.
- **C3. RTL ≠ interpreter on programs both checkers accept** (bugs; set 3 gap 3). Affects 6:
  - PSX: the rest level of an idle-high line's tx is not applied at `fail` or at a transaction's end, so /SEL stays low;
  - LTC: `~elapsed` leaves out the run between two waits (bit length 2212 against 2500);
  - LocoNet: a `stable ~for_:(cycles_of r)` starts 12,499 cycles late (counted from arming, not reset);
  - HX711: a host stop during a pin `wait` is deferred until the next conversion is read;
  - x10_wa: the port underruns inside a long constant `reserved` on a Manchester line;
  - BACnet and DP AUX: a `hold` after a dispatch run costs more on the barrel, so DE is 123 cycles late (BACnet) and the reply receive starts past its first bit's middle (DP AUX: every bit inverted).

  The last two are the target-dependent run cost of set 3 gap 9; anchors would fix them if they reached far enough (H1) and could be placed on edges (F4).
- **C4. `Coding.cells` / `biphase_mark` have no barrel lowering.** Affects 3: the direct SIRC and HART forms, and the LTC generator. The port has no cell table (asks 4 and 8). A software lowering (a table and NRZ cells, as the workarounds do by hand) would cover the slow ones.
- **C5. `~mark` / `~at` are not lowered on `Timing.pulses` lines** (HDQ).
- **C6. Minor:**
  - a `loop` with an 8-bit count before a transfer is refused (PECI);
  - `has_data` combines only with `|:` in a watched condition (LocoNet's CSMA; set 3 gap 20).

### Checker

- **K1. A construct that is not lowered raises when the process is declared, so the whole module aborts.** Affects 4: SIRC, HART, LTC and POCSAG. One refused board hides the verdicts of the others on the same module. Fix: refuse per program, at check time.
- **K2. The words estimate is 2.0-2.6× the compiled count** (LTC, BACnet; set 3 gap 6 still).
- The slot disagreement (C2) is shared with the compiler.

### Hardware capacity

- **H1. Anchors are 16 bits: at most 32,704 cycles (545 µs).** Affects 6:
  - SIRC: the 45 ms period;
  - ISO 7816: 12 etu, the 40,000-clock answer window and WT;
  - CPPM: the 20 ms frame;
  - HDQ: the 112,800-cycle response window;
  - X10: the 2.78/5.56 ms phase bursts;
  - BACnet: every MS/TP window, 15-500 ms.

  This limit is not documented in proto.mli's Anchors section. Workarounds: grid padding, `stable` timers and hold chains. Each of these adds slots (x10_wa) or target-dependent cost (C3). Smallest fix: the compiler lowers a long anchor as a hold to within 2^15 and then the anchor. Otherwise, wider anchor counters.
- **H2. Ports:** CPPM's 8 servo outputs need 8 port pins; package C has 6.
- **H3. Condition entries:** ISO 7816's WT (9600 etu, 57.1M cycles) as a `stable` needs about 56 chained entries; 4 exist.
- **H4. SRAM words:**
  - BACnet with 3 watch copies needs 1095 words;
  - POCSAG with 4 batches a frame needs 1254 words.
- **H5. Software line decoding is too slow on the barrel** (AS-i: the Manchester and alternation check answers 3241 cycles late against about 800 available).

### Hardware feature

- **F1. No invert bit in the port** (IrDA: `line ~inverted` on a pulses line). A compile-time inversion of constant-level symbols would do, so this is a compiler fix too.
- **F2. `peek` has no barrel lowering** (PECI).
- **F3. Lanes exist only on the one 4-pin push-pull group on uio0-3** (AS-i: a signed-pulse pin pair). Fix: a 2-lane mode on any port pair, or an APM port coding.
- **F4. No receive start stamp / edge anchor** (hardware ask 6). Affects 2:
  - DP AUX: the reply's first bit must be placed relative to the sync end's fall, and this is its e2e FAIL;
  - AS-i: a 1.5-2 bit window instead.
- The port cell table (C4) would move SIRC, HART and LTC-generator cells out of software.

### Language

- **L1. Timing offsets are constants only.** Affects 6:
  - `~at` windows and `hold ~from` take constants: PECI's MTN (4 × the measured high), CPPM's run-time servo widths, ISO 7816's extra guard time N, LocoNet's priority window, and X10/AS-i (a transfer after a grid needs a dummy step to start fresh);
  - `stream ~words` takes a constant or one register, not an expression: LocoNet's `cnt - 3`, BACnet's 2-byte length.

  Fix: a run-time offset from an anchor (or a `pulse pin level t` step), and expression lengths.
- **L2. Line alphabets.** Affects 6:
  - no carrier modifier on a pulse-width code (SIRC);
  - `chars` is not allowed on a `Coding.cells` line, and a cells bit must be whole cells (HART: +0.08%);
  - no raw cells on a Manchester line, and the reader cannot take a sync-end violation (DP AUX);
  - cell and biphase codings do not resync or decode edge to edge (LTC; set 3 gap 15);
  - pulse symbols are constant length, so there is no variable or negotiated bit rate (PECI);
  - no signed-pulse (APM) coding (AS-i).
- **L3. Pin levels across transactions.** Affects 2:
  - no `drive ~keep` (ISO 7816's RST/VCC; set 3 gap 16);
  - no `output ~rest:high` (PSX /SEL).
- **L4. Data path.** Affects 3:
  - `~hunt` takes at most 16 bits (POCSAG's 32-bit sync);
  - `crc` gives no syndrome or remainder (POCSAG's BCH);
  - no frame-level repeat (POCSAG batches; set 3 gap 17);
  - table and array reads cost as muxes (PECI: about 255 cycles for a CRC table);
  - no `let%shared` arrays (CPPM).
- **L5. Timeouts inside transfers.** Affects 3:
  - no inter-character timeout in `chars` (BACnet's T_frame_abort);
  - no per-bit timeout in a pulses receive (HDQ's t(CYCD) max);
  - the ISO 7816 error signal cannot be read at 11 etu after a chars send, because a `hold ~from` at the send's end is a Timing_violation.
- **L6. Minor:**
  - no wired-OR (high-wins) pin kind (PECI);
  - `~inverted` also inverts start and stop bits, so it cannot express ISO 7816's inverse convention;
  - a pulses receive cannot start on an edge that a wait already took (HDQ);
  - where a send ends, and the anchor limit, are not documented (HDQ, X10, CPPM);
  - a machine step counts as zero time in the loop rule (POCSAG).

### ISA

None. No protocol needed a new op.

## Compared with sets 1-3

| | set 1 (13) | set 2 (16) | set 3 (16) | set 4 (16) |
|---|---|---|---|---|
| interpreter benches pass | all | all | all | all |
| as-is in the language | (anchors, alphabets, CRC, routines missing: minimal-changes.md) | 4 | 5 | 3 |
| standard speed on barrel | | 12 | 10 (+3 with clock pauses) | 11 (+ POCSAG tx) |
| e2e PASS on the RTL | | (none run) | 1 + 2 partial (before r4-h3fix) | 3 + 3 partial (package C) |
| ISA gaps | 1 (routines: CALL/RET, minimal-changes.md M3) | 0 | 0 | 0 |
| port / hardware-feature gaps | 0 needed (port LUT optional) | several (NRZI/stuffing, carrier, counting) | 2 (pin latency floor, delayed read) | 4 (invert bit, `peek`, lanes on a pin pair / APM, receive start stamp) |
| hardware capacity | | | (pin latency floor counted above) | anchor width (6 protocols), ports (CPPM), cond entries (ISO WT), SRAM (BACnet, POCSAG) |

What repeats from set 3:
- Compiler gap 1 (queue the next item ahead) appeared in 10 set-3 protocols and in 7 here.
- The slot-model disagreement (5 and 5).
- RTL/interpreter divergences the checker does not see (9 there; 6 diagnosed and 3 tentative here, all new cases).
- The words estimate is still about 2× the compiled count.
- Cell codings still do not resync.
- `drive ~keep` and frame repeat are still missing.

What is new in set 4:
- **The 16-bit anchor limit.** lang-ext's anchors now lower to the barrel, and 6 protocols hit their 32,704-cycle range: any timing in milliseconds.
- **Run-time timing offsets** (L1).
- **Four hardware-feature gaps.**
- **A checker that aborts the whole module** on a construct that is not lowered (K1).

**Stopping rule (method §5): not met.** The set needs no ISA change, but it is not "only small language tweaks":
- it has 4 hardware-feature gaps (F1-F4; F1 has a compiler workaround);
- a capacity limit that 6 of 16 protocols hit (H1; a compiler lowering through a hold could close it);
- the same compiler gap 1 as sets 2 and 3.

The language gaps are mostly small (L3-L6), but L1 and L2 are constructs, not tweaks.

The smallest steps by yield:
1. **Compiler: long anchors as hold + anchor** (H1, 6 protocols).
2. **Compiler: queue ahead** (C1, 7).
3. **One slot model** (C2, 5).
4. **The e2e divergences in C3**, starting with the rest level (PSX, likely HART and IrDA) and `~elapsed` (LTC), which are reproduced and simple.
5. **Language: run-time anchor offsets and expression stream lengths** (L1).
6. **Hardware, only if wanted:** a receive start stamp (F4, ask 6), and an invert bit, or compile-time symbol inversion (F1).

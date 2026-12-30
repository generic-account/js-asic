# Held-out set 3 on the core (W9, R5)

There are 16 protocols, ported from docs/studies/heldout-3-src (the dsl-v4 forms) to core boards in dsl/core/boards/heldout/ (listed in heldout3.ml `all`). Each core board has the same process and host names as the old one, so the old benches run unchanged on Core_interp. The probe list is probe/list3.txt.

How each column was measured:
- `-core` gives stmts, words, slots and image fit at CHIP_PKG=R5.
- The Core_interp column is the old bench's verdict ("NAME: k failures").
- RTL e2e was run locally only where it takes under 3 min (`E2E_CORE=1`). The other benches are left to W9's GCE run, with the cap from list3.txt.
- The OLD columns are copied from heldout-3.md: dsl-v4 expressibility, checker/barrel words, slots and e2e.

## Results

| # | protocol (board) | category | stmts | words | slots | image R5 | Core_interp | RTL e2e | OLD: dsl-v4 / words / slots / e2e |
|---|---|---|---|---|---|---|---|---|---|
| 1 | SNES (snes_board: host, pad) | as-is | 21, 11 | 36, 19 | 1, 1 checked | fits 76 w, 2 sl | 0 fail | GCE run (3.6M) | as-is / 31+40 / 1+1 / FAIL (RTL reads a bit early) |
| 2 | APA102 (apa102_board) | as-is | 28 | 59 | 1 checked | fits 69 w | 0 fail | GCE run (400k) | as-is (barrel) / 86 / 2 (jsc >8) / SKIP |
| 3 | MIDI running status (midi_board: tx, rx) | as-is | 24, 54 | 57, 121 | 2, 2 checked | fits 191 w, 4 sl | 0 fail | GCE run (600k) | as-is / 87+208 / 1+1 / loopback FAIL |
| 4 | UART RTS/CTS (uart_flow_board: tx, rx) | core gap | 7, 29 | 14, 44 | 1, 1 checked | fits 83 w | **2 fail**: the start bit comes 5 cycles after CTS drops (the bench allows 4) | GCE run (1M) | workaround / 21+73 / 1+1 / FAIL (RTS never deasserts) |
| 5 | PSI5 (psi5_board: 2 sensors, ECU) | lib (`Lib_misc.wait_by`/`at_by`) | 21, 21, 63 | 56, 56, 100 | 1, 1, 2 checked | fits 265 w, 4 sl | 0 fail | **PASS** (112k cycles, 1m48s) | workaround / 111+140 / 1 each / PASS |
| 6 | TM1637 (tm1637_board) | as-is | 205 | 334 | 2 checked | fits 354 w | 0 fail | GCE run (300k) | as-is / 250 / 2 (jsc >8) / FAIL (first CLK 25 late) |
| 7 | I2S TDM-8 masked (tdm_board: rx, tx), P=20 | as-is | 83, 97 | 123, 166 | 1, 1 checked | fits 306 w | 0 fail | **FAIL**: uio0 #48 (cycle 12623) "got no more changes", 0 faults (the RTL stops driving) | barrel workaround / 59+61 / >8 refused / SKIP |
| 7b | I2S TDM fast (tdm_fast_board: rx_all, tx_all) | as-is | 13, 15 | 18, 19 | 1, 1 checked | fits 56 w | 0 fail | **PASS** (11440 cycles) | 17+14 / 1+1 / FAIL |
| 8 | 1-Wire overdrive (onewire_od_board) | as-is | 177 | 275 | 1 checked | fits 290 w | 0 fail | GCE run (300k) | workaround / 196 / 1-2 / FAIL (open-loop artefact) |
| 9 | CRSF (crsf_board) | as-is (the host checks the CRC, as the old did) | 62 | 99 | 1 checked | fits 114 w | 0 fail | GCE run (500k) | workaround / 137 / 1 (2 pins) / FAIL (`frames` pop empty) |
| 10 | Oregon v2.1 (oregon_board: tx, rx) | core gap (compiler: no hunt on multi-cell codes; NRZ cells + software decode instead) | 21, 24 | 108, 82 | 1, 1 checked | fits 209 w, 2 sl | 0 fail (about 40 min: 41M cycles) | GCE run (45M) | workaround / 230+310 / 1+1 / inconclusive |
| 11 | S.BUS2 sensor (sbus2_board: 2 sensors) | as-is | 74, 74 | 178, 178 | 4, 4 checked | fits 393 w, 8 sl | 0 fail | GCE run (3.5M) | workaround / 375 / 1 / FAIL (ui0 overrun) |
| 12 | Tamagawa T-format (tamagawa_board) | as-is | 195 | 359 | 4 checked | fits 374 w | 0 fail | **PASS** (25994 cycles, 48 s) | workaround / 373 / 1 / FAIL |
| 13 | EnDat 2.2 at 2 MHz (endat_board) | core gap (Core_interp reset artefact) | 153 | 324 | 8 checked (ENDAT_MIN_HALF=15; 6/8/10/12 UNCHECKED: clock pause in the hunt / word loop) | fits 330 w, 8 sl | **4 fail**, all from the first transaction's reset artefact (below); the round-trip delay is compensated (reads right up to 12 cycles at 2 MHz) | GCE run (1M) | workaround, no delay compensation / 202 / >8 at 2 MHz / SKIP at 2 MHz |
| 14 | STM8 SWIM (swim_board) | as-is | 375 | 858 | 8 checked | fits 865 w, 8 sl | 0 fail (both speeds) | GCE run (4M) | workaround / 1362 / >8 refused / SKIP |
| 15 | USB PD BMC (usb_pd_board) | core gap (compiler: no multi-cell hunt; schedule check) | 138 | 349 | **UNCHECKED**: "an Abort of port 0 lands 5 cycles after its read overruns" on the hunt-deadline → Bad path | fits 373 w, 8 sl | 0 fail (partner ±9 %) | GCE run (2M) | workaround / 1094 refused / >8 / FAIL (CC never driven) |
| 16 | DMX512 + RDM responder (rdm_board) | as-is | 364 | 692 | **UNCHECKED**: state budget at 8 slots (hot pcs 35..44, a counted loop) | fits 738 w, 8 sl | 0 fail | GCE run (2.5M) | workaround / 2127 refused / 1 / FAIL (DUB 35 µs late) |
| 16b | RDM pair (rdm_pair: 2 responders) | HW gap (R5 channels) | 364 ×2 | 552 ×2 | UNCHECKED (state budget) | **REFUSED**: channels 10 > 6 | 0 fail | SKIP (no image) | SKIP (image too big) |

Counts:
- 16 protocols: 11 as-is, 1 lib, 4 core gap, 0 ISA/HW gap. The one HW limit is the rdm pair variant: R5's 6 channels.
- Core_interp: 14 of 16 pass (oregon included). uart_flow fails by 1 cycle of CTS latency; endat fails only from the reset artefact.
- Local e2e: 3 PASS (psi5, tamagawa, i2s fast) and 1 FAIL (i2s masked). The other 12 benches are GCE runs, with the caps in list3.txt.

The "core ... PASS/FAIL" lines compare the board against the old interpreter in lockstep. They are informative only. They fail for tamagawa, endat, swim, tm1637, usb_pd, rdm, apa102, onewire_od and oregon. In every case the cause is different transaction timing: a different turnaround, the clock's first phase, or "params are written while idle" once the old program's transaction ends earlier. None is a bench failure.

## Gaps by layer

### Library
- **Deadlines that are a stamp plus a computed time (psi5's ECU sync period, its slot windows).** Added `Lib_misc.wait_by` and `Lib_misc.at_by`, below.
- **The 1-Wire slot idioms are not in a lib.** onewire_od writes its reset/presence and read/write slots with segments, as onewire.ml does. A: a `Lib_od.slot` helper. B: leave the code per board.
- **Sending the last word of a reply.** A word that is not `last` is an underrun when no item follows it. Tamagawa's RTL e2e flagged one; sbus2 had the same bug. A: `Lib_async.chars ~last` for a list of characters. B: keep it a per-board rule (now in both boards).

### Compiler (compile/core)
- **The port hunts only on codes of one cell per bit.** BMC (`Linecoder.biphase_mark`) and Manchester cannot hunt. usb_pd and oregon therefore read NRZ/NRZI cells, hunt on a 16-cell pattern and decode in software. psi5 is listed in the same gap (Manchester); it passes without hunting.
  - Cost: in usb_pd, 4 extra ops per symbol plus a 32-entry table; in oregon, the doubling check `((w ^ (w>>2)) & 0x2222)`.
  - A: hunt on the cell pattern of a coded word (compile the pattern through the code; the port hunts cells already).
  - B: keep the workaround.
- **The schedule check's state budget.** RDM: the hot states are one counted loop (pcs 35..44, the counters enumerated). Endat: CRC chunk loops, unrolled to fit.
  - A: summarise counted loops (DBNZ with a known bound) instead of enumerating them.
  - B: unroll in the board (what endat does).
- **The schedule check runs very long.**
  - usb_pd without the hunt deadline: >200 s (killed).
  - rdm: >1200 s before it stopped at the state budget.
  - swim: several minutes (finished within 600 s).
  - A: a wall-clock budget that reports "UNCHECKED (time)". B: run the check with `CT_K=8`.
- **usb_pd overrun on the hunt-deadline path.** The check reports the queued read overrunning before Bad's Abort, 5 cycles at 8 slots. The bench never hits it, because the hunt word never completes on that path. A: let a Wait deadline exit that follows a hunting word (no result yet) cancel the queued item's overrun window. B: accept UNCHECKED.
- **`require` bounds do not reach derived registers** (endat `half` → `h`). The check also wants bounds on each If. endat: the DE-low statement had to move after the readback Get. A: propagate intervals through Set from a required param. B: as now.
- **Endat at 3–5 MHz is UNCHECKED** at ENDAT_MIN_HALF 6..12, because the clock pauses in the hunt and word loops. It is checked only at half ≥ 15 (2 MHz). The old checked it at 1 MHz and needed pauses at 2 MHz.

### Core (dsl/core, Core_interp: not changed)
- **Reset levels.** Core outputs are low at cycle 0 and at their idle level from load (cycle 1), and inputs read high at cycles 0..2.
  - Endat: the bench's encoder model latches the clock "fall" at cycle 0. It then counts one extra mode bit (mode seen 3 instead of 7), and the first transaction fails (4 failures). With the encoder resynchronised after reset (a bench-side debug run, not committed), 1 failure is left, from the reset edge in the half-period list.
  - Inputs also need `delay 8` after the first Config (i2s_tdm `wait_reset`).
  - A: pins at their Config idle level from cycle 0 (load before the first cycle). B: benches ignore cycles 0..2.
- **No FIFO-level event.** `Data` means one entry. uart_flow's RTS ("16 queued") and crsf's `has_data reply ~words:n` cannot wait for n entries. crsf answers once one byte is queued; uart_flow counts in software.
  - A: an event `Data_n (chan, n)` / `Room_n`.
  - B: a software counter (one PUSH/POP each plus a compare).
- **CTS latency of 5 cycles** (uart_flow: 2 failures). The path is pin → Level event → Wait wakes → Put → start: one cycle more than the old's 4.
  - A: a coder start gate (`start_on (Level pin)`) so the port itself holds the start bit while CTS is high.
  - B: accept 5 (the spec has no 4-cycle bound; the old bench does).
- **Port rules found by porting.** These are not bugs; they should be in the core.ml comment or a lib note.
  - A Config leaves a len-0 idle item current. So a second Put on a segment pin behind an `At t` item blocks until t. Put the other ports' At items first (tamagawa, sbus2: UNCHECKED → checked at 4 slots).
  - A hunting word's result is the n cells **after** its pattern (usb_pd compared the SOP one word late, and oregon lost its first nibble, until both were fixed).
  - The result of a runtime-length LSB-first word is left-aligned (endat).
  - A runtime Seg length is bounded by its register's width (swim: Ext to 8 bits).
- **A cond's Fired lags the port's deposit** (oregon / psi5 timing notes). It is informative only.

### ISA / hardware
- **rdm_pair: channels 10 > 6** at R5 (two responders × 5 FIFOs). A: 8 channels in R5. B: one responder per chip (as the old also skipped).
- **No candidate-op case blocked a protocol.** WAIT_two_events appears in 3 instances: midi_tx, uart_rx and usb_pd.
- **Words are not a limit at R5 any more.** The largest images are swim at 865 and rdm at 738; the old refused both at >1024.

## ISA evidence (corerep, final builds)

```
ops snes_board snes_host: ADD=5 AND=1 AT=2 BEQI=1 DRV=1 IN=1 JMP=2 LDI=2 OUT=2 PCFG=8 PUSH=1 SETT=4 ST=1 SUB=1 TIME=1 WAIT=2 XOR=1
ops snes_board snes_pad: ADDT=1 BEQI=1 EVT=1 JMP=1 LD=1 ON=1 OUT=1 PABORT=1 PCFG=5 POP=1 ST=1 WAIT=3 XOR=1
ops apa102_board apa102_driver: ADD=1 ADDT=1 AND=2 BEQI=3 BNC=1 BNEI=1 CMP=1 DONE=1 EXT=1 IN=1 JMP=4 LD=9 LDI=7 OR=1 OUT=8 PCFG=4 POP=2 SHR=1 ST=7 SUB=2 WAIT=1
ops midi_board midi_tx: AND=2 BC=2 BEQI=1 BNC=1 BZ=1 CMP=4 EVT=1 IN=5 JMP=5 LD=7 LDI=2 OR=5 OUT=5 PCFG=3 POP=2 SHL=5 ST=5 WAIT_two_events=1
candidates midi_board midi_tx: WAIT_two_events=1
ops midi_board midi_rx: BC=3 BEQI=6 BNEI=5 CMP=5 EXT=3 IN=1 JMP=11 LD=23 LDI=18 OR=5 OUT=1 PCFG=3 PUSH=10 SET=2 SHL=4 ST=21
ops uart_flow_board uart_tx: ADDT=1 AND=1 IN=1 JMP=1 OR=1 OUT=1 PCFG=3 POP=1 SHL=1 ST=1 WAIT=2
ops uart_flow_board uart_rx: ADD=1 AND=2 BNEI=4 DRV=2 EVT=1 EXT=6 IN=2 JMP=5 LDI=1 LDX=1 MOV=1 OUT=2 PABORT=1 PCFG=6 PUSH=4 STX=1 SUB=2 WAIT=1 WAIT_two_events=1
candidates uart_flow_board uart_rx: WAIT_two_events=1
ops psi5_board psi5_sensor#1: ADD=2 ADDT=1 AND=1 AT=1 BC=1 BEQI=1 BNC=1 CMP=2 CRC=2 DRV=1 EVT=1 EXT=3 FAIL=2 JMP=1 LD=9 LDI=3 MOV=1 OR=2 OUT=1 PCFG=5 POP=1 SETT=2 SHL=2 ST=4 SUB=1 TIME=1 WAIT=3 XOR=1
ops psi5_board psi5_sensor#2: (same as #1)
ops psi5_board psi5_ecu: ADD=8 AND=1 AT=1 BC=1 BEQI=1 BLTUI=4 BNC=5 CMP=7 CRC=2 DRV=1 EXT=5 IN=3 JMP=3 LD=5 LDI=6 MOV=1 OR=3 OUT=4 PABORT=1 PCFG=7 PUSH=2 SET=1 SETT=5 SHL=2 ST=4 SUB=5 TIME=6 WAIT_deadline=4 XOR=2
ops tm1637_board tm1637_mcu: ADD=21 ADDT=24 AND=8 AT=19 BEQI=6 BNEI=7 DONE=2 DRV=28 FAIL=5 IN=7 LD=5 LDI=58 OR=2 OUT=60 PCFG=12 POP=1 SETT=19 SHL=1 ST=3 SUB=7 TIME=15 WAIT=24
ops i2s_tdm tdm_rx: ADDT=2 AND=1 BEQI=17 EXT=16 IN=17 JMP=4 LD=16 LDI=3 ON=1 OUT=18 PABORT=1 PCFG=6 PUSH=17 WAIT=2 WAIT_deadline=1 XOR=1
ops i2s_tdm tdm_tx: ADDT=1 BEQI=25 BNEI=1 EXT=25 IN=1 JMP=18 LD=24 LDI=3 MOV=8 ON=1 OUT=32 PABORT=1 PCFG=6 POP=16 PUSH=1 WAIT=3
ops i2s_tdm_fast tdm_rx_all: ADDT=1 DONE=1 IN=1 JMP=1 LDI=1 ON=1 OUT=1 PABORT=1 PCFG=5 PUSH=2 WAIT=3
ops i2s_tdm_fast tdm_tx_all: ADDT=1 BNEI=2 DONE=1 JMP=2 LD=1 OUT=2 PCFG=5 POP=1 SUB=1 WAIT=3
ops onewire_od_board onewire_od_master: ADD=12 ADDT=6 AND=14 AT=3 BEQI=8 BNEI=17 CMP=3 DONE=3 DRV=12 EXT=4 FAIL=9 IN=2 JMP=8 LD=7 LDI=50 OR=2 OUT=42 PCFG=9 POP=2 PUSH=2 RDP=9 SET=3 SETT=9 SHL=2 SHR=6 ST=3 SUB=10 TIME=3 WAIT=15
ops crsf_board crsf_module: ADD=1 ADDT=1 AND=5 BEQI=10 DRV=1 EVT=1 EXT=10 IN=5 JMP=8 LD=7 LDI=6 OR=4 OUT=4 PABORT=2 PCFG=6 POP=1 PUSH=7 SHL=4 ST=11 SUB=3 WAIT=2
ops oregon_board oregon_tx: ADD=1 AND=25 BNEI=1 DONE=1 LD=19 LDI=6 MOV=3 OR=12 OUT=6 PCFG=5 POP=1 SHL=12 SHR=4 ST=8 SUB=1 XOR=3
ops oregon_board oregon_rx: ADD=2 AND=6 BNC=1 BNZ=2 BZ=1 CMP=4 DONE=1 EXT=3 FAIL=1 IN=1 JMP=2 LD=14 LDI=8 OR=5 OUT=2 PABORT=2 PCFG=4 PUSH=4 SHL=5 SHR=3 ST=9 SUB=1 XOR=1
ops sbus2_board sbus2_sensor#1: ADD=12 ADDT=2 AND=7 AT=2 BEQI=5 BNEI=2 BNZ=1 CMP=1 DRV=1 EVT=1 EXT=18 IN=3 JMP=4 LD=15 LDI=12 OR=11 OUT=10 PABORT=2 PAR=3 PCFG=9 POP=1 PUSH=4 SETT=8 SHL=12 SHR=2 ST=6 SUB=8 TIME=1 WAIT=7 WAIT_deadline=2 XOR=6
ops sbus2_board sbus2_sensor#2: (same as #1)
ops tamagawa tamagawa_master: ADD=9 ADDT=17 AND=19 AT=9 BEQI=5 BNEI=21 BZ=1 CMP=6 DONE=1 DRV=3 EXT=37 FAIL=21 IN=17 JMP=5 LD=26 LDI=7 MOV=12 OR=15 OUT=14 PABORT=20 PAR=1 PCFG=9 SET=5 SETT=9 SHL=13 ST=16 TIME=3 WAIT_deadline=17 XOR=21
ops endat endat_master: ADD=8 ADDT=6 AND=14 ANDN=2 AT=4 BC=2 BEQI=7 BNC=7 BNEI=5 BZ=2 CMP=12 CRC=16 DONE=2 DRV=8 EXT=10 FAIL=13 IN=12 JMP=3 LD=26 LDI=35 LDX=14 MOV=7 OR=9 OUT=14 PABORT=2 PCFG=16 SET=1 SETT=6 SHL=9 SHR=12 ST=12 STX=7 SUB=5 TIME=4 WAIT=2 WAIT_deadline=6 XOR=4
ops swim swim_host: ADD=21 ADDT=38 AND=49 AT=10 BEQI=18 BNC=2 BNEI=36 BNZ=5 CALL=23 CMP=8 DBNZ=16 DONE=2 DRV=6 EXT=18 FAIL=10 IN=14 JMP=94 LD=95 LDI=111 OR=12 OUT=51 PABORT=2 PAR=5 PCFG=7 POP=1 PUSH=1 RET=7 SET=1 SETT=10 SHL=30 SHR=19 ST=58 SUB=29 TIME=8 WAIT=7 WAIT_deadline=16 XOR=18
ops usb_pd_board pd_phy: ADD=3 ADDT=4 AND=19 BEQI=9 BNC=2 BNEI=6 BNZ=1 CMP=9 CRC=3 DBNZ=1 DRV=2 EXT=19 IN=3 JMP=17 LD=54 LDI=48 LDX=4 OR=22 OUT=21 PABORT=4 PCFG=6 POP=2 PUSH=8 SET=6 SHL=14 SHR=5 ST=43 SUB=4 WAIT=3 WAIT_deadline=2 WAIT_two_events=1 XOR=4
candidates usb_pd_board pd_phy: WAIT_two_events=1
ops rdm_board rdm_responder: ADD=44 ADDT=4 AND=33 BEQI=34 BNC=5 BNEI=13 BZ=3 CMP=22 DBNZ=1 DRV=8 EXT=44 IN=19 JMP=17 LD=93 LDI=69 LDX=10 MOV=7 OFF=5 ON=1 OR=45 OUT=38 PABORT=5 PCFG=10 POP=4 PUSH=14 SET=14 SHL=36 SHR=6 ST=72 STX=7 SUB=2 WAIT=5 WAIT_deadline=2
ops rdm_pair rdm_responder#1: ADD=22 ADDT=4 AND=29 BEQI=34 BNC=5 BNEI=13 BZ=3 CALL=58 CMP=18 DBNZ=1 DRV=8 EXT=22 IN=6 JMP=17 LD=65 LDI=69 LDX=10 MOV=7 OFF=5 ON=1 OR=19 OUT=12 PABORT=5 PCFG=10 POP=4 PUSH=9 RET=6 SET=8 SHL=10 SHR=6 ST=50 STX=7 SUB=2 WAIT=5 WAIT_deadline=2
ops rdm_pair rdm_responder#2: (same as #1)
```

The tamagawa and sbus2 histograms come from the build just before their last edit, which only sets `last:true` on the final reply word (a word flag, not an op). The swim histogram is from its final build.

Candidate ops:
- **WAIT_two_events**: midi_tx, uart_rx and usb_pd, 1 each (a Wait on two events).
- **No other candidate fires.** CRC is used by psi5 (CRC3), endat (CRC5, 16 ops: unrolled chunks) and usb_pd (the wide CRC32 per byte).

## Library functions added

| function | file | users |
|---|---|---|
| `wait_by ?lead ~s ~rem d evs ~late`: wait for events until a 16-bit time `d`, or go to `late`; the T is a stamp plus a bounded remainder, so the schedule check follows it | dsl/core/lib_misc.ml (section "held-out set 3 (W9)") | psi5 (ECU sync period, slot windows) |
| `at_by ?lead ~s ~rem d`: clamp a 16-bit `At` time into Window.at from a stamp | dsl/core/lib_misc.ml | psi5 |

## Changed outside the boards

- **docs/studies/heldout-3-src.** These are minimal fixes so the old sources build at this tree:
  - the `*_test.ml` files: `open Protointerp` → `open Dut`;
  - psi5.ml, swim.ml, rdm.ml and usb_pd.ml: removed `~engines` (no longer in the DSL).
- **dsl/core/lib_misc.ml**: the appended section above.
- **No compiler, core, ISA or RTL changes.**

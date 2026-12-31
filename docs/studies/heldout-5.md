# Held-out sets 1-4 on the core (W9, R5, 2026-12-31)

The 61 held-out protocols of sets 1-4 (heldout-method.md; the lists stay
outside the repository) were rewritten in the core (docs/arch.md section 2)
from their old-DSL ports, and run on the old benches. This is a rerun of
sets already spent, not a fresh probe: the porters had seen the protocols'
old results (fixed-after-seeing, method section 4), but changed no core,
ISA or RTL.

- **Base**: r5-w9 = dsl-v4 0c083cd + the four set branches (r5-w9-s1..s4)
  + dsl-v4 at the merge (W3c 3d051cc and later). Package **R5** only
  (package C is retired).
- **Where**: core boards in `dsl/core/boards/heldout/` (one list per set,
  `heldoutN.ml`, joined by `heldout_boards.ml` into registry.ml under each
  old process's name). Per-set write-ups, with the per-process table, the
  gaps with A/B fixes, the ops lines and the library additions:
  [set1.md](heldout-5-src/set1.md), [set2.md](heldout-5-src/set2.md),
  [set3.md](heldout-5-src/set3.md), [set4.md](heldout-5-src/set4.md).
- **Tooling**: `heldout-5-src/probe/` — `mk.sh NAME SRC` builds a protocol's
  bench on Core_interp (`dut_core`) with `-core` (corerep.ml: core stmts,
  words, slots, checked or UNCHECKED, the R5 image fit, the ISA op
  histogram) and the same bench on the RTL (`dut_e2e`, E2E_CORE=1, the
  core reference); `run_all.sh [LIST]` runs a list (`list1..4.txt`: NAME
  SRC cap env).
- **Old benches**: sets 1-2's sources (reference only until now) were made
  to build at this tree with minimal fixes (`open Dut`, `let run ()`, no
  `~engines`), listed in each setN.md; a few benches got variants
  (`*_core.ml`) where the core's one-driver-a-pin rule needs each node on
  its own pin. The old-DSL figures below are copied from heldout-2/3/4.md
  and the results files, not rerun.

## Summary

| | set 1 (13) | set 2 (16) | set 3 (16) | set 4 (16) | all (61) |
|---|---|---|---|---|---|
| as-is (core + existing library) | 9 | 6 | 11 | 6 | **32** |
| library function added | 1 | 0 | 1 | 8 | **10** |
| core gap (worked around, or blocks) | 1 | 3 | 4 | 1 | **9** |
| ISA / hardware gap | 2 | 7 | 0 | 1 | **10** |
| core board written | 13 | 15 (USB FS not reached) | 16 | 16 (CPPM's servo generator has none: K1) | 60 |
| Core_interp bench, 0 failures | 13 / 13 | 14 / 15 | 14 / 16 | 15 / 15 (+ CPPM old only) | **56 / 59 run** |
| schedule check: every process checked | 11 | 7 | 14 | 8 | 40 |
| R5 image fits (the bench's board) | 13 (SMBus all-in-one 1057 w: no) | 11 | 15 (rdm_pair: no) | 12 | |
| old: as-is in the old DSL | (none; see minimal-changes.md) | 4 | 5 | 3 | 12 |

So 42 of 61 are written with the core and its library alone (old DSL: 12
as-is of the 48 counted), and no protocol is inexpressible: the 19 gap
cases each have a working core board except USB FS (not reached) and
CPPM's generator. Core_interp failures: DHT22 (1: a run-time interval
across idle, core gap), UART RTS/CTS (2: the start bit 5 cycles after CTS
drops, the old bench allows 4), EnDat (4: a cycle-0 pin-level artefact in
the first transaction).

## Per protocol

Category: as-is / lib / core / HW. Core: stmts / words / slots (c =
checked, U = UNCHECKED: the schedule check could not prove it; the image
runs it at 8). Per process detail is in the setN.md tables. Old figures:
the old DSL's expressibility, words (checker est / compiled or compiled),
slots, e2e as heldout-2/3/4.md report them (sets 1-2: no old e2e).
RTL: the e2e on R5 with the core reference (local runs by the set agents,
and W9's Colab run, section "RTL e2e"); "-" not run.

| set | protocol | cat. | core (main process) | R5 image | Core_interp | RTL (R5, core ref) | old |
|---|---|---|---|---|---|---|---|
| 1 | ARINC 429 | as-is | tx 53 w 1c, rx 54 w 1c | fits | pass | PASS | workaround; 223/80 w; 1 |
| 1 | DCC | as-is | station 71 w 1c, decoder 57 w 2c | fits | pass | pending (Colab) | yes (copy); 80/42; 1 |
| 1 | FlexRay | as-is | tx 107 w 2c, rx 103 w 4c | fits | pass | PASS | workaround (FES not compliant); 82/122; 2 |
| 1 | Joybus | as-is | console 60 w 1c, pad 86 w 2c | fits | pass | PASS | workaround; 75/169; 1 |
| 1 | MIL-STD-1553 | core | RT 446 w 4c, BC 117 2c, BM 29 1c | fits | pass | FAIL (RT misses a sync: a read At a Stamp after a Wait) | workaround; 205/40/20; 1 |
| 1 | PS/2 keyboard + host | as-is | dev 128 w 1c, host 81 w 1c | fits | pass | pending (Colab) | workaround; 68/63; 1 |
| 1 | QSPI DTR | HW (lanes TX) | 257 w U (1 cycle late at 8) | fits | pass | PASS | no as one controller (3 engines) |
| 1 | S/PDIF | lib (odd_bits) | tx 77 w 1c, rx 125 w 2c | fits | pass | FAIL (ui0 at cycle 0: a looped input's level) | workaround; FAIL barrel |
| 1 | S.BUS | as-is | tx 106 w 1c, rx 121 w 2c | fits | pass | pending (Colab) | workaround (copy); 52/106; 1 |
| 1 | UPDI | as-is | programmer 636 w 2c, target 343 w 1c | fits (1000 w) | pass | (GCE: cap 4M) | workaround; 623/543; 1 |
| 1 | SMBus + PEC, ARP | as-is | ctl 371 w U (state budget), dev 122 1c, arp 256 1c | per chip fits; all four 1057 w: no | pass | (GCE: cap 2.6M) | workaround; 443/196/415; 1 |
| 1 | SpaceWire | HW (DS receive) | tx 144 w 4c, rx 148 w 1c (vacuous) | fits (BIT=13) | pass | FAIL (software RX too slow) | workaround; 329/126; 1 |
| 1 | I3C SDR | as-is | 678 w 4c | fits | pass | FAIL (open-loop reference; 0 RTL faults) | workaround; 338; 2 |
| 2 | USB FS | core (tooling) | not written (registry shadow) | - | - | - | fails at 5 cycles/bit |
| 2 | PROFIBUS DP | HW (slot entries) | slave 804 w 8c, master 167 w 4c | slave fits; with master 12 > 8 | pass | pending (Colab) | workaround; 2062/955; 2 |
| 2 | KNX TP1 | HW (channels, SRAM for 2) | 609 w U | one fits; two: 10 ch, 1220 w | pass | (GCE) | workaround; 2482/797; 1 |
| 2 | SDI-12 | as-is | rec 270 w 4c, sensor 412 w 4c | fits | pass | (GCE) | workaround; 506/222, 327/157 |
| 2 | IO-Link COM3 | HW (slot entries, loop) | master 593 w U, device 380 U | master fits; loop 16 > 8 | pass | pending (Colab) | workaround; 1589/619 |
| 2 | RC-5 + 36 kHz | as-is | tx 104 w 1c, rx 126 w 1c | fits | pass | (GCE: 17M) | workaround; 67/51; RX not on the port |
| 2 | PDM mic | HW (stereo: slot entries) | raw 10 w 1c, mono 70 w 4c | mono fits; stereo 8 > 7 | pass | pending (Colab) | workaround; 40; stereo impossible |
| 2 | Quadrature + index | as-is | v1 123 w 1c, lean 77 1c, fast 370 U | fits | pass (1 MHz edges) | (GCE: 1.8M) | yes; 19-166; 0.43-0.88 MHz |
| 2 | Commodore IEC | core (one driver a pin) | ctl 257 w 1c, dev 208 1c | fits (3 chips) | pass | pending (Colab) | yes; 197; 1+1 |
| 2 | HD44780 4-bit | HW (lanes TX) | 461 w U | fits | pass | (GCE: 2M) | yes; 161; 1 |
| 2 | cJTAG OScan1 | HW (per-bit OE, uo read) | 576 w U | fits | pass | pending (Colab) | workaround; 496; 2 |
| 2 | Microwire 93C46 | as-is | 131 w 2c | fits | pass | pending (Colab) | yes; 53; 2 (SK pauses) |
| 2 | MIPI RFFE | HW (pin input delay) | 102 w 8c | fits | pass at 10 MHz (fails at 2+2, 2+3) | pending (Colab) | workaround; 76; 15 MHz |
| 2 | DHT22 | core (run-time interval across idle) | host 126 w 1c, sensor 77 1c | fits | 1 failure | (GCE: 2.1M) | workaround; 71; 1+1 |
| 2 | MDB | as-is | vmc 213 w U, periph 210 U | fits | pass | pending (Colab) | workaround; 162/204 |
| 2 | PT2262 / EV1527 | as-is | enc 102-212 w 1c, decoders U | fits | pass | (GCE: 50M) | workaround; 306 decoder |
| 3 | USB PD BMC | core (no hunt on 2-cell codes) | 349 w U (an overrun on a hunt-deadline path) | fits | pass (partner ±9 %) | (GCE: 2M) | workaround; refused; FAIL |
| 3 | PSI5 | lib (wait_by, at_by) | sensors 56 w 1c, ECU 100 w 2c | fits | pass | PASS | workaround; 63/82; PASS |
| 3 | DMX512 + RDM | as-is | 692 w U (state budget) | fits; pair: 10 ch > 6 | pass | (GCE: 2.5M) | workaround; 957; FAIL |
| 3 | MIDI running status | as-is | tx 57 w 2c, rx 121 w 2c | fits | pass | pending (Colab) | as-is; 40/75; FAIL loopback |
| 3 | APA102 | as-is | 59 w 1c | fits | pass | pending (Colab) | as-is; 42; SKIP (>8) |
| 3 | TM1637 | as-is | 334 w 2c | fits | pass | pending (Colab) | as-is; 146; FAIL |
| 3 | SNES | as-is | 36 + 19 w 1c | fits | pass | (GCE: 3.6M) | as-is; 22/19; FAIL |
| 3 | Oregon v2.1 | core (no hunt on 2-cell codes) | tx 108 w 1c, rx 82 1c | fits | pass | (GCE: 45M) | workaround; 83/147; inconclusive |
| 3 | 1-Wire overdrive | as-is | 275 w 1c | fits | pass | pending (Colab) | workaround; 166; FAIL |
| 3 | S.BUS2 | as-is | 178 w 4c | fits | pass | (GCE: 3.5M) | workaround; 231; FAIL |
| 3 | CRSF | as-is | 99 w 1c | fits | pass | pending (Colab) | workaround; 83 (2 pins); FAIL |
| 3 | Tamagawa T | as-is | 359 w 4c | fits | pass | PASS | workaround; 214; FAIL |
| 3 | EnDat 2.2 | core (cycle-0 levels) | 324 w 8c at 2 MHz | fits | 4 failures (reset artefact) | pending (Colab) | workaround, no delay comp.; 160; SKIP |
| 3 | STM8 SWIM | as-is | 858 w 8c | fits | pass (both speeds) | (GCE: 4M) | workaround; refused (>8) |
| 3 | UART RTS/CTS | core (CTS latency, FIFO level) | tx 14 w 1c, rx 44 1c | fits | 2 failures | pending (Colab) | workaround; 10/44; FAIL |
| 3 | I2S TDM-8 | as-is | masked 123 + 166 w 1c; fast 18 + 19 | fits | pass | fast PASS; masked FAIL (uio0 stops at 12623, 0 faults) | refused / FAIL |
| 4 | SIRC + 40 kHz | lib (seg_bits) | tx 158 w 1c, rx 92 1c | fits | pass | (GCE: 10.3M) | workaround; 108/100 |
| 4 | HART / Bell 202 | lib (soft_char) | tx 90, demod 13, rx 35 w, all 1c | fits | pass | (GCE: 4.7M) | workaround; FAIL |
| 4 | ISO 7816-3 | as-is | reader 451 w U (52 cycles late) | 9 entries > 8 | pass | (GCE: 3.5M) | workaround; 380; PASS |
| 4 | DP AUX | as-is | 99 w U (At from an Edges result) | fits | pass | pending (Colab) | workaround; 271; FAIL |
| 4 | LTC | lib (Lib_async clock) | reader 373 w 1c, gen 25 1c | fits | pass (short) | pending (Colab) | workaround; 197/232; FAIL |
| 4 | POCSAG | HW (run-time phase > 4095) | tx 119 w U, rx 255 U | each fits; loop 16 > 8 | pass | pending (Colab) | workaround; tx PASS, rx refused |
| 4 | LocoNet | lib (soft_char) | rx 76 w, tx 191 U (state budget) | 16 entries > 8 | pass | pending (Colab) | workaround; 183/94; FAIL |
| 4 | BACnet MS/TP | lib (32-bit times) | 963 w U | fits | pass | pending (Colab) | workaround; 724; FAIL |
| 4 | IrDA SIR | lib (seg_bits) | tx 28, rx 16 w 1c | fits | pass | pending (Colab) | TX workaround; RX PASS, TX FAIL |
| 4 | PECI | as-is | 239 w U (an At_t 108 late) | fits | pass | pending (Colab) | refused at every bit time |
| 4 | CPPM + 8 servos | core (no shared state: K1), HW (6 ports) | decoder 144 w U; generator: none | refused | old only (SKIP) | - (no core reference) | dec as-is; FAIL |
| 4 | HX711 | as-is | 58 w 1c | fits | pass | case 1 PASS, case 2 FAIL (stop during a Wait) | as-is; 51; same |
| 4 | PlayStation pad | as-is | 80 w 1c | fits | pass | pending (Colab) | workaround (/SEL); FAIL |
| 4 | AS-Interface | as-is | 142 w 4c | fits | pass | pending (Colab) | interp only; SKIP |
| 4 | X10 | lib (seg_bits) | 348 w U (At from an Edges result) | fits | pass (short) | pending (Colab) | refused; wa FAIL |
| 4 | TI HDQ (direct) | lib (seg_bits, sent) | 450 w 4c | fits | pass | pending (Colab) | refused; wa PASS |

## RTL e2e

One run per board at R5 with the core reference (E2E_CORE=1, E2E_REF
unset), no old-reference cells. Done so far: the set agents' local runs
(PASS: ARINC 429, FlexRay, Joybus, QSPI DTR, PSI5, Tamagawa, I2S TDM fast,
HX711 case 1; FAIL: MIL-STD-1553, S/PDIF, SpaceWire, I2S TDM masked, HX711
case 2, I3C against an open-loop reference, Microwire on a harness race).
**Pending**: Colab run f3cd82f0a310467d9f19254c0b38b377 (queued behind
other projects' runs at hand-back): `dune build @runtest`, then
`ONLY=e2e probe/run_all.sh` over the 41 list lines with caps <= 1.3M
cycles ("pending (Colab)" in the table); collect with `burst collect`,
results in summary.txt. Not queued (caps 1.3M-60M, a GCE run in
January's budget): UPDI, SMBus, KNX, SDI-12, RC-5, quadrature,
HD44780, DHT22, PT2262, USB PD, RDM, SNES, Oregon, S.BUS2, SWIM, SIRC,
HART, ISO 7816 (the "(GCE: cap)" cells). CPPM has no core reference: no
e2e cell.

## Gaps by layer, ranked by protocols affected

A = the smaller fix. "Blocks" = no board or a failing bench / refused
image; "costs" = worked around (slots, words, a software loop).

### Compiler / schedule check (compile/core)
1. **The schedule check's state budget and time** — 14 protocols UNCHECKED
   or slowed: SMBus ctl, HD44780, quadrature (fast), MDB, KNX, PT2262
   decoders, IO-Link, RDM, LocoNet, BACnet, CPPM decoder, ISO 7816
   (nearly), EnDat (CRC loops unrolled), SpaceWire RX (checked only
   vacuously). And an UNCHECKED process counts 8 slot entries, so a
   2-process board is refused (IO-Link loop, ISO 7816, LocoNet, POCSAG
   loop: 4 blocked). A: summarise counted loops (DBNZ / a bounded
   counter) and merge states at block heads; per-thread "assume k slots".
   B: a wall-clock budget reporting "UNCHECKED (time)", unrolling in the
   boards.
2. **Values the check cannot follow** — 7: an At from an Edges result
   (X10, DP AUX), a T through an `If` / a derived register (PROFIBUS,
   EnDat, cJTAG), a require's bounds lost through CALL (UPDI), a 1-bit
   flag tested in two Ifs (I3C). A: track intervals through Set / If /
   CALL and an Edges result as a stamp. B: the idioms, documented.
3. **Schedule misses at 8 slots** — 5: QSPI DTR (1 cycle), ISO 7816 (52),
   POCSAG (2, 148), PECI (108), USB PD (an overrun before an Abort). The
   benches pass. A: per board, fewer ops between a Get and the next Put.
4. **Hunt only on codes of one cell a bit** — 3: S/PDIF, USB PD, Oregon
   (software cell decode instead). A: compile a coded word's pattern
   through its code into the port's cell hunt. B: keep the software
   decode.
5. **Code size**: one JMP stub per block per transaction (UPDI: 312 of
   636 words). A: stubs only for reachable blocks.

### Core (dsl/core/core.ml, Core_interp, Port_spec; not changed)
1. **Port_spec / Core_interp vs the RTL at the edges of the contract** —
   7: an RX word not `last` with nothing queued and a TX stream whose host
   stops (RTL underrun, Core_interp silent: FlexRay, S/PDIF, Tamagawa,
   S.BUS2), a resync on a TX+RX od port and a Config after a coded word's
   constant cells (Joybus), a queued item ending a long Seg (LocoNet),
   I2S TDM masked (the RTL stops driving). A: align each in Port_spec /
   tport (W3's props) or refuse in the compiler. B: library rules
   (`last` on final words), as the boards do now.
2. **Pin levels at cycle 0** — 5: EnDat (4 failures), S/PDIF (e2e FAIL at
   cycle 0), I2S TDM and quadrature (settle delays), X10 (a spurious
   Edges result after load). Outputs are low at cycle 0 and idle from
   cycle 1; inputs read high at 0..2. A: pins at their load-time idle from
   cycle 0 and no Edges result before the first change, specified in
   core.ml. B: benches ignore cycles 0..2.
3. **One driver / one port a pin** — 6: Commodore IEC (bench on 3
   chips), HART RX and LocoNet RX (software UARTs), Joybus, PS/2, UPDI
   (variants with a pin per node). A: a read-only port on a pin another
   port drives (the read_from net exists). B: wired-AND od ports sharing
   a pin.
4. **Copies and the coder's aux pin have no core name** — 4: DCC, S.BUS
   (copies), ARINC 429 (pin pair), AS-i (2 ports a direction). A: an
   `aux` pin on the coder (tport routes it already). B: the lockstep
   two-port idiom in the library.
5. **Event times are windows** — 3: MIL-STD-1553 (e2e FAIL), X10, DP AUX.
   A: `start_on` from a condition entry (tport's nets exist). B: an Edges
   port beside the data port.
6. **No FIFO-level event** — 2: UART RTS/CTS, CRSF. A: `Data_n` / `Room_n`
   events. B: a software count (done).
7. **No state shared between processes** — 1 (blocks): CPPM's servo
   generator. A: a process-to-process FIFO. B: shared registers.
8. **Run-time interval across idle / 16-bit thread time** — 1 (fails):
   DHT22. A: a held entry with a register length. B: a 32-bit chip clock
   for Stamp.
9. **CTS start latency 5 cycles** (UART RTS/CTS: 2 failures). A: a coder
   start gate on a level. B: accept 5.
10. Doc fixes (core.ml comment, the owner's to pass on): `start_on` acts
    on every queued RX word, not only from idle (RC-5); a hunting word's
    result is the cells after its pattern (USB PD, Oregon, POCSAG); the
    inverted code's idle is not complemented; a Held over 4095 that is
    not a multiple of the tick never fires and nothing refuses it (S.BUS).

### ISA / hardware
1. **Slot entries (8)** — 5 blocked images: PROFIBUS slave + master
   (12), PDM stereo (8 > 7), and with compiler gap 1 IO-Link loop,
   ISO 7816, LocoNet, POCSAG loop. A: fix compiler gap 1 first (most are
   UNCHECKED counted at 8). B: 16 entries (the issue table's cost).
2. **Lanes TX words have no ISA form** — 2: QSPI DTR, HD44780 (segments
   + a read-back word). A: OUT with the lanes flag (the port has lanes).
3. **Channels 6 / program 1024 words per chip** — 3: two KNX devices
   (10 ch, 1220 w), RDM pair (10 ch), SMBus all four (1057 w). A: one
   node per chip (benches). B: 8 channels (+~10k, arch 3.4).
4. **A run-time Rate phase / Seg is at most 4095 cycles** — 2: POCSAG RX
   at 512/1200 bit/s, PECI (q <= 800). A: a run-time tick select in PCFG
   (the constant path has 16 / 256). B: 16-bit run-time phases.
5. **Ports (6)** — 1: CPPM's 8 servo outputs. A: lanes for push-pull
   outputs.
6. Singles: no data-strobe receive (SpaceWire: A a Clock_in on pin xor
   read_from, both edges); the 2-cycle pin input delay caps RFFE at 10
   MHz; no per-bit OE and uo pins unreadable (cJTAG pauses between
   packets).
7. Host stop during a Wait (HX711 case 2, e2e): the RTL clears run at the
   stop; the 5.7k-cycle lateness matches the e2e host's 200 status polls
   (~28.6 cycles each), so likely the e2e host's `when_idle`, not the
   chip. Open (W8): log each poll.

## ISA evidence (corerep op histogram, 128 instances)

Over every ported instance (all variants; `ops` lines in setN.md): op,
static count, instances using it.

| op | count | inst. | | op | count | inst. | | op | count | inst. |
|---|---|---|---|---|---|---|---|---|---|---|
| LD | 3195 | 111 | | ADDT | 523 | 81 | | CALL | 155 | 5 |
| LDI | 2698 | 111 | | PUSH | 443 | 85 | | LDX | 129 | 26 |
| ST | 1868 | 106 | | SUB | 434 | 88 | | CRC | 108 | 18 |
| JMP | 1714 | 121 | | MOV | 409 | 61 | | DBNZ | 99 | 26 |
| OUT | 1628 | 106 | | DRV | 399 | 63 | | BNZ | 88 | 31 |
| PCFG | 1129 | 123 | | SHR | 379 | 64 | | **RDP** | 86 | 17 |
| AND | 1080 | 115 | | SETT | 373 | 52 | | BC | 80 | 34 |
| OR | 1052 | 97 | | IN | 366 | 84 | | STX | 80 | 17 |
| EXT | 1030 | 93 | | XOR | 300 | 64 | | **EVT** | 63 | 27 |
| SHL | 879 | 98 | | SET | 291 | 60 | | DONE | 62 | 37 |
| ADD | 849 | 93 | | PAR | 242 | 41 | | ON | 35 | 19 |
| BEQI | 726 | 101 | | TIME | 225 | 54 | | BZ | 31 | 20 |
| BNEI | 666 | 97 | | WAIT (deadline) | 215 | 51 | | BLTUI | 27 | 15 |
| CMP | 658 | 80 | | FAIL | 184 | 40 | | RET | 26 | 5 |
| WAIT (1 event) | 546 | 92 | | AT | 181 | 35 | | OFF | 22 | 9 |
| | | | | PABORT | 171 | 52 | | **WAIT two events** | 21 | 14 |
| | | | | BNC | 166 | 50 | | PSTAT | 15 | 7 |
| | | | | POP | 160 | 67 | | ANDN | 5 | 3 |
| | | | | | | | | **BREV** | 2 | 2 |

AREA2's retirement candidates (docs/studies/area-2.md, r5-area2):
- **never emitted** in 128 instances: INC, POP nowait (and POP2 / PUSH2),
  SAR, TST, ADDC / SUBC / CMPC, SEL, INS, CIN cnt, a pin_low event source
  (WAIT / ON). Retiring them loses no held-out protocol.
- **BREV**: 2 uses, ARINC 429 tx and rx (the label's bit reversal; the
  core `Rev`). Without it a Rev of 8 bits is ~3 ops a bit or a 256-entry
  table.
- **WAIT with two events**: 21 uses in 14 instances (dp_source, i3c, IEC
  device, KNX x2, MIDI tx, 1553 monitor, PS/2 device and host, SDI-12
  sensor, SpaceWire tx, UART RX of RTS/CTS, USB FS's usb_device, USB PD).
  Without it each is an EVT poll loop (the >2-source form): a busy thread
  and a slot each.
- Not on AREA2's list but on arch.md 3.1's "the core does not emit" list:
  **RDP** (86 in 17: the core's `Pin p` expression; software UARTs, 1-Wire,
  quadrature, SMBus, IO-Link, ARINC RX) and **EVT** (63 in 27: `Ev` in an
  expression and Waits on more than two sources). The core compiler emits
  both (core_lower.ml lines 296-297, 742); retiring them would break 27
  instances.
- CALL / RET: 5 instances (KNX, RDM pair, SWIM, UPDI), the word budget's
  shared subroutines.

### ISA1 re-run (r5 ISA1, dsl-v4 72030da, R5)

`CHIP_PKG=R5 LIST=1 corec` over every board of the registry (233
boards: every registered program alone, the held-out ones included, and
the 5 boards of several; 238 instances, 237 compiled: dpaux.dp_source is
refused by the core compiler, as in W9). Op, static count, instances using
it. SET is shown by its condition (SETZ, SETC, ...); WAIT (1 source)
includes a WAIT on T alone, (src + T) a source with a deadline, (2 events)
two sources neither T.

| op | count | inst. | | op | count | inst. | | op | count | inst. |
|---|---|---|---|---|---|---|---|---|---|---|
| LDI | 3939 | 202 | | SETT | 644 | 75 | | SETC | 136 | 27 |
| OUT | 2582 | 210 | | SUB | 594 | 113 | | DBNZ | 123 | 33 |
| LD | 2522 | 161 | | SHR | 576 | 95 | | **RDP** | 118 | 23 |
| JMP | 2482 | 175 | | DRV | 556 | 90 | | **EVT** | 112 | 50 |
| PCFG | 1845 | 232 | | XOR | 403 | 90 | | BNZ | 108 | 45 |
| ADD | 1484 | 138 | | FAIL | 349 | 69 | | STX | 102 | 23 |
| AND | 1478 | 155 | | TIME | 343 | 77 | | ON | 98 | 38 |
| ST | 1462 | 91 | | WAIT (src + T) | 316 | 68 | | PSTAT | 69 | 19 |
| EXT | 1380 | 128 | | CRC | 297 | 32 | | **WAIT (2 events)** | 62 | 31 |
| OR | 1320 | 150 | | PABORT | 296 | 92 | | **RET** | 57 | 5 |
| SHL | 1225 | 142 | | AT | 273 | 48 | | BZ | 53 | 34 |
| BEQI | 1027 | 142 | | POP | 270 | 95 | | SETNZ | 52 | 22 |
| CMP | 971 | 120 | | BNC | 261 | 76 | | OFF | 36 | 19 |
| BNEI | 897 | 119 | | **CALL** | 252 | 5 | | BLTUI | 29 | 14 |
| WAIT (1 source) | 868 | 158 | | PAR | 232 | 47 | | ANDN | 7 | 4 |
| IN | 754 | 145 | | SETZ | 224 | 63 | | **BREV** | 2 | 2 |
| MOV | 712 | 101 | | DONE | 187 | 124 | | SETNC | 1 | 1 |
| ADDT | 691 | 124 | | LDX | 150 | 34 | |  | |  |
| PUSH | 673 | 138 | | BC | 144 | 48 | |  | |  |

At 0 in every instance, and removed in Bisa 9: INC, POP nowait, POP2 /
PUSH2 (pair hints), SAR, TST, ADDC, SUBC, CMPC, SEL, INS, CIN cnt, the
pin-low event sources (WAIT / ON on 96..115). Also at 0 but kept (not on
the list; the owner's call): CIN (plain), PCFGI, OUTA, NOP. Kept and used:
BREV (2), WAIT two events (62 in 31), RDP (118 in 23), EVT (112 in 50),
CALL / RET (5).

After the removal (corec at R5 again, same boards): every listing and
image the same but lin.lin_node's, 1000 -> 1001 words (image 1020 ->
1021, UNCHECKED both): core_lower's word compaction picks among equal
savings in Hashtbl order over keys that hold ops, and the op type
changed, so a tie broke the other way. Its e2e at R5 (core reference,
lin.scn and gen:lin.lin_node) PASS. The certificates of the RDP users
and lin get the same cc verdicts as at the base.

## Stopping rule (method section 5)

Not met, and not applicable as such: these sets are spent (a rerun, not a
fresh probe). On the core, every protocol but USB FS (not reached) has a
board, 42 of 61 need only the core and its library, and no protocol needs
a new ISA op. But 10 need hardware capacity or a port feature (slot
entries, lanes TX, channels, the run-time phase width, ports, DS receive,
the input delay), and the core has 9 semantic gaps (sections above). The
next claim needs a fresh sealed set after compiler gap 1 and core gaps 1-2
are fixed.

## RTL e2e results of the Colab run (f3cd82f0, R5, core reference)

The "pending (Colab)" cells above are filled by this table. Tests: `dune build @runtest` exit 0. Totals: 22 PASS, 14 FAIL, 6 SKIP over 41 benches (benches with caps of 1.3M cycles or less; 18 longer ones wait for a January GCE run).

| bench | verdict | first difference |
|---|---|---|
| arinc429 | PASS | 94400 cycles, 256 pin changes; later-start latency: arinc_tx 1 starts excess max 26/36 |
| dcc_core | PASS | 1200000 cycles, 535 pin changes |
| flexray_core | PASS | 1700 cycles, 72 pin changes; later-start latency: flexray_tx 1 starts excess max 10/28 |
| joybus_core | PASS | 37814 cycles, 259 pin changes; later-start latency: console 3 starts excess max 34/44; open-loop ref differs:  |
| - | FAIL | uo0 #0 (cycle 5210): want 1 at 5210 (first change within 180 cycles), got 1 at 8639 (interval -) [RTL: 610 pin |
| ps2kbd_core | FAIL | fault #0 (cycle 82436): want none, got port 0 (uio0) underrun [RTL: 263 pin changes, 15 host results, 2 faults |
| qspi_dtr_core | PASS | 4005 cycles, 104 pin changes; later-start latency: dtr_controller 1 starts excess max 76/93; UNCHECKED schedul |
| spdif | FAIL | ui0 #0 (cycle 0): want 1 at 0, got no more changes [RTL: 0 pin changes, 9 host results, 0 faults]; open-loop r |
| spacewire | FAIL | uio3 #1 (cycle 1284): want 1 at 1284 (first change within 64 cycles), got 1 at 1422 (interval 1434) [RTL: 1030 |
| i3c | FAIL | uo0 #56 (cycle 1681): want 1 at 1681 (interval 8 +- 2), got 1 at 2001 (interval 392) [RTL: 269 pin changes, 14 |
| microwire | FAIL | host start microwire_controller.read #4 (cycle -1): want nothing, got - [RTL: 581 pin changes, 56 host results |
| rffe | FAIL | host pop rffe_master.rbytes #7 (cycle -1): want 0, got nothing [RTL: 832 pin changes, 76 host results, 0 fault |
| pdm | SKIP | image: slot entries 8 > 7 (a 1P package keeps one empty: the host's data SRAM cycles; yield: no free data SRAM |
| cbm_iec | PASS | 638567 cycles, 18 pin changes |
| cbm_iec | PASS | 61212 cycles, 2 pin changes |
| mdb_ret | PASS | 963150 cycles, 26 pin changes; UNCHECKED schedule (core_time failed at every slot count): mdb_peripheral |
| profibus | SKIP | image: slot entries 12 > 8 |
| profibus | SKIP | image: slot entries 12 > 8 |
| iolink | SKIP | image: slot entries 16 > 8; UNCHECKED schedule (core_time failed at every slot count): iolink_master, iolink_d |
| cjtag | FAIL | uo0 #215 (cycle 6173): want 0 at 6173, got no more changes [RTL: 319 pin changes, 15 host results, 0 faults];  |
| apa102 | PASS | 20291 cycles, 7920 pin changes; stretch uo0 3; open-loop ref differs: final status apa102_driver #0 (cycle -1) |
| midi | PASS | 381160 cycles, 1 pin changes |
| uart_flow | PASS | 31260 cycles, 19 pin changes |
| psi5 | PASS | 112000 cycles, 188 pin changes; later-start latency: psi5_ecu 1 starts excess max 14/32 |
| tm1637 | PASS | 2914 cycles, 26 pin changes |
| i2s_tdm | PASS | 11440 cycles, 161 pin changes; open-loop ref differs: final status tdm_rx_all #0 (cycle -1): want busy, got do |
| onewire_od | PASS | 7269 cycles, 2 pin changes |
| crsf | PASS | 451001 cycles, 138 pin changes |
| tamagawa | PASS | 25994 cycles, 119 pin changes; later-start latency: tamagawa_master 12 starts excess max 51/68; open-loop ref  |
| endat | FAIL | uo0 #1 (cycle 56): want 0 at 56 (stretch 38 > 0), got 0 at 90 (interval 93) [RTL: 1796 pin changes, 261 host r |
| hx711 | FAIL | uo0 #200 (cycle 26741): want 1 at 26741 (after hx711_reader.power_down's start at 26738: the chip's latency pa |
| psx | PASS | 9552 cycles, 23 pin changes; later-start latency: psx_host 1 starts excess max 15/32; stretch uo1 0 |
| irda | PASS | 35030 cycles, 0 pin changes |
| hdq | FAIL | fault #0 (cycle 102540): want none, got port 0 (uio0) underrun [RTL: 18 pin changes, 3 host results, 1 faults] |
| x10 | FAIL | fault #0 (cycle 61066): want none, got port 3 (uo0) underrun [RTL: 1440 pin changes, 4 host results, 1 faults] |
| dpaux | SKIP | image: dp_source: not compiled (core: transact.got statement 2 (Config aux): until on aux: cond 2 is not Plain |
| ltc | PASS | 483000 cycles, 0 pin changes |
| pocsag | PASS | 264000 cycles, 70 pin changes; UNCHECKED schedule (core_time failed at every slot count): pocsag_tx |
| loconet | SKIP | image: slot entries 9 > 8; UNCHECKED schedule (core_time failed at every slot count): loconet_tx |
| bacnet | FAIL | fault #0 (cycle 158246): want none, got port 3 (uo1) underrun [RTL: 133 pin changes, 14 host results, 1 faults |
| peci | FAIL | fault #0 (cycle 2168): want none, got port 0 (uio0) underrun [RTL: 22 pin changes, 17 host results, 1 faults]; |
| asi | PASS | 11000 cycles, 0 pin changes |

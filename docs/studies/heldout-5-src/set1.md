# Held-out set 1 on the core (R5, W9 sub-agent 1)

Set 1's 13 protocols (old DSL ports: docs/studies/heldout-1-src, their
results_*.md) written as core boards (dsl/core/boards/heldout/, listed in
heldout1.ml), each with the old process names and host names, run on the
old benches (Core_interp: "NAME: k failures") and, where short, on the RTL
e2e (package R5). Probe lines: probe/list1.txt. Branch r5-w9-s1.

Old sources fixed to build at this tree (all benches): `open Protointerp`
-> `open Dut`, `let () =` -> `let run () =`, no `exit`; `~engines:` dropped
(qspi_dtr, sbus, mil1553, smbus, spacewire); sbus `[@@@warning "-8"]`.
Bench changes: mil1553_test mode-19 poll window 4000 -> 4500 (room for a
response up to 12 us); spdif_test exact-rate check accepts a first
subframe read right (the old reader flagged it; the core hunts the first
preamble) and compares 6 subframes. Variants (old DSL, for the core's
pin rules; each reuses the old bench through a `run_with` parameter, no
copied model): dcc_core (rail B a station pin: no copies), flexray_core
(compliant FES expected), joybus_core / ps2kbd_core / updi_core (each node
its own pin, tied on the board), qspi_dtr_core (one process with a FIFO
data, IO0..3 on uio 0..3), sbus_core (no copies: TX on the S.BUS pin).

## Summary

13 protocols: as-is 9 (arinc429, dcc, flexray, joybus, ps2kbd, sbus,
smbus, updi, i3c; each with a noted core/compiler limit worked around),
lib 1 (spdif), core gap 1 (mil1553), ISA-HW gap 2 (qspi_dtr: lanes TX;
spacewire: DS receive). Core_interp bench: 13 / 13 pass (0 failures).
RTL e2e run locally: PASS 4 (arinc429, flexray, joybus, qspi_dtr), FAIL 4
(mil1553, spdif; spacewire and i3c against an open-loop reference), GCE
run 5 (dcc_core 1300000, ps2kbd_core 1300000, sbus_core 1300000,
smbus_core 2600000, updi_core 4000000). Tooling: probe/mk.sh copies the
SRC modules NAME.ml / NAME_test.ml reference (variants); probe/run_all.sh
runs -core under the list line's env.

## Results

Category: as-is (core + existing library), lib (needed a library
function, added), core gap / ISA-HW gap (worked around; the gap listed
below). Core columns per process: stmts / words / slots (schedule check).
Old columns from results_*.md: expressible, words (est / barrel-a), slots.
The old studies ran no e2e.

| protocol (bench) | category | process | core stmts / words / slots | R5 image | Core_interp | RTL e2e | old: expressible; words; slots |
|---|---|---|---|---|---|---|---|
| ARINC 429 (arinc429) | as-is (+ core gap: pin pair aux) | arinc_tx | 22 / 53 / 1 checked | fits 152 w, 2 sl | 0 failures | PASS 94400 cycles | workaround (lanes); 349 / 223; 1 |
| | | arinc_rx | 24 / 54 / 1 checked | | | | workaround; 172 / 80; 1 |
| DCC (dcc_core) | as-is (+ core gap: copies) | station | 29 / 71 / 1 checked | fits 150 w, 3 sl | 0 failures | GCE run (cap 1300000) | yes (copy); 91 / 80; 1 |
| | | decoder | 30 / 57 / 2 checked | | | | yes; 74 / 42; 1 |
| FlexRay (flexray_core) | as-is (+ HW: SRAM depth) | flexray_tx | 53 / 107 / 2 checked | fits 247 w, 6 sl | 0 failures | PASS 1700 cycles | workaround, FES not compliant; 100 / 82; 2 |
| | | flexray_rx | 38 / 103 / 4 checked | | | | workaround; 163 / 122; 2 |
| Joybus (joybus_core) | as-is | console | 28 / 60 / 1 checked | fits 182 w, 3 sl | 0 failures | PASS 26296 / 37814 cycles | workaround; 90 / 75; 1 |
| | | pad_device | 48 / 86 / 2 checked | | | | workaround; 266 / 169; 1 |
| MIL-STD-1553 (mil1553) | core gap (event-time window) | remote_terminal | 130 / 446 / 4 checked | fits 648 w, 7 sl (bench) | 0 failures | FAIL: RT misses data word 2's sync (read At a Stamp after a Wait) | workaround; 374 / 205; 1 |
| | | bus_controller | 53 / 117 / 2 checked | | | | 77 / 40; 1 |
| | | bus_monitor | 16 / 29 / 1 checked | | | | 37 / 20; 1 |
| PS/2 keyboard (ps2kbd_core) | as-is (+ core: entry budget) | keyboard_device | 67 / 128 / 1 checked | fits 247 w, 2 sl | 0 failures | GCE run (cap 1300000) | workaround; 106 / 68; 1 |
| | | ps2_host | 31 / 81 / 1 checked | | | | workaround; 101 / 63; 1 |
| QSPI DTR (qspi_dtr_core) | ISA-HW gap (lanes TX) | dtr_controller | 101 / 257 / >8 UNCHECKED (Data loop 1 cycle late at 8) | fits 286 w, 8 sl | 0 failures | PASS 4005 cycles | no as one controller; 3 engines: 692 / 519 + 2 x 16 |
| S/PDIF (spdif) | lib (odd_bits) + core gap (hunt on 2-cell code) | spdif_tx | 26 / 77 / 1 checked | fits 220 w, 3 sl | 0 failures | FAIL: ui0 at cycle 0 (all 3 boards; see gaps) | workaround; 1559 / -; FAIL barrel |
| | | spdif_txh | (in the image) | | | | workaround; 25 / 22; 1 |
| | | spdif_rx | 41 / 125 / 2 checked | | | | workaround; 80 / 32; 1 |
| S.BUS (sbus_core) | as-is (+ core gap: copies) | sbus_transmitter | 48 / 106 / 1 checked | fits 304 w, 4 sl | 0 failures | GCE run (cap 1300000) | workaround (copy); 79 / 52; 1 |
| | | sbus_receiver | 53 / 121 / 2 checked | | | | yes (external inverter); 158 / 106; 1 |
| | | sbus_receiver_raw | 16 / 41 / 1 checked | | | | workaround; 96 / 45; 1 |
| UPDI (updi_core) | as-is (+ compiler: code size) | updi_programmer | 1296 / 636 / 2 checked | fits 1000 w, 3 sl | 0 failures | GCE run (cap 4000000) | workaround; 856 / 623; 1 |
| | | updi_target | 152 / 343 / 1 checked | | | | workaround (fixed baud); 728 / 543; 1 |
| SMBus (smbus_core) | as-is (+ check: dispatch loop; package: entries) | smbus_controller | 191 / 371 / >8 UNCHECKED (state budget: script dispatch loop) | ctl chip fits 396 w, 8 sl; targets fit 661 w, 3 sl; all four 1057 w: no | 0 failures | GCE run (cap 2600000) | workaround (script); 836 / 443; 1 |
| | | smbus_device | 62 / 122 / 1 checked | | | | workaround; 411 / 196; 1 |
| | | arp_agent (x2) | 116 / 256 / 1 checked | | | | workaround; 736 / 415; 1 (targets chip FAIL: 1136 w) |
| SpaceWire (spacewire, BIT=13) | ISA-HW gap (DS receive) | spw_tx | 72 / 144 / 4 checked | fits 333 w, 5 sl (BIT=6: TX > 8 slots, refused) | 0 failures (also BIT=6) | FAIL: RX software loop too slow on the RTL (got_null 1422 vs 1284) | workaround (2-lane, fresh transfer a char); 500 / 329; 1 |
| | | spw_rx | 76 / 148 / 1 "checked" (vacuous: no rate promise on an entry loop) | | | | workaround (software loop); 264 / 126; 1 |
| I3C SDR (i3c) | as-is (+ core: At after a len-0 Seg) | i3c_controller | 293 / 678 / 4 checked | fits 693 w, 4 sl | 0 failures | FAIL at uo0 #56, 0 RTL faults: open-loop reference (old SDA timed for 12 MHz) | workaround (2 SDA pins tied, never-ending transaction); 535 / 338; 2 |

Notes per protocol (the boards' header comments have the detail):
- ARINC 429: two arinc-coded ports in lockstep (a, and b on the
  complement), both At one cycle; the receiver a software bit loop.
- DCC: the dcc code on two lockstep ports (rail A inverted); the decoder a
  1-bit rep read re-armed at each fall, read 79 us in (Rate 4736 / 992).
- FlexRay: 10-bit symbol words, CRC-24 on chip (register pair), FES as a
  read-back word, TxEN by segment; RX resync on every BSS fall; FIFOs
  64 / 128 (the old 127 / 262 do not fit the data SRAM). Unlike the old
  one, the frame is compliant (FES 0, 1).
- Joybus: the joybus code; the console's reply read two words ahead.
- MIL-STD-1553: sync a raw 6-cell word, Manchester II code for the 16 bits
  and parity; Held entries on the pins for the gaps.
- PS/2: Clock_in ports on the partner's clock; ACK by segment.
- QSPI DTR: SCK and the IOs as NRZ lines in lockstep, a cell per half
  clock (no both-edges timing needed: the old G-DDR is the old DSL's);
  the command / address on four 1-bit ports (lanes TX has no ISA form),
  then IO0 reconfigured as the lanes line for the data reads; one process
  where the old needed three engines. SCK 3.75 MHz (cell 8 cycles; 6 is
  also UNCHECKED, 5 likewise); dummy 3..200.
- S/PDIF: TX biphase-mark code, raw preambles; RX NRZI half slots (a
  hunt needs a code of one cell a bit), the first preamble hunted, then
  the stream back to back, bits unpacked by Lib_misc.odd_bits.
- S.BUS: the inverted NRZ code (no copies), 8E2 characters, the 7 / 14 ms
  frame period by Lib_misc.until_long, the 300 us gap by stable_long.
- SMBus: PEC by the CRC op (the old software CRC gone); START / STOP one
  entry (an SDA edge with SCL high, SDA read to tell them apart); the
  targets on their own pins (uio 0/1, 2/3, 4/5), tied; every controller
  byte under arbitration; no clock synchronisation against an early SCL.
  Block write pops as it goes (no channel level).
- SpaceWire: DS TX as two NRZ ports in lockstep (S = D xor 0x5555 per
  even-length character), a continuous stream (the old hold-level
  workaround gone); RX a software loop on an edge entry of D or S.
- I3C: SCL one queued NRZ stream (pauses fixed Low segments), sda_od /
  sda_pp each a word a bit At on idle ports, START / Sr / STOP od
  segments; SCL 3.75 MHz (cell 8; the old 12 MHz); the old G-REST,
  G-DRIVE-IN-LAST-BIT, G-PIPELINE gone, G-ODPP (two tied pins) stays.
- UPDI: half-duplex 8E2 on one port, BREAK, the programmer's 8
  transactions in one image; per-character answer timeout (the old one
  covered the whole answer); new fail code Bad_param.

## Gaps by layer

Library
- S/PDIF (and any half-cell software decode): packing a word's odd bits.
  Added: Lib_misc.odd_bits.
- Held entries longer than 4095 must be a multiple of the tick (16, or 256
  past 65520): Held 17999 never fires in Core_interp, nothing refuses it
  (sbus). A: stable_long / stable_for round n - 1 up to the tick and say
  so (or refuse); B: the compiler / Core_interp refuse an inexact Held.
- Lib_misc.until_long's 2^15 steps put each At_t exactly 2^15 ahead:
  Core_interp prints "outside the window: reached at once" every step
  (the waits come out right). t_paths long_stable fails on Dut before
  and after (pre-existing). A: step 2^15 - 1; B: document the edge.

Compiler / schedule check
- UPDI: an outlined (CALLed) sequence loses the interval bounds of a
  require inside it ("run-time phase a has no bound"). A: carry bounds
  through CALL/RET; B: do not outline sequences with a require.
- SpaceWire: a loop on an entry's Fired has no rate promise (min_period
  covers Clock_in clocks only): the RX is "checked" vacuously. A:
  min_period for entries; B: refuse unbounded event loops feeding reads.
  A lockstep pair with a run-time word length is refused ("a run-time
  length on port while another port's is open"): a Put pair per kind.
- I3C: a deadline from a Stamp after waits on port events is "met late"
  by the window's width (workaround: Wait At_t stamp + k right after the
  stamp); a 1-bit flag tested in two Ifs is not correlated (one If around
  the path). A: path-sensitive flags; B: the idioms, documented.
- UPDI: code size: each of 8 transactions holds a JMP stub per block (JMP
  312 of 636 words; the image fits only just). A: shared labels / one
  jump table; B: stubs only for reachable blocks.
- UPDI: a deadline kept across several Gets is "met late" in the check
  (made per character).
- SMBus: the controller's script dispatch loop (an Idx over the action
  table, Ifs to shared primitives) hits the check's state budget (7 min,
  UNCHECKED); a loop with three phase Ifs took > 15 min (split: 46 s).
  A: bound a dispatch loop whose passes all block by the table's length,
  merge path states at a block head; B: unroll each proto (~2x words).
- QSPI DTR: the read loop at 2 cells a byte is 1 cycle late at 8 slots
  (UNCHECKED; the RTL e2e passes). A: a Get + 2 pushes as fewer ops (a
  push of both bytes); B: a slower cell.

Core (semantics / Port_spec vs RTL)
- Program copies (`~copies`) are not covered (dcc, sbus, and the old
  joybus / usb style boards): a second port in lockstep, or the inverted
  code. A: a core `copy` item (a pin showing another's level, inverted);
  B: keep the lockstep idiom in the library.
- A coder's pin pair (the arinc code's aux) has no name in the core:
  tport routes it to ck_o, named only as a Clock_out clock, and with
  Clock_out the RTL drives the clock wave there, Port_spec the aux
  (arinc: two ports instead). A: an `aux` pin field on the coder; B:
  document "two lockstep ports" as the idiom.
- Event times are windows: a read At a Stamp taken after a Wait on an
  edge lands late by the thread latency on the RTL (mil1553 e2e FAIL: the
  RT misses data word 2's sync window). A: start_on from a condition
  entry (the nets / nsel exist in tport): the word starts at the entry's
  edge; B: an Edges port beside the data port (another pin) for exact
  edge times.
- Hunt only on codes of one cell a bit (spdif: biphase mark is two cells).
  A: hunt rows for 2-cell codes (Linecoder's hunt rows); B: NRZI half
  cells + software unpack (done).
- Divergences found between Port_spec / Core_interp and the RTL (each
  avoided in the boards): an RX word ending not [last] with nothing
  queued, and a TX stream whose host stops: the RTL flags underrun,
  Core_interp does not (flexray, spdif); resync on a TX+RX od port
  (joybus); a Config / At right after a word whose code adds constant
  cells (joybus: the RTL sees the port idle earlier); a looped input's
  level at cycle 0 (spdif: the reference records a change at 0, the RTL
  none: all three spdif boards fail there; a loopback net with no peer
  model is open loop: both receivers see the old interpreter's TX
  (spacewire); the exact-rate board's RTL
  read its first subframe one slot early, open-loop). A: Port_spec /
  tport aligned on each (W3's props); B: library rules ([last] on final
  words, delays) as used here.
- An At written while the port is busy is late (Port_spec.at_seg), and a
  port holding a len-0 Seg is busy: a len-0 Seg then an At item faults on
  the RTL ("late @T") while Core_interp goes on and the bench passes
  (i3c; i2c.ml uses the pattern, unchecked). A: Core_interp reports a
  late At as an error; B: a held len-0 Seg is idle for an At.
- The e2e reference is open loop for benches without a peer model
  (spacewire, i3c: the reference sees the old run's levels, timed for
  the old process): such e2e FAILs say nothing about the RTL (0 faults).
  A: closed-loop reference (Core_interp driving the bench); B: mark them.
- Semantics vs doc: Linecoder.inverted's idle is not complemented in
  Core_interp (idle Low = wire low; core.ml says "segments and idle
  too"), and an RX port with a driven idle drives its pin (sbus). Abort
  of a port before its first Config leaves it dead (spdif). A hunting
  word's result is the n cells after the match (spdif). A Clock_in port
  stays busy to the next change edge after its last word (ps2). A coded
  word not [last] runs on to the code's next constant cell (spdif: an
  extra cell before a raw word).
- No channel level (1553's has_data ~words:n, SMBus "all count bytes
  in tx_block"): pop as needed. A: Ev (Data c ~words:n); B: host protocol.
- Condition entry budget (8, 4 with a counter or net; On 2): SMBus (all
  four instances: 10 entries > 8, 5 counted; the agents have no 30 ms
  reset), ps2 (two Clock_in
  nets + holds), mil1553 (Held entries on the pins, not stable_for).

ISA / hardware
- Lanes TX words have no ISA form (OUT puts the register's low bits, the
  lanes send the top nibbles): QSPI DTR's address phase on 4 one-bit
  ports. A: OUT on a lanes port loads the top 4n bits (a mux on the
  shift register's load, ~0.1k um2 est.); B: the compiler shifts the
  value left by 16 - 4n before OUT (no hardware; needs the RTL's word
  load to be the register's top: to be checked).
- Data SRAM 1024 words: SMBus controller + targets 1057 words (two
  images), FlexRay's FIFOs 64 / 128 (old 127 / 262), UPDI's
  image 1000 / 1024.
- No data-strobe receive (SpaceWire): the receive clock is an edge on
  either of two pins, Clock_in takes one; the software loop is 12-17 ops
  a bit (~50-70 cycles at 2 slots vs 13). A: Clock_in clocked by pin xor
  read_from pin, both edges (tport has erise + efall); B: Clock_in / Edges
  clocked by a condition entry's net.

## ISA evidence (corerep ops / candidates)

```
candidates arinc429 arinc_rx: BREV=1
candidates arinc429 arinc_tx: BREV=1
candidates i3c i3c_controller: WAIT_two_events=1
candidates mil1553_bench bus_monitor: WAIT_two_events=1
candidates ps2kbd_core keyboard_device: WAIT_two_events=2
candidates ps2kbd_core ps2_host: WAIT_two_events=1
candidates spacewire spw_tx: WAIT_two_events=3
ops arinc429 arinc_rx: ADD=1 ADDT=2 AND=2 BEQI=1 BNC=1 BNZ=1 BREV=1 CMP=2 EXT=2 JMP=5 LD=3 LDI=5 MOV=2 OR=4 PAR=2 PCFG=2 PUSH=4 RDP=3 SHL=3 ST=2 SUB=1 WAIT=3 WAIT_deadline=1 XOR=1
ops arinc429 arinc_tx: ADD=3 AND=1 AT=2 BNC=1 BREV=1 CMP=1 EXT=3 JMP=2 LDI=2 MOV=2 OR=2 OUT=4 PABORT=2 PAR=2 PCFG=8 POP=2 SETT=3 SHL=1 SUB=4 TIME=2 WAIT=1 XOR=4
ops dcc_core decoder: ADD=2 AND=5 BEQI=2 BLTUI=1 BNC=1 BNEI=2 CMP=2 IN=3 JMP=4 LD=8 LDI=6 OR=2 OUT=1 PCFG=4 PUSH=3 SET=1 SHL=2 ST=6 SUB=1 XOR=1
ops dcc_core station: ADD=1 AND=4 AT=2 BEQI=1 BNEI=1 EVT=1 JMP=3 LD=7 LDI=13 OR=2 OUT=14 PCFG=8 POP=2 SETT=2 SHL=2 ST=5 SUB=1 TIME=1 XOR=1
ops flexray_core flexray_rx: ADD=4 ADDT=1 AND=2 BEQI=1 BNC=3 BNEI=1 BNZ=1 CMP=6 CRC=2 EXT=11 IN=2 JMP=5 LD=3 LDI=12 LDX=8 MOV=1 OR=9 OUT=4 PCFG=4 PUSH=4 SET=2 SHL=9 ST=3 STX=1 SUB=1 WAIT=3
ops flexray_core flexray_tx: ADD=2 AND=2 AT=4 BEQI=2 BNEI=2 CRC=7 DONE=2 DRV=4 EXT=7 IN=2 LD=11 LDI=6 MOV=1 OR=10 OUT=15 PCFG=12 POP=2 SETT=4 SHR=8 SUB=2 TIME=2
ops i3c i3c_controller: ADD=47 AND=5 AT=27 BEQI=6 BNEI=8 CMP=1 EVT=3 EXT=9 IN=16 JMP=15 LD=117 LDI=90 OR=15 OUT=99 PABORT=1 PAR=3 PCFG=10 POP=3 PSTAT=1 PUSH=16 RDP=1 SET=1 SETT=57 SHL=6 SHR=1 ST=54 SUB=29 TIME=3 WAIT=30 WAIT_two_events=1 XOR=3
ops joybus_core console: ADDT=1 AND=1 BEQI=1 BNC=2 BNEI=1 CMP=4 DONE=1 DRV=2 EXT=2 FAIL=2 IN=2 JMP=1 LD=8 LDI=5 OFF=1 ON=1 OR=1 OUT=7 PABORT=2 PCFG=9 PUSH=1 SET=2 SHR=1 SUB=1 WAIT=1
ops joybus_core pad_device: ADD=4 ADDT=3 AND=2 AT=3 BEQI=2 BNEI=2 CMP=4 DRV=3 EVT=1 IN=5 JMP=5 LD=6 LDI=5 OR=1 OUT=14 PABORT=1 PCFG=4 POP=4 SET=4 SETT=3 SHL=1 ST=1 TIME=3 WAIT=4 XOR=1
ops mil1553_bench bus_controller: ADD=1 ADDT=1 AND=4 AT=5 BEQI=7 DONE=1 DRV=2 IN=4 JMP=7 LD=11 LDI=9 OUT=24 PAR=8 PCFG=7 POP=4 SETT=5 ST=5 SUB=2 TIME=1 WAIT=1 XOR=8
ops mil1553_bench bus_monitor: ADD=1 AND=1 AT=1 IN=2 JMP=1 LD=1 LDI=1 MOV=1 OR=1 OUT=2 PAR=1 PCFG=5 PUSH=2 RDP=1 SETT=1 SHL=1 ST=1 TIME=2 WAIT=1 WAIT_two_events=1 XOR=1
ops mil1553_bench remote_terminal: ADD=3 ADDT=1 AND=20 AT=5 BEQI=13 BNEI=11 CMP=16 DRV=3 EVT=1 EXT=32 IN=6 JMP=16 LD=97 LDI=32 MOV=2 OR=30 OUT=16 PAR=6 PCFG=13 POP=1 PUSH=8 SET=16 SETT=5 SHL=20 SHR=5 ST=44 SUB=2 TIME=4 WAIT=3 WAIT_deadline=1 XOR=14
ops ps2kbd_core keyboard_device: ADD=3 ADDT=1 AND=4 AT=3 BEQI=1 BNEI=4 DRV=8 EXT=1 IN=2 JMP=7 LD=4 LDI=23 ON=1 OR=2 OUT=17 PABORT=3 PAR=2 PCFG=19 POP=1 PUSH=1 SETT=3 SHL=1 ST=9 SUB=2 TIME=2 WAIT=1 WAIT_two_events=2 XOR=1
ops ps2kbd_core ps2_host: ADDT=6 AND=1 BEQI=1 BNEI=1 DBNZ=2 DRV=4 EXT=4 FAIL=2 IN=2 JMP=8 LD=2 LDI=5 OR=4 OUT=6 PABORT=3 PAR=2 PCFG=13 POP=1 PUSH=1 SHL=3 ST=2 WAIT=3 WAIT_deadline=2 WAIT_two_events=1 XOR=2
ops qspi_dtr_core dtr_controller: ADD=4 ADDT=2 AND=14 AT=8 BEQI=3 BNC=6 BNEI=5 CMP=9 DONE=1 DRV=6 EXT=11 FAIL=1 IN=2 JMP=9 LD=14 LDI=40 MOV=4 OR=17 OUT=30 PCFG=21 PUSH=3 SET=3 SETT=8 SHL=14 SHR=6 ST=5 SUB=8 TIME=1 WAIT=2
ops sbus_core sbus_receiver: ADD=1 AND=6 BEQI=5 BNC=2 BNEI=2 CMP=4 EXT=14 IN=4 JMP=7 LD=7 LDI=18 MOV=4 OFF=1 ON=1 OR=14 OUT=2 PABORT=1 PAR=4 PCFG=4 PUSH=8 SET=2 SHL=2 SHR=2 ST=2 SUB=3 WAIT=1
ops sbus_core sbus_receiver_raw: ADD=1 AND=1 BEQI=2 EXT=4 IN=1 JMP=2 LD=3 LDI=5 OR=4 OUT=1 PABORT=1 PAR=1 PCFG=4 PUSH=2 SHL=4 ST=4 WAIT=1
ops sbus_core sbus_transmitter: ADD=5 AND=8 BC=1 BEQI=3 BNC=1 BNEI=1 CMP=2 EXT=9 JMP=5 LD=3 LDI=15 MOV=1 OR=10 OUT=4 PAR=4 PCFG=4 POP=2 SETT=4 SHL=10 SHR=2 ST=1 SUB=5 TIME=2 WAIT=4
ops smbus_core arp_agent#1: ADD=2 AND=10 BEQI=8 BNEI=8 BZ=1 CMP=4 CRC=8 EVT=1 EXT=3 IN=9 JMP=12 LD=53 LDI=38 LDX=2 MOV=1 ON=2 OR=2 OUT=16 PABORT=1 PCFG=4 PSTAT=1 RDP=1 SET=3 SHL=1 SHR=7 ST=36 STX=16 SUB=4 WAIT=1 XOR=1
ops smbus_core arp_agent#2: ADD=2 AND=10 BEQI=8 BNEI=8 BZ=1 CMP=4 CRC=8 EVT=1 EXT=3 IN=9 JMP=12 LD=53 LDI=38 LDX=2 MOV=1 ON=2 OR=2 OUT=16 PABORT=1 PCFG=4 PSTAT=1 RDP=1 SET=3 SHL=1 SHR=7 ST=36 STX=16 SUB=4 WAIT=1 XOR=1
ops smbus_core smbus_device: ADDT=3 AND=4 BEQI=6 BNEI=2 BNZ=1 CMP=2 CRC=3 DBNZ=1 DRV=2 EVT=2 EXT=1 IN=3 JMP=12 LD=16 LDI=11 ON=2 OR=1 OUT=7 PABORT=3 PCFG=8 POP=3 PUSH=2 RDP=1 SET=1 SHR=2 ST=17 WAIT=4 WAIT_deadline=1 XOR=1
ops smbus_ctl smbus_controller: ADD=7 ADDT=15 AND=13 AT=5 BEQI=21 BNEI=15 CMP=10 CRC=2 DBNZ=4 DONE=1 DRV=11 EVT=1 EXT=1 FAIL=7 IN=3 JMP=42 LD=54 LDI=31 LDX=1 OR=8 OUT=4 PABORT=10 PCFG=6 POP=1 PSTAT=5 PUSH=1 SET=10 SETT=9 SHL=3 SHR=2 ST=43 SUB=4 TIME=4 WAIT=11 WAIT_deadline=4 XOR=2
ops spacewire spw_rx: ADDT=7 AND=6 BEQI=3 BNEI=6 BZ=1 CMP=1 DRV=6 EVT=6 JMP=9 LD=25 LDI=11 OFF=1 ON=1 OR=6 PAR=1 PCFG=17 PUSH=4 SHL=3 SHR=1 ST=20 SUB=1 WAIT=4 WAIT_deadline=6 XOR=2
ops spacewire spw_tx: ADD=3 ADDT=2 AND=1 AT=2 BEQI=2 BNEI=1 DRV=2 EVT=1 EXT=1 JMP=7 LD=11 LDI=21 OFF=2 ON=5 OR=7 OUT=12 PABORT=2 PAR=2 PCFG=21 POP=1 SETT=4 SHL=2 ST=14 TIME=2 WAIT=4 WAIT_deadline=1 WAIT_two_events=3 XOR=8
ops spdif spdif_rx: AND=18 ANDN=1 BEQI=1 CMP=1 EXT=4 IN=5 JMP=2 LD=3 LDI=8 MOV=17 OR=17 OUT=6 PABORT=1 PAR=2 PCFG=4 PUSH=2 SET=1 SHL=5 SHR=17 ST=3 XOR=7
ops spdif spdif_tx: AND=3 BEQI=2 EXT=12 JMP=4 LDI=6 OR=5 OUT=15 PAR=10 PCFG=4 POP=6 SHL=5 XOR=5
ops updi_core updi_programmer: ADD=4 ADDT=12 AND=5 BC=1 BEQI=17 BNC=2 BNEI=2 CALL=51 CMP=7 DBNZ=3 DONE=3 DRV=7 EXT=20 FAIL=8 IN=1 JMP=312 LD=46 LDI=43 MOV=1 OR=8 OUT=15 PABORT=5 PAR=3 PCFG=3 PUSH=1 RET=5 SET=4 SETT=2 SHL=5 SHR=15 ST=4 SUB=6 TIME=2 WAIT=10 WAIT_deadline=3
ops updi_core updi_target: ADD=19 AND=10 AT=3 BC=2 BEQI=2 BNC=2 BNEI=18 CMP=7 DRV=3 EXT=18 FAIL=4 IN=3 JMP=22 LD=57 LDI=14 LDX=1 MOV=7 OR=16 OUT=12 PABORT=8 PAR=7 PCFG=15 PUSH=4 SET=3 SETT=13 SHL=14 SHR=16 ST=16 SUB=2 TIME=10 WAIT=10 WAIT_deadline=3 XOR=2
```

Candidate ops used: BREV (arinc_tx 1, arinc_rx 1), WAIT_two_events
(bus_monitor 1, keyboard_device 2, ps2_host 1, spw_tx 3, i3c_controller
1). No other candidate op came up; UPDI's programmer is JMP-heavy (312
of 636 words: the compiler's stubs, not an ISA need).

## Library functions added

| function | file | users |
|---|---|---|
| odd_bits ?inv r | dsl/core/lib_misc.ml (held-out set 1 section) | heldout/spdif.ml (spdif_rx) |

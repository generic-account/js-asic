# Held-out set 4 on the core (R5)

Set 4's 16 protocols (old sources and results: docs/studies/heldout-4-src,
docs/studies/heldout-4.md) ported to the core: one board each in
dsl/core/boards/heldout/NAME.ml, registered in heldout4.ml under the old
process names and host names; the probe line in probe/list4.txt.

How the figures were made (CHIP_PKG=R5, branch r5-w9-s4):
- core stmts / words / slots: `h3build/NAME/i/main.exe -core` (corerep).
  "checked" = Core_time's schedule check passed at that many slots;
  UNCHECKED = it found no slot count (the reason is its first miss at 8
  slots). The check ran with CT_BUDGET=20000 states (the default is
  100 000; a "state budget" verdict may pass at the default, see C2).
- Core_interp: `h3build/NAME/i/main.exe` (the bench's own checks on the
  core interpreter: "NAME: k failures"). [short] = the bench's
  H4_SHORT / E2E_OUT form (the full one runs past 20 minutes there).
- RTL e2e: not run locally (each is over the 3-minute local budget):
  "GCE run" with the cap from list4.txt (E2E_CORE=1, CHIP_PKG=R5).
- OLD: heldout-4.md's row (dsl-v4, package C): expressible, words (the
  checker's estimate / the compiled barrel-a count), slots, e2e.

## Table

Counts (16 protocols): as-is 6, lib 8, core gap 1 (CPPM), ISA-HW gap 1
(POCSAG). Core_interp bench: 16 of 16 at 0 failures (CPPM's board runs
on the old interpreter alone: its generator has no core version; ltc,
x10, bacnet in the [short] form). Schedule check: 8 protocols checked in every process, 8 with an UNCHECKED one.
Image R5: refused for iso7816, loconet, cppm (both boards) and the pocsag loop board (its tx and rx boards fit);
sirc/hart board_cells variants have no core form; the rest fit. RTL e2e: none run
locally (each over ~3 min here): all 16 are "GCE run" at the list4.txt cap.

| protocol | cat. | core stmts / words / slots | image R5 | Core_interp | RTL e2e | OLD (dsl-v4, C): expressible; words; slots; e2e |
|---|---|---|---|---|---|---|
| HX711 (W9) | as-is | 34 / 58 / 1 checked | fits 78 w, 1 slot | 0 | W9: case 1 PASS, case 2 FAIL (see "HX711 case 2") | as-is; 74/51; 1; case 1 PASS, case 2 FAIL |
| PSX pad host | as-is | 41 / 80 / 1 checked | fits 95 w, 1 | 0 | GCE run (200 000) | /SEL workaround; 155/69; 1; FAIL x2 (/SEL never high) |
| IrDA SIR | lib (seg_bits) | tx 17/28/1, rx 8/16/1, loop tx 13/25/1: all checked | fits 56 / 52 / 52 w, 2 | 0 | GCE run (120 000) | RX as-is, TX workaround; tx 31/24, rx 34/14; 1+1; RX PASS, TX FAIL x3 |
| HDQ host (direct) | lib (seg_bits, sent) | 207 / 450 / 4 checked | fits 470 w, 4 | 0 | GCE run (400 000) | hdq refused (anchor), hdq_wa 357/245; 1; hdq SKIP, wa PASS x2 |
| SIRC + 40 kHz | lib (seg_bits) | tx 60/158/1, rx 33/92/1 checked | fits 258 w, 2 (board_cells: Coding.cells, no core form) | 0 (full) | GCE run (10 300 000) | workaround; tx 189/108, rx 167/100; 1+1; to the cap |
| X10 tx (direct) | lib (seg_bits) | 128 / 348 / UNCHECKED (C1: an At from an Edges result) | fits 356 w, 8 | 0 [short] | GCE run (700 000) | x10 refused (anchor), wa 201 w; >8; x10 SKIP, wa FAIL |
| HART / Bell 202 | lib (soft_char) | tx 39/90/1, demod 9/13/1, rx 20/35/1 checked | fits 152 w, 3 | 0 | GCE run (4 700 000) | workaround; tx 774/282, demod 16/10, rx 38/18; 1+1+1; FAIL x4 |
| ISO 7816-3 reader | as-is | card_clock 4/8/1 checked; reader 196/451 UNCHECKED (C3: an item 52 cycles late, Rx_got+21) | REFUSED (9 slot entries > 8: C4) | 0 (full) | GCE run (3 500 000) | workaround; -/380; >8 jsc, 2 image; PASS |
| DP AUX source | as-is | 48 / 99 / UNCHECKED (C1) | fits 116 w, 8 | 0 | GCE run (100 000) | workaround; 862/271; 1; FAIL (reply 0xff) |
| LTC reader + gen | lib (Lib_async clock) | reader 137/373/1, gen 13/25/1 checked | read fits 381 w, 1; loop 415 w, 2 | 0 [short] | GCE run (900 000) | workaround; 503/197, 468/232; 1/1+1; FAIL x2 |
| POCSAG 512/1200 | ISA-HW gap (H1) | tx 70/119 UNCHECKED (item 2 cycles late, piece+3); rx 87/255 UNCHECKED (an IN 148 cycles past take's 128, Sync+0) | tx fits 129 w; rx fits 258 w; loop REFUSED (16 slot entries) | 0 (full: loop, bit errors, 1200/512 tx) | GCE run (300 000) | workaround; tx -/634, rx -/261; tx 1, rx >8; tx PASS, rx refused |
| LocoNet | lib (soft_char) | rx 44/76, tx 94/191 UNCHECKED (C2: state budget); at the default budget (100 000): rx 1 slot checked, tx still UNCHECKED | REFUSED (16 slot entries; 9 at the default budget: C4) | 0 (full) | GCE run (1 200 000) | workaround; rx 373/183, tx 151/94; 1+1; FAIL x2 |
| BACnet MS/TP | lib (Lib_async 32-bit) | 487 / 963 / UNCHECKED (C2) | fits 983 w, 8 | 0 (full and short) | GCE run (800 000) | workaround; -/724; 2-4; FAIL (DE 123 late) |
| PECI originator | as-is | 102 / 239 / UNCHECKED (an At_t met 108 cycles late, go+112) | fits 242 w, 8 | 0 | GCE run (200 000) | workaround; -/540; >8 (refused); n/a |
| CPPM decoder + servos | core gap (K1, H2) | decoder 71/144 UNCHECKED (C2); servo_gen(6): no core version | REFUSED (cppm_board: servo_gen; cppm_board6: 7 port pins > 6, 9 slot entries) | 0 (old interpreter only: SKIP) | GCE run (2 600 000, CPPM_SERVOS=6): old reference (no core version) | decoder as-is; dec 315/84, gen6 244/118; 1+1; FAIL |
| AS-i slave (direct) | as-is | 63 / 142 / 4 checked | fits 165 w, 4 | 0 | GCE run (700 000) | interp only (lanes); -; -; SKIP |

Dual's trace lines ("core NAME board FAIL uio0 ...") compare against the
old interpreter's wire and are not bench failures: peci, loconet, iso7816,
hdq differ in timing by design (the core form starts or answers at other
cycles; the benches' own checks pass). pocsag_tx_board and hx711 show
"final status: want busy, got stopped" after a host stop (below).

### HX711 case 2 (host stop during a Wait)

Not settled by an e2e run (none run locally). Evidence: in the core bench
(Dual) a host stop of a thread blocked in a Wait leaves the OLD
interpreter's thread "busy" (pocsag_tx_board and hx711_board: "want busy,
got stopped"): the old model defers the stop to the Wait's end. The
core's barrel clears run_t at the stop write (barrel.ml). The e2e host
(e2e/rtl.ml) starts and writes through [when_idle]: it polls the status
until not running, at most idle_polls = 200 times, then goes on. 5 729
cycles / 200 = 28.6 cycles a poll, a serial status read: case 2's lateness
is the e2e host exhausting its 200 polls, i.e. the status it reads keeps
"running" after the stop (the RTL's status bit, or a stop that lands
late), not the program. A/B to settle it: (A) log each poll's status word
and cycle in when_idle (host_ev) and rerun case 2; (B) make the e2e stop
wait for the stop's own write-ack and then poll once. If (A) shows
"running" for all 200 polls the RTL's status (or stop) is the cause.

### Pitfalls met (for the next porter)

- A hunting word's result is the n reads AFTER its match (tport hs), not
  the pattern: POCSAG's decoder took the sync's low half one word late
  and never synced until this was read.
- `<>:`, `==:` and `>>:`, `<<:` share OCaml's comparison precedence
  level (left associative): `R b <>: R crc >>: 8` is `(R b <>: R crc) >>: 8`,
  always 0 (PECI's FCS checks never failed). Parenthesize shifts.
- An At put is two items (the delay and the item), and a hold segment
  put while a long Seg runs ended it (K4): wait for a long segment's end
  by time before Lib_misc.sent.
- `H4_SHORT=` (empty) counts as set (Sys.getenv_opt).

Changed outside dsl/core/boards/heldout and list4.txt / set4.md: only
dsl/core/lib_misc.ml (the set 4 section at its end, the table below). No
compiler, core.ml, Core_interp, ISA or RTL change.

## Gaps by layer

Each gap: the layer, what it blocks, an A/B fix (A the smaller).

Core (core.ml semantics):
- K1 no state shared between processes: a process's registers are its
  own and its FIFOs go to the host. Blocks CPPM's servo generator (it
  reads the decoder's %shared channel times). A: a process-to-process
  FIFO (chan with a peer instead of the host: the decoder pushes, the
  generator pops each frame). B: shared registers (a named reg written by
  one process, read by others: needs an arbitration rule in core.ml).
- K2 one port a pin (Core.Wiring): a second process on a pin has no port,
  so it reads in software. Blocks nothing outright, costs hart_rx and
  loconet_rx a software UART (Lib_misc.soft_char: a char a block chain,
  slots and the state budget). A: a read-only port on a pin another
  port drives (the read_from net already exists for coders). B: let one
  od port carry both directions for two processes (port sharing).
- K3 an Edges port reports a spurious edge right after load (Core_interp,
  x10's zero-crossing): worked around by delay 16 + Abort after Config.
  A: specify the first edge (none before the first change after Config)
  in core.ml and check Core_interp/RTL agree. B: leave it, document it
  in Lib_misc.edges.
- K4 (finding, not a gap) a hold segment put while a long Seg runs ended
  that Seg at once in Core_interp (loconet's BREAK ran 6 bits, not 15,
  until [sent] came after a timed wait). Worth checking against tport
  (the queued-item rule is documented for repeating words only).

Compiler / schedule check:
- C1 an At from an Edges port's result (a stamped edge plus constants)
  is not followable: x10 (zero-crossing bursts), dp_source (the sync's
  end). A: track an Edges result as a Stamp-like value in Core_time. B:
  a bounded-register rule for At (T = result + const within a window).
- C2 the state budget (CT_BUDGET 20 000 here; at the default 100 000
  loconet_rx checks at 1 slot (308 s), cppm_decoder ran past 900 s): loconet rx/tx, cppm decoder, bacnet, and nearly iso.
  A: a coarser abstraction for 32-bit software clocks (Lib_async's
  sync/add32 loops dominate the states). B: per-block summaries.
- C3 schedule misses found: iso7816 reader (an item 52 cycles late at
  Rx_got+21), pocsag tx (2 cycles, a 2048-cycle piece chain), pocsag rx
  (an IN 148 cycles after its Get, take's window 128), peci (an At_t 108
  cycles late). The benches pass; the check's worst case does not. A:
  per board, more slack (fewer statements between the Get and the next
  Put). B: Core_time's bound on take (128) per port rate.
- C4 an UNCHECKED process is counted at 8 slots, so any 2-process board
  with one is REFUSED at R5 (iso7816, loconet, pocsag loop). A: fix C1-C3
  per board; B: let the image use the run-at-8 Core_interp result.

ISA / HW:
- H1 a run-time Rate phase or Seg length is at most 4095 cycles (PCFG's
  12-bit count, no run-time tick): POCSAG RX at the standard rates
  (512 and 1200 bit/s: 117 187 and 50 000 cycles a bit; the core RX
  takes div <= 8190); TX done by segment chains. PECI's quarter q <= 800
  (also the At_t 2^15 window). A: a run-time tick select (the constant
  path's 16/256 multiples) in PCFG. B: a 16-bit run-time phase.
- H2 6 ports at R5: CPPM's 8 servos (and servo_gen6's 6 outputs + the
  decoder's input = 7). A: lanes for push-pull outputs (4 pins a port). B: more ports.
- H3 the coder's aux pin (apm, bchip's ck route) has no core name: AS-i
  uses two ports a direction (4 ports for one slave). A: name the aux pin
  in core.ml's Wiring. B: leave it (fits at 4 slots).

## Library functions added (set 4 sections at the end of the file)

| name | file | what | users |
|---|---|---|---|
| `segs pn l` | dsl/core/lib_misc.ml | the Puts of one symbol's segments (each length 1..65535, core.ml's exact Seg) | hdq, irda, sirc, x10 (through seg_bits) |
| `seg_bits ?msb ~pre pn ~v ~cnt n ~zero ~one` | dsl/core/lib_misc.ml | a pulse alphabet: the blocks sending the low n bits of a register, each bit a list of segments | irda (tx), hdq, sirc, x10 |
| `sent pn level` | dsl/core/lib_misc.ml | wait until a port's items have ended (the double Taken: Put returns at the command stage) | hdq, iso7816, dpaux, pocsag, loconet, bacnet, peci |
| `soft_char ~name ~pin ~fall ~t ~w ~n ~bit ~bits` | dsl/core/lib_misc.ml | a character read without a port (Pin at each bit's middle, At_t steps of <= 30 000 from the start fall's stamp) | hart_rx, loconet_rx |

## ISA evidence (corerep "ops" and "candidates", per instance)

```
ops asi_board asi_slave: ADD=3 AND=9 ANDN=2 AT=4 BEQI=5 BNEI=4 BNZ=2 CMP=7 EVT=1 EXT=5 IN=4 JMP=2 LD=7 LDI=1 LDX=4 MOV=8 OR=8 OUT=6 PABORT=2 PAR=3 PCFG=13 POP=1 PUSH=2 SET=5 SETT=5 SHR=10 ST=4 TIME=1 WAIT=3 XOR=11
ops cppm_board cppm_decoder: ADD=3 ADDT=1 AND=1 BNC=7 BNEI=8 BNZ=2 CMP=11 EXT=10 IN=1 JMP=11 LD=22 LDI=8 MOV=16 OR=1 PCFG=1 PUSH=2 SET=2 SHL=1 ST=28 SUB=4 TIME=3 WAIT_deadline=1
ops cppm_board6 cppm_decoder: ADD=3 ADDT=1 AND=1 BNC=7 BNEI=8 BNZ=2 CMP=11 EXT=10 IN=1 JMP=11 LD=22 LDI=8 MOV=16 OR=1 PCFG=1 PUSH=2 SET=2 SHL=1 ST=28 SUB=4 TIME=3 WAIT_deadline=1
ops board dp_source: ADD=2 ADDT=5 AND=3 AT=1 BEQI=3 BLTUI=1 DONE=1 DRV=3 EXT=4 FAIL=2 IN=3 JMP=3 LD=11 LDI=9 MOV=1 OR=1 OUT=10 PABORT=3 PCFG=12 POP=1 PUSH=1 SETT=1 SHL=1 SHR=1 ST=6 SUB=2 WAIT=4 WAIT_deadline=3 WAIT_two_events=1
candidates board dp_source: WAIT_two_events=1
ops irda_board irda_tx: AND=4 BEQI=1 BNEI=2 DONE=1 EXT=1 JMP=2 LD=1 LDI=4 OR=1 OUT=3 PCFG=3 POP=1 SHL=1 SHR=1 SUB=2
ops irda_board irda_rx: ADD=1 AND=1 BEQI=1 EXT=2 IN=1 JMP=2 LD=1 OUT=1 PCFG=3 PUSH=2 ST=1
ops irda_board_loop irda_tx_loop: AND=3 BEQI=1 BNEI=1 EXT=1 JMP=2 LD=1 LDI=4 OR=1 OUT=3 PCFG=3 POP=1 SHL=1 SHR=1 ST=1 SUB=1
ops irda_board_loop irda_rx: ADD=1 AND=1 BEQI=1 EXT=2 IN=1 JMP=2 LD=1 OUT=1 PCFG=3 PUSH=2 ST=1
ops irda_board_inv irda_tx_loop: AND=3 BEQI=1 BNEI=1 EXT=1 JMP=2 LD=1 LDI=4 OR=1 OUT=3 PCFG=3 POP=1 SHL=1 SHR=1 ST=1 SUB=1
ops irda_board_inv irda_rx: ADD=1 AND=1 BEQI=1 EXT=2 IN=1 JMP=2 LD=1 OUT=1 PCFG=3 PUSH=2 ST=1
ops bacnet_board mstp_master: ADD=41 ADDT=20 AND=19 AT=8 BC=1 BEQI=24 BLTUI=1 BNC=15 BNEI=11 BNZ=7 BZ=1 CMP=42 CRC=30 DRV=4 EVT=1 EXT=47 IN=11 JMP=30 LD=116 LDI=107 MOV=22 OR=52 OUT=89 PABORT=8 PCFG=9 POP=7 PUSH=10 SET=18 SETT=14 SHL=49 SHR=4 ST=68 SUB=12 TIME=21 WAIT=22 WAIT_deadline=12 XOR=10
ops board hart_tx: ADD=7 ADDT=2 AND=9 BEQI=1 BNEI=2 BZ=1 CMP=1 DONE=1 DRV=1 EXT=1 JMP=3 LD=12 LDI=7 LDX=6 OR=2 OUT=5 PAR=1 PCFG=3 POP=1 SHL=3 SHR=1 ST=12 SUB=3 WAIT=4 XOR=1
ops board hart_demod: ADDT=2 DRV=2 JMP=2 PCFG=4 WAIT=2 WAIT_deadline=1
ops board hart_rx: ADD=3 ADDT=1 AND=3 BNEI=2 EXT=3 JMP=1 LDI=1 OR=2 PAR=1 PCFG=1 PUSH=1 RDP=2 SETT=3 SHL=2 SHR=1 ST=1 SUB=1 TIME=1 WAIT=5
ops board_cells hart_demod: ADDT=2 DRV=2 JMP=2 PCFG=4 WAIT=2 WAIT_deadline=1
ops board_cells hart_rx: ADD=3 ADDT=1 AND=3 BNEI=2 EXT=3 JMP=1 LDI=1 OR=2 PAR=1 PCFG=1 PUSH=1 RDP=2 SETT=3 SHL=2 SHR=1 ST=1 SUB=1 TIME=1 WAIT=5
ops loconet_board loconet_rx: ADD=3 ADDT=1 AND=6 BEQI=3 BNEI=5 BZ=1 CMP=4 EXT=7 JMP=8 LD=2 LDI=8 MOV=1 OR=3 PCFG=1 PUSH=2 RDP=2 SET=3 SETT=2 SHL=3 SHR=1 ST=1 SUB=1 TIME=1 WAIT=5 XOR=2
ops loconet_board loconet_tx: ADD=14 ADDT=4 AND=11 AT=1 BC=1 BEQI=2 BLTUI=1 BNC=2 BNEI=4 BZ=2 CMP=8 DRV=2 EXT=3 JMP=10 LD=12 LDI=22 LDX=1 MOV=7 OFF=1 ON=1 OR=4 OUT=18 PABORT=2 PCFG=3 POP=3 PSTAT=2 PUSH=2 SET=3 SETT=6 SHL=4 ST=7 STX=1 SUB=6 TIME=4 WAIT=12 WAIT_deadline=2 XOR=3
ops ltc_read_board ltc_reader: ADD=10 ADDT=1 AND=6 BC=4 BEQI=4 BNC=2 BNEI=4 BNZ=6 CMP=17 IN=1 JMP=8 LD=108 LDI=21 MOV=12 OR=26 PCFG=1 PUSH=24 SET=5 SHL=22 SHR=22 ST=58 SUB=7 TIME=3 WAIT_deadline=1
ops ltc_loop_board ltc_generator: AND=1 JMP=1 LDI=2 MOV=1 OR=1 OUT=5 PAR=1 PCFG=4 POP=4 SHL=1 XOR=4
ops ltc_loop_board ltc_reader: ADD=10 ADDT=1 AND=6 BC=4 BEQI=4 BNC=2 BNEI=4 BNZ=6 CMP=17 IN=1 JMP=8 LD=108 LDI=21 MOV=12 OR=26 PCFG=1 PUSH=24 SET=5 SHL=22 SHR=22 ST=58 SUB=7 TIME=3 WAIT_deadline=1
ops board card_clock: ADDT=1 JMP=1 LDI=1 OUT=1 PCFG=3 WAIT=1
ops board reader: ADD=4 ADDT=15 AND=21 BEQI=27 BNC=1 BNEI=20 CMP=9 DBNZ=3 DRV=7 EXT=18 FAIL=7 IN=4 JMP=44 LD=77 LDI=42 MOV=2 OR=8 OUT=8 PAR=4 PCFG=23 POP=3 PUSH=6 SET=8 SHL=4 ST=56 SUB=7 WAIT=13 WAIT_deadline=2 XOR=8
ops board_anchored card_clock: ADDT=1 JMP=1 LDI=1 OUT=1 PCFG=3 WAIT=1
ops board_anchored reader: ADD=4 ADDT=15 AND=21 BEQI=27 BNC=1 BNEI=20 CMP=9 DBNZ=3 DRV=7 EXT=18 FAIL=7 IN=4 JMP=44 LD=77 LDI=42 MOV=2 OR=8 OUT=8 PAR=4 PCFG=23 POP=3 PUSH=6 SET=8 SHL=4 ST=56 SUB=7 WAIT=13 WAIT_deadline=2 XOR=8
ops peci_board peci_originator: ADD=10 ADDT=5 AND=8 AT=2 BC=5 BEQI=4 BNC=6 BNEI=1 BNZ=2 BZ=1 CMP=17 CRC=5 DBNZ=1 DONE=1 DRV=3 FAIL=13 IN=3 JMP=7 LD=43 LDI=12 MOV=4 OUT=9 PABORT=3 PCFG=8 POP=1 PUSH=1 SET=3 SETT=5 SHL=4 SHR=5 ST=26 SUB=4 TIME=4 WAIT=7 WAIT_deadline=2 XOR=4
ops x10_board x10_tx: ADD=7 ADDT=1 AND=9 AT=3 BEQI=4 BNEI=6 EXT=39 IN=2 JMP=4 LD=41 LDI=20 LDX=1 MOV=18 OR=56 OUT=6 PABORT=3 PCFG=4 POP=1 SETT=7 SHL=57 SHR=19 ST=9 SUB=8 WAIT=5 XOR=18
ops hdq_board hdq_host: ADD=18 ADDT=7 AND=17 AT=6 BEQI=7 BNEI=12 BNZ=1 CMP=1 DONE=3 DRV=4 EXT=9 FAIL=3 IN=5 JMP=8 LD=17 LDI=111 OR=7 OUT=104 PABORT=8 PCFG=23 SETT=16 SHL=7 SHR=12 ST=7 SUB=12 TIME=6 WAIT=14 WAIT_deadline=5
ops hx711_board hx711_reader: ADDT=3 AND=1 BNEI=2 DONE=2 DRV=3 IN=10 JMP=3 LD=4 OUT=6 PCFG=13 POP=1 PUSH=4 ST=1 WAIT=5
ops psx_board psx_host: ADD=1 ADDT=5 AND=2 BEQI=1 BNEI=3 BNZ=1 CMP=1 DONE=1 DRV=4 EXT=2 FAIL=2 IN=4 JMP=3 LD=9 LDI=6 OUT=4 PCFG=12 PUSH=2 SHL=1 ST=11 WAIT=2 WAIT_deadline=3
ops pocsag_tx_board pocsag_tx: ADD=1 ADDT=2 AND=6 BC=1 BEQI=5 BNC=1 BNEI=6 CMP=3 CRC=3 DONE=1 DRV=3 EXT=4 FAIL=1 JMP=9 LD=8 LDI=14 MOV=4 OR=5 OUT=4 PAR=2 PCFG=3 POP=2 SET=1 SHL=6 SHR=5 ST=8 SUB=6 WAIT=4 XOR=1
ops pocsag_rx_board pocsag_rx: ADD=3 AND=8 BC=1 BEQI=13 BNC=2 BNEI=4 BNZ=2 CMP=12 CRC=3 DRV=1 EXT=10 FAIL=3 IN=5 JMP=8 LD=40 LDI=34 LDX=1 MOV=2 OR=18 OUT=7 PABORT=1 PAR=2 PCFG=3 PUSH=12 SET=7 SHL=14 SHR=10 ST=24 SUB=1 XOR=4
ops pocsag_loop_board pocsag_tx: ADD=1 ADDT=2 AND=6 BC=1 BEQI=5 BNC=1 BNEI=6 CMP=3 CRC=3 DONE=1 DRV=3 EXT=4 FAIL=1 JMP=9 LD=8 LDI=14 MOV=4 OR=5 OUT=4 PAR=2 PCFG=3 POP=2 SET=1 SHL=6 SHR=5 ST=8 SUB=6 WAIT=4 XOR=1
ops pocsag_loop_board pocsag_rx: ADD=3 AND=8 BC=1 BEQI=13 BNC=2 BNEI=4 BNZ=2 CMP=12 CRC=3 DRV=1 EXT=10 FAIL=3 IN=5 JMP=8 LD=40 LDI=34 LDX=1 MOV=2 OR=18 OUT=7 PABORT=1 PAR=2 PCFG=3 PUSH=12 SET=7 SHL=14 SHR=10 ST=24 SUB=1 XOR=4
ops board sirc_tx: ADD=7 ADDT=2 AND=9 BEQI=6 BLTUI=3 BNEI=2 BNZ=1 CMP=1 DONE=1 DRV=1 EXT=2 JMP=8 LD=12 LDI=41 OR=1 OUT=33 PCFG=3 SHL=4 SHR=2 ST=11 SUB=4 WAIT=4
ops board sirc_rx: ADD=2 ADDT=9 AND=4 BNEI=3 DBNZ=4 EXT=2 JMP=19 LD=6 LDI=9 OR=7 PUSH=7 SHL=4 SHR=6 ST=3 WAIT=3 WAIT_deadline=4
ops board_cells sirc_rx: ADD=2 ADDT=9 AND=4 BNEI=3 DBNZ=4 EXT=2 JMP=19 LD=6 LDI=9 OR=7 PUSH=7 SHL=4 SHR=6 ST=3 WAIT=3 WAIT_deadline=4
```

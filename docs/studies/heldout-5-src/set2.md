# Held-out set 2 on the core (R5)

Set 2 is the 16 protocols of docs/studies/heldout-2-src. For mdb, sdi12,
dht22, pt2262 and knx the benches are the dsl/heldout lang-ext rewrites.
Every protocol except USB FS has a core board in
dsl/core/boards/heldout/ (`heldout2.ml`). Each board keeps the old process
names and host names (Core_barrel.matches), so the old bench runs it
through Dual. Its verdict comes from the core. Its "core ... PASS/FAIL"
lines compare pins against the old interpreter and are informational.

Runs: `probe/mk.sh` + build + `-core` (CHIP_PKG=R5, CT_BUDGET=20000
unless noted) + the bench on Core_interp, one process at a time. RTL e2e
was run locally for microwire only (5 min). Everything else is "e2e: GCE
run" with the caps in probe/list2.txt. No library functions were added.

## Table

Category is the lowest layer that needed a change or a workaround:
as-is (core + existing lib), lib, core gap (core language / compiler /
checker / tooling), ISA-HW gap. OLD is heldout-2.md (barrel checker
estimate / compiled words, slots, speed).

| protocol | category | core stmts / words | slots | image R5 | Core_interp | RTL e2e | OLD |
|---|---|---|---|---|---|---|---|
| Microwire 93C46 | as-is | 79 / 131 | 2 checked | fits 155 w | 0 failures | local: FAIL (harness race, `host start microwire_controller.read #4`): GCE run, cap 400k | 64/53 w, 2 slots, 2 MHz only by pausing SK |
| DHT22 | core gap | host 58/126, sensor 41/77 | 1 + 1 checked | fits 146 + 84 | 1 failure (min_interval across idle) | GCE, 2.1M, `DHT22_MIN_INTERVAL_US=2900` | 94/71 w, 1+1 |
| RC-5 + 36 kHz | as-is | tx 49/104, rx 22/126 | 1 + 1 checked | fits 287 w | 0 failures (PASS 15.7M cycles) | GCE, 17M | 118/67 tx, 118/51 rx; RX couldn't run on the port |
| HD44780 4-bit | ISA-HW gap (worked around) | 243 / 461 | UNCHECKED: state budget | fits 549 w, 8 slots | 0 failures | GCE, 2M | 366/161 w, 1 slot |
| Quadrature + index | as-is | v1 38/123, lean 22/77, fast 152/370, quiet 112/282 | v1, lean 1 checked; fast, quiet UNCHECKED: state budget | all fit (126, 80, 373, 285 w) | 0 failures (1 MHz edges, all 4 variants) | GCE, 1.8M | 39–513 / 19–166 w; 0.43–0.88 MHz of 1 MHz |
| MIPI RFFE | ISA-HW gap | 42 / 102 | 8 checked (2+4) | fits 111 w | 0 failures at 2+4 (10 MHz); 3 failures at 2+2 / 2+3 | GCE, 400k, `RFFE_HIGH=4` | 139/76 w, 15 MHz (58% of 26) |
| PDM mic | ISA-HW gap (stereo) | raw 6/10, left 21/70, right 21/68 | 1, 4, 4 checked | raw, mono fit; stereo REFUSED: slot entries 8 > 7 | 0 failures | GCE, 400k | 121/40 w; mono wrong, stereo impossible |
| Commodore IEC | core gap (one driver per pin; bench on 3 chips) | controller 109/257, device 97/208 | 1 + 1 checked | fit 275 + 221; one-chip loop REFUSED | 0 failures (session 618302 cycles) | GCE, 700k | 372/197 w, 1+1 |
| MDB | as-is | vmc 80/213, periph 85/210 | UNCHECKED: state budget | fit 230 + 217 w | 0 failures (vmc PASS 957528) | GCE, 1.2M | 290/162, 435/204 w |
| SDI-12 | as-is | recorder 125/270, sensor 146/412 | 4 + 4 checked (CT_BUDGET=100000) | fits 741 w, 8 slots | 0 failures | GCE, 60M | 506/222, 327/157 w |
| KNX TP1 | ISA-HW gap (2 devices on a chip) | 225 / 609 each | UNCHECKED: state budget | two instances REFUSED: channels 10 > 6, program 1220 > 1024; one fits | 0 failures (no_ack PASS 4329984) | GCE, 4.5M | 2482/797 w, 1 slot |
| PT2262 / EV1527 | as-is | enc 33/170, 35/212, 33/102; sym 71/164; soft 276/546 | enc 1 checked each; decoders UNCHECKED: state budget | all fit (527, 169, 551 w) | 0 failures (PASS 44.4M) | GCE, 50M | 680/306 w decoder |
| PROFIBUS DP | ISA-HW gap (slot entries) | slave 269/804, master 43/167 | slave 8 checked (CT_BUDGET=100000), master 4 checked | REFUSED: slot entries 12 > 8 (the bench master + slave; the slave alone fits) | 0 failures (turnaround 111 cycles) | GCE, 200k | 2062/955 w, 2 slots, 12 Mbaud |
| IO-Link COM3 | ISA-HW gap (loop bench) | master 204/593, device 80/380 | UNCHECKED: state budget / device phase b unbounded | master fits 617 w; loop REFUSED: slot entries 16 > 8 | 0 failures | GCE, 300k | 1589/619 w |
| cJTAG OScan1 | ISA-HW gap (worked around) | 252 / 576 | UNCHECKED: At_t deadline 5 cycles late at 8 slots | fits 594 w | 0 failures | GCE, 250k | 782/496 w, 2 slots, ~3.2 MHz with pauses |
| USB FS | core gap (tooling) | no FS board (registry: Usb_ls's 440/884 answers) | - | - | not run | - | fails at 5 cycles/bit; 1.5 Mbit/s at 40 |

Counts: as-is 6 (microwire, rc5, quad_enc, mdb, sdi12, pt2262), lib 0,
core gap 3 (dht22, cbm_iec, usb_fs), ISA-HW gap 7 (hd44780, rffe, pdm,
knx, profibus, iolink, cjtag). Core_interp: 14 of 15 benches pass (dht22
fails 1; USB FS not run). RTL e2e: 0 run to the end locally (microwire
FAIL from the harness race), 15 for GCE.

UNCHECKED means the image runs the instance at 8 slots, so the "slot
entries" refusals for IO-Link and SDI-12 at budget 20000
come from the checker's state budget, not from the protocol. SDI-12
checks at 4 + 4 with the default budget and then fits. PROFIBUS's slave
checks at 8 slots with budget 100000, so its refusal is real: the bench
pairs the slave with a master on one chip.

## Gaps by layer

### Core (language / compiler / checker / tooling)

1. **Schedule check state budget**, the most widespread. 10 instances are
   UNCHECKED for budget alone at 20000: hd44780, quad fast/quiet, mdb x2,
   knx, pt2262 sym/soft, iolink master (sdi12 and the profibus slave
   check with 100000). An UNCHECKED instance costs 8 slot entries, so it
   blocks images that might otherwise fit (iolink loop 16 > 8). Blocked:
   the IO-Link loop.
   - A: a larger default budget with state merging on equal (pc, port
     windows).
   - B: a per-thread "assume slots k" that checks only the k it is given.
2. **Run-time interval across idle time**: a held entry's length is an
   image constant, and a thread's time is 16 bits within one transaction.
   Blocked: DHT22's host min_interval, so the bench sets the board
   constant (1 failure).
   - A: a held entry whose length is a register (load at arm).
   - B: a free-running 32-bit chip clock readable by Stamp.
3. **One driver per pin**: the old bench put the controller and a device
   on one chip's same pins. Blocked: the IEC loop on one chip, so the
   bench is now on 3 chips (docs/studies/heldout-2-src/cbm_iec_test.ml
   changed).
   - A: allow two ports on one pin when both are open-drain (wired-AND).
   - B: keep the rule and document it as a board wiring rule.
4. **Registry shadow**: Registry.lookup takes the first entry with the
   process name and matching host names, and Usb_ls's `usb_device` has the
   same names as the FS board. Blocked: USB FS (not written). FS would
   also need the coder's usb stuffing (Linecoder.usb exists in hw/coder
   but no board uses it) at 5 cycles/bit.
   - A: key the registry by (board, process).
   - B: the probe lists boards first.
5. **Checker cannot follow derived T**: a T from an `If` (a max) or a
   12-bit register without a known lower bound is rejected. It was worked
   around in PROFIBUS: T = stamp + 80 + an 11-bit register, with tsdr <=
   1900 by `require`. The cost is the turnaround, now 111 cycles (old 71).
   cJTAG needed `require ~hi` on half_period.
   - A: track ranges through `If` assignments.
   - B: a `max` op the checker models.
6. **core.ml doc vs the port**: core.ml's `start_on` comment says "from
   idle". The port (Tport, rev-tport 3) starts every queued RX word on
   its own edge, hunted from the previous word's last read. RC-5's second
   word lost a cell until it used `start_on:Both`. Fix: the comment.
7. **A Wait right after a soft-flag write sees the old entry level** (a
   1–2 cycle cascade delay). This made quad_enc spin in zero time. The
   board waits 2 cycles after each write (`settle`) and 4 at start (pads
   2 late).
   - A: Core_interp / checker flag a Level wait on an entry whose flag
     source was written in the same cycle.
   - B: document it.

### ISA / hardware

1. **Slot entries 8 per image**: stereo PDM (8 > 7: 1P keeps one free),
   PROFIBUS slave (8, checked) + master (4), IO-Link loop (with core gap
   1).
2. **Channels 6 / program 1024 per chip**: two KNX devices (10 channels,
   1220 words). One device fits.
3. **Pin input delay (a read sees the pad 2 cycles late)**: RFFE's slave
   drives 1 cycle after the rise, so reads shift a bit at 2+2 and 2+3.
   10 MHz (2+4) is the limit, against the standard's 26 and the old 15.
   Fix: a read point programmable earlier, or a 1-cycle input path.
4. **TX lanes words have no ISA form**: HD44780 writes the nibble as DB5..7
   segments plus a 1-bit DB4 word, read back. It works, with more words
   and PCFGs (120).
5. **uo pins are not readable / no per-bit OE**: cJTAG can't Clock_in on
   its own TCKC, so it is Clock_out with a read word per packet. The
   clock rests between packets (pauses, as the old).
6. **Counter entries 4 per chip**: SDI-12 recorder lost its 87 ms marking
   entry (unneeded: every way into Retry is within 16.67 ms of activity).
7. **Long Seg costs an OUT per 65535 cycles** (PT2262's 45 ms sync lows).
   It fits after the encoder used equal pieces in a loop.

## ISA evidence (corerep ops / candidates per instance)

Candidate-op uses: WAIT_two_events in iec_device (1), sdi12 sensor (1),
knx_device (3 each), usb_device (Usb_ls, 1). No other candidate fired.

microwire:

```
ops microwire microwire_controller: ADD=6 ADDT=9 AND=2 BC=1 BEQI=4 BLTUI=1 BNC=1 BNEI=5 CMP=4 DONE=3 DRV=7 FAIL=2 IN=5 JMP=9 LD=11 LDI=4 MOV=5 OR=3 OUT=9 PCFG=16 PUSH=2 SET=2 SETT=2 ST=1 SUB=4 TIME=2 WAIT=9 WAIT_deadline=2
```

dht22:

```
ops dht22_host dht22_host: ADD=3 ADDT=13 AND=4 BEQI=2 BNEI=1 BZ=1 CMP=1 DONE=1 DRV=1 EVT=2 EXT=4 FAIL=6 JMP=9 LD=1 LDI=18 MOV=2 OR=6 OUT=15 PCFG=5 SHL=6 SHR=4 ST=5 SUB=1 WAIT=4 WAIT_deadline=11
ops dht22_sensor dht22_sensor: ADD=5 ADDT=1 AND=3 AT=1 BC=1 BEQI=1 BNEI=3 CMP=1 DRV=1 EXT=2 JMP=4 LD=8 LDI=15 MOV=1 OUT=9 PCFG=5 SETT=1 SHL=2 SHR=3 ST=2 SUB=2 TIME=2 WAIT=4
```

rc5:

```
ops rc5 rc5_tx: AND=8 BEQI=2 BNEI=2 EXT=4 JMP=2 LD=3 LDI=31 MOV=1 OR=5 OUT=28 PCFG=3 POP=2 SHL=5 SHR=1 ST=2 SUB=3 XOR=2
ops rc5 rc5_rx: AND=1 BEQI=1 BNEI=1 CMP=1 EXT=26 IN=2 JMP=4 LD=6 LDI=7 MOV=1 ON=1 OR=26 OUT=2 PABORT=1 PCFG=7 PUSH=3 SET=1 SHL=24 ST=8 WAIT=1 XOR=2
```

hd44780:

```
ops hd44780 lcd_controller: ADD=7 ADDT=13 AND=7 BC=1 BEQI=25 BLTUI=1 BNC=3 BNEI=7 BNZ=1 CMP=7 DBNZ=1 DONE=4 DRV=68 EVT=1 EXT=42 FAIL=3 IN=11 JMP=31 LD=16 LDI=25 LDX=1 MOV=10 OUT=11 PCFG=120 POP=1 PUSH=1 SET=2 SETT=2 SHL=2 ST=14 SUB=7 TIME=2 WAIT=14
```

quad_enc:

```
ops quad_quiet quad_fast_quiet: ADD=16 ADDT=5 AND=13 BC=1 BEQI=20 BNC=4 BNEI=20 CMP=5 EVT=12 FAIL=1 JMP=38 LD=41 LDI=9 MOV=4 PCFG=10 PUSH=12 RDP=24 SETT=4 ST=26 SUB=4 TIME=4 WAIT=5 XOR=4
ops quad_enc quad_decoder: ADD=5 ADDT=2 AND=8 BC=1 BEQI=9 BNC=1 BNEI=1 CMP=2 FAIL=1 JMP=9 LD=30 LDI=3 MOV=1 PCFG=8 PUSH=5 RDP=6 SETT=1 ST=18 SUB=1 TIME=1 WAIT=2 WAIT_deadline=1 XOR=7
ops quad_lean quad_lean: ADD=3 ADDT=3 AND=5 BC=1 BEQI=6 BNC=1 CMP=4 FAIL=1 JMP=9 LD=11 MOV=1 PCFG=8 PUSH=1 RDP=6 SET=2 SETT=1 ST=7 SUB=1 TIME=1 WAIT=3 WAIT_deadline=1 XOR=1
ops quad_fast quad_fast: ADD=24 ADDT=5 AND=21 BC=1 BEQI=20 BNC=4 BNEI=28 CMP=5 EVT=12 FAIL=1 JMP=38 LD=65 LDI=17 MOV=4 PCFG=10 PUSH=28 RDP=24 SETT=4 ST=42 SUB=4 TIME=4 WAIT=5 XOR=4
```

rffe:

```
ops rffe rffe_master: AND=6 BEQI=1 BNEI=6 DONE=1 EXT=1 FAIL=1 IN=4 JMP=6 LD=19 LDI=6 OR=6 OUT=12 PAR=4 PCFG=4 POP=2 PUSH=1 SHL=5 ST=10 SUB=3 XOR=4
```

pdm:

```
ops pdm_raw pdm_raw_proc: IN=1 JMP=1 OUT=2 PCFG=5 PUSH=1
ops pdm_mono pdm_left: ADD=7 AND=6 BNEI=1 IN=1 JMP=1 LD=21 OUT=2 PCFG=5 PUSH=1 SHL=1 SHR=4 ST=15 SUB=5
ops pdm_stereo pdm_left: ADD=7 AND=6 BNEI=1 IN=1 JMP=1 LD=21 OUT=2 PCFG=5 PUSH=1 SHL=1 SHR=4 ST=15 SUB=5
ops pdm_stereo pdm_right: ADD=7 AND=6 BNEI=1 IN=1 JMP=1 LD=21 OUT=2 PCFG=3 PUSH=1 SHL=1 SHR=4 ST=15 SUB=5
```

cbm_iec:

```
ops iec_controller controller: ADDT=21 AND=1 BEQI=6 BNEI=3 DBNZ=6 DONE=1 DRV=16 EXT=6 FAIL=2 IN=1 JMP=24 LD=11 LDI=61 OR=1 OUT=51 PCFG=9 POP=1 PUSH=1 SHL=1 ST=10 WAIT=17 WAIT_deadline=7
ops iec_device device: ADDT=10 AND=3 BEQI=4 BNEI=6 CMP=5 DBNZ=2 DRV=16 EVT=1 EXT=8 IN=2 JMP=12 LD=19 LDI=36 OFF=1 ON=3 OR=2 OUT=27 PABORT=2 PCFG=6 POP=1 PUSH=2 SET=5 SHL=1 ST=15 WAIT=14 WAIT_deadline=4 WAIT_two_events=1
candidates iec_device device: WAIT_two_events=1
```

mdb:

```
ops mdb_vmc mdb_vmc: ADD=6 ADDT=19 AND=9 BEQI=3 BNEI=3 BNZ=1 BZ=1 CMP=2 DBNZ=8 DONE=3 DRV=2 EXT=6 FAIL=5 IN=2 JMP=21 LD=19 LDI=26 LDX=1 MOV=3 OR=6 OUT=7 PABORT=2 PCFG=14 POP=2 PUSH=1 SHL=6 ST=16 STX=2 SUB=2 WAIT=13 WAIT_deadline=2
ops mdb_peripheral mdb_peripheral: ADD=7 ADDT=15 AND=9 BEQI=4 BLTUI=1 BNEI=4 BNZ=1 BZ=2 CMP=3 DBNZ=6 EXT=10 IN=3 JMP=28 LD=18 LDI=28 LDX=1 MOV=4 OR=14 OUT=5 PCFG=8 POP=2 PUSH=12 SHL=4 ST=8 STX=1 WAIT=9 WAIT_deadline=3
```

sdi12:

```
ops sdi12 recorder: ADD=9 ADDT=14 AND=4 BC=1 BEQI=5 BLTUI=1 BNC=1 BNEI=7 BNZ=1 CMP=5 DBNZ=7 DONE=2 DRV=3 EXT=15 FAIL=3 IN=4 JMP=28 LD=23 LDI=23 MOV=5 OR=14 OUT=3 PABORT=6 PAR=5 PCFG=14 POP=6 PUSH=6 SET=2 SETT=2 SHL=9 SHR=6 ST=21 SUB=3 TIME=2 WAIT=5 WAIT_deadline=5
ops sdi12 sensor: ADD=18 ADDT=17 AND=8 AT=2 BC=2 BEQI=8 BNC=6 BNEI=6 CMP=15 CRC=2 DBNZ=6 DRV=3 EXT=32 IN=2 JMP=29 LD=35 LDI=35 MOV=4 OFF=5 ON=6 OR=29 OUT=11 PABORT=4 PAR=11 PCFG=17 POP=4 PUSH=1 SET=7 SETT=6 SHL=21 SHR=2 ST=26 SUB=8 TIME=3 WAIT=18 WAIT_deadline=2 WAIT_two_events=1
candidates sdi12 sensor: WAIT_two_events=1
```

knx:

```
ops knx knx_device#1: ADD=20 ADDT=10 AND=30 AT=1 BC=1 BEQI=13 BLTUI=1 BNC=3 BNEI=30 BNZ=4 BZ=2 CALL=13 CMP=16 DBNZ=5 DRV=1 EXT=22 IN=3 JMP=51 LD=133 LDI=48 LDX=3 OR=18 OUT=11 PABORT=3 PAR=5 PCFG=11 POP=2 PSTAT=3 PUSH=7 RET=4 SET=6 SETT=5 SHL=19 ST=80 STX=1 TIME=1 WAIT=6 WAIT_deadline=4 WAIT_two_events=3 XOR=10
candidates knx knx_device#1: WAIT_two_events=3
ops knx knx_device#2: ADD=20 ADDT=10 AND=30 AT=1 BC=1 BEQI=13 BLTUI=1 BNC=3 BNEI=30 BNZ=4 BZ=2 CALL=10 CMP=16 DBNZ=5 DRV=2 EXT=22 IN=3 JMP=51 LD=133 LDI=49 LDX=3 OR=18 OUT=9 PABORT=2 PAR=5 PCFG=13 POP=2 PSTAT=2 PUSH=7 RET=4 SET=6 SETT=5 SHL=19 ST=80 STX=1 TIME=1 WAIT=6 WAIT_deadline=4 WAIT_two_events=3 XOR=10
candidates knx knx_device#2: WAIT_two_events=3
```

pt2262:

```
ops pt2262_enc encoder_rf_a: AND=5 BEQI=2 BNEI=5 CMP=1 EXT=3 JMP=2 LD=3 LDI=68 OR=2 OUT=66 PCFG=3 POP=2 SET=1 SHL=2 SHR=2 SUB=3
ops pt2262_enc encoder_rf_b: AND=5 BEQI=2 BNEI=5 CMP=1 EXT=3 JMP=2 LD=3 LDI=89 OR=2 OUT=87 PCFG=3 POP=2 SET=1 SHL=2 SHR=2 SUB=3
ops pt2262_enc encoder_rf_c: AND=5 BEQI=2 BNEI=5 CMP=1 EXT=3 JMP=2 LD=3 LDI=34 OR=2 OUT=32 PCFG=3 POP=2 SET=1 SHL=2 SHR=2 SUB=3
ops pt2262_sym sym_decoder: ADD=1 ADDT=18 AND=9 BEQI=6 BNEI=7 CMP=4 DBNZ=2 EXT=4 JMP=33 LD=6 LDI=18 MOV=2 OR=7 PCFG=3 PUSH=2 SET=4 SHL=6 SHR=4 ST=8 WAIT=2 WAIT_deadline=16 XOR=2
ops pt2262_soft decoder: ADD=47 AND=12 BC=20 BEQI=4 BLTUI=4 BNC=10 BNEI=9 BNZ=9 CMP=60 EXT=3 JMP=17 LD=93 LDI=25 MOV=63 OR=13 PCFG=3 PUSH=2 RDP=1 SET=21 SETT=8 SHL=16 SHR=12 ST=46 SUB=24 TIME=12 WAIT=2 WAIT_deadline=8 XOR=2
```

profibus:

```
ops profibus dp_slave: ADD=50 ADDT=3 AND=50 AT=6 BC=1 BEQI=35 BNC=6 BNEI=10 BNZ=1 BZ=3 CMP=25 DRV=6 EVT=1 EXT=55 FAIL=1 IN=3 JMP=29 LD=103 LDI=78 LDX=26 MOV=3 OR=74 OUT=18 PABORT=2 PAR=19 PCFG=9 POP=2 PUSH=35 SET=14 SETT=6 SHL=51 SHR=1 ST=36 STX=2 SUB=27 TIME=4 WAIT=7 XOR=2
ops profibus dp_master: ADD=6 ADDT=3 AND=8 BEQI=1 BNC=1 BNEI=2 CMP=3 DONE=2 DRV=2 EXT=21 FAIL=1 IN=3 JMP=3 LD=15 LDI=10 OR=20 OUT=11 PAR=11 PCFG=9 POP=1 PUSH=1 SET=2 SHL=20 ST=5 SUB=1 WAIT=4 XOR=1
```

iolink:

```
ops iolink iolink_master: ADD=25 ADDT=9 AND=42 BC=3 BEQI=3 BLTUI=3 BNC=7 BNEI=16 BNZ=5 CMP=25 DBNZ=2 DONE=1 DRV=15 EVT=1 EXT=21 FAIL=6 IN=4 JMP=30 LD=67 LDI=24 LDX=9 MOV=19 OR=30 OUT=9 PABORT=5 PAR=27 PCFG=59 POP=2 PUSH=1 RDP=1 SET=10 SETT=6 SHL=31 ST=29 STX=3 SUB=14 TIME=7 WAIT=9 WAIT_deadline=4 XOR=9
ops iolink_loop iolink_master: ADD=25 ADDT=9 AND=42 BC=3 BEQI=3 BLTUI=3 BNC=7 BNEI=16 BNZ=5 CMP=25 DBNZ=2 DONE=1 DRV=15 EVT=1 EXT=21 FAIL=6 IN=4 JMP=30 LD=67 LDI=24 LDX=9 MOV=19 OR=30 OUT=9 PABORT=5 PAR=27 PCFG=59 POP=2 PUSH=1 RDP=1 SET=10 SETT=6 SHL=31 ST=29 STX=3 SUB=14 TIME=7 WAIT=9 WAIT_deadline=4 XOR=9
ops iolink_loop iolink_device: ADD=9 AND=48 BC=1 BEQI=3 BNC=1 BNEI=1 BNZ=6 CMP=13 DRV=7 EXT=16 FAIL=2 IN=4 JMP=12 LD=61 LDI=17 LDX=7 OR=33 OUT=6 PABORT=4 PAR=36 PCFG=10 POP=1 PUSH=2 SET=5 SETT=2 SHL=33 SHR=4 ST=21 STX=3 SUB=2 TIME=2 WAIT=2 XOR=6
```

cjtag:

```
ops cjtag cjtag_dts: ADD=43 AND=8 BC=8 BEQI=2 BNC=7 BNEI=8 CMP=17 DONE=6 DRV=16 EXT=2 FAIL=15 IN=21 LD=88 LDI=45 MOV=31 OR=21 OUT=40 PCFG=40 POP=2 PUSH=4 SET=2 SETT=31 SHL=21 SHR=6 ST=22 SUB=6 TIME=31 WAIT=31 XOR=2
```

usb_fs (the Usb_ls board the registry returns, not FS):

```
ops usb_fs usb_device: ADD=12 ADDT=23 AND=39 AT=24 BEQI=39 BNEI=31 BNZ=4 CMP=16 CRC=6 DBNZ=3 DRV=22 EVT=6 EXT=40 IN=6 JMP=70 LD=63 LDI=169 LDX=2 ON=3 OR=23 OUT=70 PABORT=9 PCFG=12 POP=12 PUSH=14 SET=12 SETT=24 SHL=14 SHR=16 ST=44 STX=8 SUB=4 TIME=5 WAIT=5 WAIT_deadline=18 WAIT_two_events=1 XOR=15
candidates usb_fs usb_device: WAIT_two_events=1
```


## Library functions added

None.

## Changes outside dsl/core/boards/heldout

- docs/studies/heldout-2-src/*_test.ml and some *.ml: build at this tree
  (`open Dut`, `run ()`, no `~engines`, unused vars), cbm_iec_test.ml on 3
  chips.
- probe/mk.sh (the dsl/heldout t_NAME.ml layout), probe/corerep.ml
  (`report_ir` + `report`), probe/list2.txt, this file.

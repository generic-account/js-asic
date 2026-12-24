# Barrel ISA A/B: compiler numbers and recommendation

Follows docs/studies/barrel-study.md (§2 ISA, §3 per-protocol budget, §6 DSL path).

The pieces:
- Encodings: hw/src/bisa.ml.
- Back end: compile/barrel_code.ml, barrel_lower.ml, barrel_time.ml and barrel.ml.
- Report: `jsc -target barrel-a|barrel-b [-v] [-words NAME] [BOARD ...]`.
- Test: compile/test/test_barrel.ml.

**Recommendation: ISA A.** B packs 26% fewer words, but at 64 bits a word it needs 1.49× the program bits. It lowers the slot count in only 2 of 49 instances (can_node 3→2, mdio 8→4). It changes no board or combo resource fit. On the same SRAM bits, A fits more combos:
- 16 kbit (512x32 vs 256x64): A fits spi×2 + i2c×2 + ws2812×2 + 4 dshot and the i2c_pair board; B fits neither.
- 64 kbit (2048x32 vs 1024x64): A fits eth + can + uart×2 + i2c, 8 × usb and qspi + 8 slow; B fits none of them.

B also costs 2 ALUs and an RF with 4 reads and 2 writes. More slots are cheaper than wider words.

## 1. Encodings (bisa.ml)

**A: one op per 32-bit word, 6-bit opcode in bits 31:26.**

| format | fields |
|---|---|
| R | rd, ra, rb, aux16 |
| I | rd, ra, imm16 |
| M | rd, ra, ch, imm16 (LD/ST page offset, LDX, PUSH/POP) |
| B | ra, cc, imm8, target12 |
| P | r, port, n5, flags5 (oe mon arb cap last), rs, aux7 |
| W | src0, src1 (6-bit event sources), entry, target12 |

The ops:
- 19 ALU ops (ADD … SEL SET EXT INS BREV PAR).
- LDI, CRC (a 2-register CRC-32).
- LD, ST, LDX, PUSH, POP, CHK.
- OUT, IN (n bits, or a count in rs), PSTART (now / @T / on watch / hunt), PCFG, PSTAT, PABORT.
- TIME, SETT, ADDT (base T / now / stamp), DRV (@T), TSMP, RDP, EVT, SFLG.
- B cc, BEQI, BNEI, BLTUI, JMP, CALL (one level), RET, DONE, FAIL.
- WAIT src0, src1; ON entry, src, L; OFF.

**B: one 64-bit word holds two A words.** Slot X is bits 63:32 and must be compute class (ALU, LDI, SET, CRC, LD, ST, LDX, TIME, EVT, RDP, NOP). Slot Y is bits 31:0 and may hold any op. The pairing rules:
- Both slots read at the word's start.
- X and Y write different registers.
- Y reads no register X writes, except that a Y branch may read the flags X sets.
- At most one data-SRAM access per word.
- Only Y blocks or jumps; X retires with Y.

The compiler packs B words with a list scheduler per basic block (`Barrel_code.schedule`). The encoders and decoders round-trip every word of all 49 programs on both ISAs (checked in jsc and test_barrel).

**Port assumptions added to the study's port** (bisa.ml §2, marked "assumed"):
- 32-bit TX and RX bit FIFOs; OUT appends up to 16 bits.
- PSTART is queued one deep.
- The cap flag sends readback to the RX FIFO.
- IN returns a partial word at rx end, with P set.
- Per thread: 8 watch slots, 8 soft flags, a 2-entry timed-drive queue, TSMP.
- A send starts shifting once 16 bits are queued, or at a `last` OUT, or when the thread blocks.

Software does the rest:
- bit stuffing: CALLed put/get-bit subroutines with a sentinel bit;
- NRZI: prefix XOR;
- character framing;
- pulse symbols: DRV @T and TSMP.

## 2. Method

Lowering (barrel_lower.ml) works directly on dsl/src/ir.ml:
- frames become OUT/IN of up to 16 bits, plus the soft subroutines;
- timed steps become PCFG periods, ADDT/WAIT timers and DRV @T;
- transactions become POP/PUSH host-channel handshakes;
- machines become ON/OFF.

Registers are r0..r7 (16 bits). Vars live in the data page, and the hottest var words are promoted to registers. Two loop transforms keep code small:
- repeated constant bit runs become loops;
- runs of per-bit `branch`es with the same arms become a shift loop (NEC's 32 data bits).

Timing (barrel_time.ml) works per transfer:
- The worst path's ops between port events form a trace. Each op costs one issue, every ceil(8/k) cycles at k slots, plus a 4-cycle pipe.
- The trace is played against the FIFO model. A send's word is due at s0 + pos·P. A receive's read must come before (pos + 32)·P + sample.
- Our-clock lines pause rather than fail.
- **Slots** is the smallest k with no late word. For our clock, it is the smallest k with no pause.
- **op/bit** is the hottest window of ≥ 32 bits (the FIFO). **avail/need** gives that window's cycles: bits·P available against ops·ceil(8/k) needed at the slots found. The FIFO verdict, not the window, decides the slot count. A burst after a receive's last bit (hdlc_receiver) shows need > avail but fits.

Program bits count one copy per distinct process (instances share code; data is page-relative).

## 3. Per instance (49)

| board | instance | line | A words | A bits | A slots | A op/bit | A op/byte | A avail/need | B words | B bits | B slots | B op/bit | B avail/need | fit A / B |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| spi_pair | spi_target#1 | P=10 their clock | 22 | 704 | >8 | 0.31 | 2.5 | 160/9 | 21 | 1344 | >8 | 0.25 | 240/10 | slots > 8 |
| spi_pair | spi_target#2 | P=10 their clock | 22 | 704 | >8 | 0.31 | 2.5 | 160/9 | 21 | 1344 | >8 | 0.25 | 240/10 | slots > 8 |
| i2c_pair | i2c_node#1 | P=150 their clock | 316 | 10112 | 1 | 6.00 | 48.0 | 150/52 | 269 | 17216 | 1 | 4.00 | 150/36 | yes |
| i2c_pair | i2c_node#2 | P=150 their clock | 316 | 10112 | 1 | 6.00 | 48.0 | 150/52 | 269 | 17216 | 1 | 4.00 | 150/36 | yes |
| uart_proxy | receiver | P=16 period | 31 | 992 | 1 | 0.82 | 6.5 | 176/76 | 27 | 1728 | 1 | 0.55 | 176/52 | yes |
| uart_proxy | glitcher | - | 9 | 288 | 1 | - | - | - | 8 | 512 | 1 | - | - | yes |
| probe_and_can | swd_host | P=15 our clock | 121 | 3872 | >8 | 6.00 | 48.0 | 15/10 | 79 | 5056 | >8 | 5.00 | 15/9 | runs below top speed |
| probe_and_can | can_node | P=120 period | 1192 | 38144 | 3 | 11.00 | 88.0 | 3840/1060 | 828 | 52992 | 2 | 8.00 | 3840/1028 | yes |
| ethernet | eth_tx | P=6 period | 147 | 4704 | 1 | 0.50 | 4.0 | 192/132 | 116 | 7424 | 1 | 0.44 | 192/116 | yes |
| ethernet | eth_rx | P=6 period | 34 | 1088 | 1 | 0.31 | 2.5 | 192/84 | 23 | 1472 | 1 | 0.19 | 192/52 | yes |
| uart | transmitter | P=16 period | 14 | 448 | 1 | 0.91 | 7.3 | 176/84 | 10 | 640 | 1 | 0.64 | 176/60 | yes |
| uart | receiver | P=16 period | 31 | 992 | 1 | 0.82 | 6.5 | 176/76 | 27 | 1728 | 1 | 0.55 | 176/52 | yes |
| biss | encoder_master | P=12 our clock | 319 | 10208 | 1 | 2.00 | 16.0 | 12/20 | 236 | 15104 | 1 | 1.00 | 12/12 | yes |
| can_fd | can_fd_node | P=480 period | 1263 | 40416 | 1 | 44.00 | 352.0 | 480/356 | 878 | 56192 | 1 | 30.00 | 480/244 | yes |
| cec | cec_device | P=144000 pulses | 567 | 18144 | 1 | 12.00 | 96.0 | 1152000/772 | 440 | 28160 | 1 | 10.00 | 1152000/644 | yes |
| dali | controller | P=50000 period | 152 | 4864 | 1 | 0.56 | 4.4 | 450000/44 | 117 | 7488 | 1 | 0.44 | 450000/36 | yes |
| dali | monitor | P=50000 period | 11 | 352 | 1 | 0.19 | 1.5 | 1600000/52 | 9 | 576 | 1 | 0.12 | 1600000/36 | yes |
| dmx512 | transmitter | P=240 period | 38 | 1216 | 1 | 0.55 | 4.4 | 7920/148 | 25 | 1600 | 1 | 0.55 | 7920/148 | yes |
| dmx512 | receiver | P=240 period | 79 | 2528 | 1 | 0.30 | 2.4 | 2400/28 | 62 | 3968 | 1 | 0.20 | 2400/20 | yes |
| dshot | esc_driver#1..4 | P=100 pulses | 42 | 1344 | 1 | 8.00 | 64.0 | 1600/1028 | 33 | 2112 | 1 | 7.00 | 1600/900 | yes |
| dshot_bidir | esc_driver_bidir#1..4 | P=100 pulses | 130 | 4160 | 1 | 8.00 | 64.0 | 1600/1028 | 110 | 7040 | 1 | 7.00 | 1600/900 | yes |
| hdlc | hdlc_transmitter | P=30 their clock | 91 | 2912 | 2 | 7.19 | 57.5 | 960/924 | 66 | 4224 | 2 | 5.12 | 960/660 | yes |
| hdlc | hdlc_receiver | P=30 their clock | 99 | 3168 | 1 | 7.00 | 56.0 | 240/452 | 72 | 4608 | 1 | 6.00 | 240/388 | yes |
| i2s_slave, i2s_master | audio_rx | P=20 their clock | 46 | 1472 | 1 | 2.00 | 16.0 | 20/20 | 35 | 2240 | 1 | 2.00 | 20/20 | yes |
| i2s_slave, i2s_master | audio_tx | P=20 their clock | 71 | 2272 | 1 | 2.00 | 16.0 | 20/20 | 55 | 3520 | 1 | 2.00 | 20/20 | yes |
| i2s_master | audio_clocks | P=20 our clock | 69 | 2208 | 1 | 1.25 | 10.0 | 640/324 | 40 | 2560 | 1 | 0.78 | 640/204 | yes |
| ir_nec | ir_tx | P=526 period | 165 | 5280 | 1 | 1.00 | 8.0 | 1052/20 | 106 | 6784 | 1 | 1.00 | 1052/20 | yes |
| ir_nec | ir_rx | P=67500 pulses | 149 | 4768 | 1 | 6.00 | 48.0 | 2160000/1540 | 106 | 6784 | 1 | 4.00 | 2160000/1028 | yes |
| jtag | jtag_host | P=8 our clock | 248 | 7936 | >8 | 10.50 | 84.0 | 16/25 | 180 | 11520 | >8 | 8.00 | 16/20 | runs below top speed |
| lin | lin_node | P=2500 period | 1402 | 44864 | 1 | 1.12 | 9.0 | 100000/364 | 1115 | 71360 | 1 | 0.88 | 100000/284 | yes |
| mdio | mdio_controller | P=24 our clock | 90 | 2880 | 8 | 3.00 | 24.0 | 24/7 | 65 | 4160 | 4 | 2.00 | 24/8 | yes |
| modbus | master | P=200 period | 309 | 9888 | 1 | 1.18 | 9.5 | 6600/316 | 244 | 15616 | 1 | 1.00 | 6600/268 | yes |
| onewire | onewire_master | P=510 pulses | 883 | 28256 | 1 | 9.00 | 72.0 | 16320/2308 | 691 | 44224 | 1 | 7.00 | 4080/452 | yes |
| ps2 | keyboard_device | P=4800 our clock | 98 | 3136 | 1 | 4.00 | 32.0 | 14400/100 | 72 | 4608 | 1 | 3.67 | 14400/92 | yes |
| qspi | flash_reader | P=8 our clock | 67 | 2144 | 1 | 6.00 | 48.0 | 8/52 | 54 | 3456 | 1 | 5.00 | 8/44 | yes |
| sd | sd_host | P=16 our clock | 932 | 29824 | 1 | 6.00 | 48.0 | 32/100 | 605 | 38720 | 1 | 4.00 | 16/36 | yes |
| sent | sent_transmitter | P=180 period | 224 | 7168 | 1 | 3.44 | 27.5 | 5760/884 | 157 | 10048 | 1 | 2.67 | 2160/260 | yes |
| usb_ls | usb_device | P=40 period | 1619 | 51808 | 2 | 10.00 | 80.0 | 1280/1284 | 1250 | 80000 | 2 | 9.00 | 1280/1156 | yes |
| wiegand | wiegand_reader | - | 133 | 4256 | 1 | - | - | - | 112 | 7168 | 1 | - | - | yes |
| ws2812 | strip#1, #2 | P=75 pulses | 45 | 1440 | 1 | 8.00 | 64.0 | 2400/2052 | 38 | 2432 | 1 | 7.00 | 2400/1796 | yes |

The 40 distinct programs total A 11,375 words (364,000 bits) and B 8,471 words (542,144 bits). B's word count is 0.58–0.95 of A's.

The instances that don't fit:
- **spi_target (>8 slots on both):** the target decides 2 cycles after the command byte's last read (R = 2). That needs the study's split pass (§6), which isn't implemented.
- **swd_host and jtag_host:** our clock; they run, but below top speed at 8 slots (JTAG needs 25 cycles per 16-bit window at P=8).

## 4. Boards and combos (program bits against the SRAMs)

| board | threads | slots A/B | ports | clk | A bits | 512x32 | 1024x32 | 2048x32 | B bits | 256x64 | 512x64 | 1024x64 | resources (A; B) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| spi_pair | 2 | >8/>8 | 2 | 0 | 704 | yes | yes | yes | 1344 | yes | yes | yes | a thread > 8 slots |
| i2c_pair | 2 | 2/2 | 2 | 2 | 10112 | yes | yes | yes | 17216 | no | yes | yes | yes |
| uart_proxy | 2 | 2/2 | 1 | 0 | 1280 | yes | yes | yes | 2240 | yes | yes | yes | yes |
| probe_and_can | 2 | >8/>8 | 2 | 1 | 42016 | no | no | yes | 58048 | no | no | yes | swd below top speed |
| ethernet | 2 | 2/2 | 2 | 0 | 5792 | yes | yes | yes | 8896 | yes | yes | yes | yes |
| uart | 2 | 2/2 | 2 | 0 | 1440 | yes | yes | yes | 2368 | yes | yes | yes | yes |
| dali | 2 | 2/2 | 2 | 0 | 5216 | yes | yes | yes | 8064 | yes | yes | yes | yes |
| dmx512 | 2 | 2/2 | 2 | 0 | 3744 | yes | yes | yes | 5568 | yes | yes | yes | yes |
| dshot | 4 | 4/4 | 0 | 0 | 1344 | yes | yes | yes | 2112 | yes | yes | yes | yes |
| dshot_bidir | 4 | 4/4 | 4 | 0 | 4160 | yes | yes | yes | 7040 | yes | yes | yes | yes |
| hdlc | 2 | 3/3 | 2 | 0 | 6080 | yes | yes | yes | 8832 | yes | yes | yes | yes |
| i2s_slave | 2 | 2/2 | 2 | 0 | 3744 | yes | yes | yes | 5760 | yes | yes | yes | yes |
| i2s_master | 3 | 3/3 | 3 | 1 | 5952 | yes | yes | yes | 8320 | yes | yes | yes | yes |
| ir_nec | 2 | 2/2 | 1 | 0 | 10048 | yes | yes | yes | 13568 | yes | yes | yes | yes |
| ws2812 | 2 | 2/2 | 0 | 0 | 1440 | yes | yes | yes | 2432 | yes | yes | yes | yes |

| combo (the study's 13) | threads | slots A/B | ports | clk | A bits | 512x32 | 1024x32 | 2048x32 | B bits | 256x64 | 512x64 | 1024x64 | resources (A; B) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| jtag + uart x2 + 4 dshot | 7 | >8/>8 | 4 | 1 | 10720 | yes | yes | yes | 16000 | yes | yes | yes | jtag below top speed |
| 4 dshot_bidir | 4 | 4/4 | 4 | 0 | 4160 | yes | yes | yes | 7040 | yes | yes | yes | yes |
| 8 uart tx | 8 | 8/8 | 8 | 0 | 448 | yes | yes | yes | 640 | yes | yes | yes | yes |
| 8 dshot | 8 | 8/8 | 0 | 0 | 1344 | yes | yes | yes | 2112 | yes | yes | yes | yes |
| eth + can + uart x2 + i2c | 6 | 8/7 | 6 | 1 | 55488 | no | no | **yes** | 81472 | no | no | **no** | yes |
| swd + can + usb + dmx x2 | 5 | >8/>8 | 5 | 1 | 97568 | no | no | no | 143616 | no | no | no | swd below top speed |
| i2s_slave + can_fd + usb + ws2812 x2 | 6 | 7/7 | 4 | 0 | 97408 | no | no | no | 144384 | no | no | no | yes |
| 8 x can | 8 | 24/16 | 8 | 0 | 38144 | no | no | yes | 52992 | no | no | yes | slots 24; slots 16 |
| 8 x usb | 8 | 16/16 | 8 | 0 | 51808 | no | no | yes | 80000 | no | no | no | slots 16 |
| qspi + 8 slow | 9 | 9/9 | 9 | 4 | 55136 | no | no | yes | 85440 | no | no | no | threads 9; slots 9; ports 9 |
| sd + uart x2 + i2c x2 + onewire + ps2 + ir x2 | 9 | 9/9 | 9 | 4 | 82816 | no | no | no | 120704 | no | no | no | threads 9; slots 9; ports 9 |
| spi x2 + i2c x2 + ws2812 x2 + 4 dshot | 10 | >8/>8 | 4 | 2 | 13600 | yes | yes | yes | 23104 | no | yes | yes | threads 10; spi |
| eth + 8 others | 10 | >8/>8 | 9 | 2 | 112736 | no | no | no | 166464 | no | no | no | threads 10; ports 9 |

The rows to read:
- **eth + can + uart×2 + i2c** is the only combo that changes between A and B. It fits on A at 2048x32 (+121k µm², study §7). On B it does not fit even at 1024x64.
- **Two mixed combos are blocked by program size on both ISAs.** swd + can + usb + dmx×2 is ~97k bits on A and i2s_slave + can_fd + usb + ws2812×2 ~97k. CAN, CAN FD, USB and LIN are 1.2–1.6k A words each.
- **Where the size goes:**
  - CAN and LIN are dominated by data-page LD/ST traffic (can_node: 160 LD, 105 ST; lin_node: 315 LD, 130 ST), because state vars spill out of 8 registers.
  - USB is dominated by unrolled software NRZI and stuffing (201 XOR, 170 SHR).
  - These are compiler issues, not ISA issues. Each affects A and B alike.
- **8 × can and 8 × usb** fail on slots (CAN needs 3 on A and 2 on B; USB needs 2), as §3 predicts.

## 5. Checker plan (dsl/src/proto.ml)

The language does not change; only the cost model and the deadline rule do.

1. **A target parameter.** `Proto.check ~model` takes `Engine` (today) or `Barrel { isa; slots }`. A build without one keeps today's rules. The board check takes per-instance slots, or searches k = 1..8 and reports the smallest that passes.
2. **Costs become instruction counts × slot spacing.** `own_work`, `ops`, `gap_cost` and `lead` count ops per item, not engine cycles. The table to use is the one the lowering emits:
   - a field: 1 LD + 1 OUT per 16-bit word (+ EXT/SHL for splits);
   - a constant: LDI + OUT;
   - a CRC: 1 CRC op per byte;
   - a stuffed bit: a CALL plus the subroutine's per-bit path (~8–10);
   - a char: ~6;
   - a branch: test + 1;
   - a pulse bit: ~8.

   The cycles are ops·ceil(8/k), plus a pipe of 4 at the first word. For B, a factor of ~0.75 (measured 0.58–0.95) or the same list schedule. The compiler keeps the checker honest, as it does today with "real counts against the checker's estimates": barrel.ml has each transfer's real event trace, and a DIFF wherever the checker's estimate is below the real cost.
3. **The per-bit deadline becomes a per-word deadline with the port buffer.** `in_time cost room` with `room` one bit's slack becomes the FIFO rule from barrel_time.ml, fed by the `gaps` walk. The walk already yields the cycles before each item's first bit; it now yields (bits, ops) events instead:
   - a send's word at bit position pos is due at s0 + pos·P, where s0 is when 16 bits are queued;
   - a receive's read must come before (pos + 32)·P + sample;
   - our clock pauses (a warning with the slowdown), it is not an error.

   The rules that go away are the bit-unit queue of 2 (`queued`), `frame_start`'s lead and the per-bit `room`. `round_trip` stays for readback on our clock.
4. **Decision points.** A branch on bits just read, whose next bit is due within R cycles, needs ops·ceil(8/k) + 4 ≤ R. It is an error naming the slots it would need (spi_target: R = 2). The split pass from study §6 is the fix, and the message should suggest it.
5. **Resources.** `summary` adds needs per instance: slots, ports, clock blocks (≤ 4), watches (≤ 8), soft flags (≤ 8), ~on (≤ 4) and program words for A/B. A board fails when it has more than 8 threads, Σ slots > 8, more than 8 ports, or a program too big for the SRAM chosen.
6. **Order of work.** Start with the FIFO rule over today's walk, using the barrel_time.ml simulate code as the reference. Then the op table. Then the DIFF against barrel.ml in jsc, with a rule that every board's estimate must be ≥ the real cost. No first version of the checker is written yet.

## 6. Open items

- **The spi_target split pass** (study §6): the only period/their-clock instance over 8 slots.
- **Code size:**
  - load CSE and a register allocator that keeps state vars across items (CAN, LIN);
  - a per-bit NRZI loop in USB instead of the unrolled one;
  - outlining identical arms.
- **A barrel ISA simulator** to run the generated code against the interpreter's board tests (the timing here is a model of the code, not a run of it). After that, integration with hw/src/bdecode.ml and tport.ml once those land.
- **Soft flags** mirror `var != 0` of a watched var's low word. Conditions that need a var's value (`x == 3`) in a watch slot need SFLG of the computed condition. That is not done, and I have not checked which boards' watched conditions are more than a non-zero test.

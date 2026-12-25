# Barrel ISA A/B: compiler numbers and recommendation

Follows docs/studies/barrel-study.md (§2 ISA, §3 per-protocol budget, §6 DSL path).

The pieces:
- Encodings: hw/src/bisa.ml.
- Back end: compile/barrel_code.ml, barrel_lower.ml, barrel_opt.ml, barrel_outline.ml, barrel_time.ml and barrel.ml; barrel_check.ml checks the code transforms.
- Report: `jsc -target barrel-a|barrel-b [-v] [-where] [-noopt] [-words NAME] [BOARD ...]`. `-where` breaks each program's words down by the construct that emitted them. `-noopt` skips the machine-level clean-up and the outliner.
- Test: compile/test/test_barrel.ml.

**Recommendation: ISA A.** B packs 24% fewer words (0.60–0.96 of A), but at 64 bits a word it needs 1.5× the program bits. It lowers the slot count in only 3 of 49 instances (swd_host 4→2, can_node 3→2, mdio 8→4). It changes no board or combo resource fit. On the same SRAM bits, A fits more combos:
- 16 kbit (512x32 vs 256x64): A fits spi×2 + i2c×2 + ws2812×2 + 4 dshot; B does not.
- 64 kbit (2048x32 vs 1024x64): A fits swd + can + usb + dmx×2, i2s_slave + can_fd + usb + ws2812×2 and sd + uart×2 + i2c×2 + onewire + ps2 + ir×2; B fits none of the three.

B also costs 2 ALUs and an RF with 4 reads and 2 writes. More slots are cheaper than wider words.

**Size and speed since the first numbers (§3a):**
- Every instance fits a 1024x32 program SRAM. The largest is lin_node at 1012 words.
- The 35 distinct programs went from 11,114 A words to 8,380 (−25%).
- Every board fits 1024x32. At 2048x32, every combo fits except eth + 8 others (2438 words; it also needs 10 threads and 9 ports).
- spi_target fits 1 slot at top speed (the receive split). jtag_host fits 1 slot at top speed. swd_host fits 4 slots (2 for reads) at top speed.

**Rev 2 (§7):** the compiler now targets the real port (tport.ml: one
16-bit item plus one ahead, no FIFO). The 49 instances come to 10,348
words and 79 slots (>8 counted as 9). Of the rev-2 additions, DBNZ, PCFGI
and clock-out are kept. The fused channel ops are measured but marginal.
The line-code table is kept for coverage; it saves no words on the 49 as
placed.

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

Registers are r0..r7 (16 bits). That is all of them: the RTL register file (hw/src/barrel.ml) has 8 words per thread (4 latch pairs), and bisa's register fields are 3 bits wide. Vars live in the data page; var words are promoted to registers by a search (below). Two loop transforms keep code small:
- repeated constant bit runs become loops;
- runs of per-bit `branch`es with the same arms become a shift loop (NEC's 32 data bits).

What the lowering also does now:
- **Shared bit subroutines.** Soft-bit subroutines (stuffing, NRZI, pulses) take the lowest free registers, so frames that use the same subroutine share one copy.
- **One block per error path.** One `~else_` block serves every use with the same steps, port, machine and `~on` depth.
- **Compare-and-branch.** `x == k` and `x < k` against a constant up to 255 use one op: BEQI, BNEI or BLTUI.
- **Aligned CRC pairs.** A wide CRC gets an aligned even/odd register pair. This fixes a latent bug: two unrelated temps were allocated before.
- **The receive split (study §6)** applies to a branch on the first bit of a field just read from their clock, MSB first. The field is read as IN 1, then the test (BEQI), then IN n−1 in each arm. In an arm that starts with a send of one host word, the late read comes after that word's OUT: the data goes out at the field's end while the test runs during its other bits.
- **The early clock** applies to a branch inside an our-clock send, on bits just read, where every path starts with a released bit: a read, or a skip such as a turnaround. That clock goes out before the test, and the test gets a bit time more. A read takes the captured bit as its first. A skip's bit is drained by an IN after the next OUT. An empty arm takes the item after the branch.
- **Released OUTs go first.** A send's released OUT (a read's clocks, a turnaround) goes before the IN just before it on the same port, if only register ops lie between and the RX FIFO can hold the captured bits that aren't read yet. The port keeps clocking while the thread waits for the IN.
- **Fresh transfers after a branch.** After a branch, a send continues the line only if every path that falls through leaves the same transfer open. Otherwise it starts afresh, with its setup. This fixes a latent bug: jtag's 1-bit scan path never set the scan port's period.

After lowering:
- **Barrel_opt** is a machine-level clean-up.
  - Value numbering over the flow graph: a register read takes the oldest register holding the same value, and a ST of the value its word already holds goes.
  - Dead-op removal, with flags and ~on targets in the liveness. At DONE and FAIL only the promoted registers stay live.
- **Barrel_outline** outlines repeated code off the timed paths.
  - It merges repeated tails into one copy reached by JMP.
  - It turns repeated straight runs into CALL subroutines. CALL has one level, so outlined code doesn't call.
  - Timed code stays in place: a transfer's ops, the ops that may continue a line, bit subroutines and the lost-arbitration copy. That keeps the timing traces true upper bounds: the transforms only remove ops from timed paths. No new op was needed in bisa.ml.
- **The promotion search.** Two strategies are tried and the better (slots, words) kept. The old rule promotes the k most-used words that still lower. A greedy pass keeps each candidate (up to 7 of the 16 most used) that doesn't worsen (slots, words). Both temp orders, round robin and lowest first, are tried.
- **The check.** Barrel_check runs the code as lowered and the code emitted (after Barrel_opt and Barrel_outline) on an ISA A interpreter, from every entry with 24 seeded input streams. It compares the logs of port, channel, timer and memory effects and the end state; test_barrel runs it on all 49 instances.

Timing (barrel_time.ml) works per transfer:
- The worst path's ops between port events form a trace. Each op costs one issue, every ceil(8/k) cycles at k slots, plus a 4-cycle pipe.
- The trace is played against the FIFO model. A send's word is due at s0 + pos·P. A receive's read must come before (pos + 32)·P + sample. A send's IN reads the oldest captured bits (cap OUTs). The receive split's late bits are read from where they were skipped.
- Our-clock lines pause rather than fail.
- **Caveat:** the gap ceil(8/k) is optimistic for k > 2. The RTL interlock (hw/src/barrel.ml) issues a thread at most once every 4 cycles, so 3–8 slots give the gap of 2 slots. That puts these counts out of reach on today's RTL: mdio at 8 slots, can_node at 3, swd_host's writes at 4, and the slot sums of combos that rely on them.
- **Slots** is the smallest k with no late word. For our clock, it is the smallest k with no pause.
- **op/bit** is the hottest window of ≥ 32 bits (the FIFO). **avail/need** gives that window's cycles: bits·P available against ops·ceil(8/k) needed at the slots found. The FIFO verdict, not the window, decides the slot count. A burst after a receive's last bit (hdlc_receiver) shows need > avail but fits.

Program bits count one copy per distinct process (instances share code; data is page-relative).

## 3. Per instance (49)

| board | instance | line | A words | A bits | A slots | A op/bit | A op/byte | A avail/need | B words | B bits | B slots | B op/bit | B avail/need | fit A / B |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| spi_pair | spi_target#1 | P=10 their clock | 26 | 832 | 1 | 0.25 | 2.0 | 80/20 | 25 | 1600 | 1 | 0.25 | 80/20 | yes |
| spi_pair | spi_target#2 | P=10 their clock | 26 | 832 | 1 | 0.25 | 2.0 | 80/20 | 25 | 1600 | 1 | 0.25 | 80/20 | yes |
| i2c_pair | i2c_node#1 | P=150 their clock | 262 | 8384 | 1 | 6.00 | 48.0 | 150/52 | 223 | 14272 | 1 | 4.00 | 150/36 | yes |
| i2c_pair | i2c_node#2 | P=150 their clock | 262 | 8384 | 1 | 6.00 | 48.0 | 150/52 | 223 | 14272 | 1 | 4.00 | 150/36 | yes |
| uart_proxy | receiver | P=16 period | 25 | 800 | 1 | 0.82 | 6.5 | 176/76 | 21 | 1344 | 1 | 0.55 | 176/52 | yes |
| uart_proxy | glitcher | - | 9 | 288 | 1 | - | - | - | 8 | 512 | 1 | - | - | yes |
| probe_and_can | swd_host | P=15 our clock | 111 | 3552 | 4 | 0.84 | 6.8 | 480/58 | 81 | 5184 | 2 | 0.66 | 480/88 | yes |
| probe_and_can | can_node | P=120 period | 893 | 28576 | 3 | 11.00 | 88.0 | 3840/1060 | 637 | 40768 | 2 | 8.00 | 3840/1028 | yes |
| ethernet | eth_tx | P=6 period | 132 | 4224 | 1 | 0.50 | 4.0 | 192/132 | 106 | 6784 | 1 | 0.44 | 192/116 | yes |
| ethernet | eth_rx | P=6 period | 33 | 1056 | 1 | 0.31 | 2.5 | 192/84 | 22 | 1408 | 1 | 0.19 | 192/52 | yes |
| uart | transmitter | P=16 period | 13 | 416 | 1 | 0.91 | 7.3 | 176/84 | 9 | 576 | 1 | 0.64 | 176/60 | yes |
| uart | receiver | P=16 period | 25 | 800 | 1 | 0.82 | 6.5 | 176/76 | 21 | 1344 | 1 | 0.55 | 176/52 | yes |
| biss | encoder_master | P=12 our clock | 260 | 8320 | 1 | 2.00 | 16.0 | 12/20 | 200 | 12800 | 1 | 1.00 | 12/12 | yes |
| can_fd | can_fd_node | P=480 period | 901 | 28832 | 1 | 41.00 | 328.0 | 480/332 | 651 | 41664 | 1 | 30.00 | 480/244 | yes |
| cec | cec_device | P=144000 pulses | 451 | 14432 | 1 | 12.00 | 96.0 | 1152000/772 | 335 | 21440 | 1 | 10.00 | 1152000/644 | yes |
| dali | controller | P=50000 period | 134 | 4288 | 1 | 0.56 | 4.4 | 450000/44 | 98 | 6272 | 1 | 0.44 | 450000/36 | yes |
| dali | monitor | P=50000 period | 11 | 352 | 1 | 0.19 | 1.5 | 1600000/52 | 9 | 576 | 1 | 0.12 | 1600000/36 | yes |
| dmx512 | transmitter | P=240 period | 32 | 1024 | 1 | 0.55 | 4.4 | 7920/148 | 23 | 1472 | 1 | 0.55 | 7920/148 | yes |
| dmx512 | receiver | P=240 period | 71 | 2272 | 1 | 0.30 | 2.4 | 2400/28 | 57 | 3648 | 1 | 0.20 | 2400/20 | yes |
| dshot | esc_driver#1 | P=100 pulses | 41 | 1312 | 1 | 8.00 | 64.0 | 1600/1028 | 33 | 2112 | 1 | 7.00 | 1600/900 | yes |
| dshot | esc_driver#2 | P=100 pulses | 41 | 1312 | 1 | 8.00 | 64.0 | 1600/1028 | 33 | 2112 | 1 | 7.00 | 1600/900 | yes |
| dshot | esc_driver#3 | P=100 pulses | 41 | 1312 | 1 | 8.00 | 64.0 | 1600/1028 | 33 | 2112 | 1 | 7.00 | 1600/900 | yes |
| dshot | esc_driver#4 | P=100 pulses | 41 | 1312 | 1 | 8.00 | 64.0 | 1600/1028 | 33 | 2112 | 1 | 7.00 | 1600/900 | yes |
| dshot_bidir | esc_driver_bidir#1 | P=100 pulses | 121 | 3872 | 1 | 8.00 | 64.0 | 1600/1028 | 102 | 6528 | 1 | 7.00 | 1600/900 | yes |
| dshot_bidir | esc_driver_bidir#2 | P=100 pulses | 121 | 3872 | 1 | 8.00 | 64.0 | 1600/1028 | 102 | 6528 | 1 | 7.00 | 1600/900 | yes |
| dshot_bidir | esc_driver_bidir#3 | P=100 pulses | 121 | 3872 | 1 | 8.00 | 64.0 | 1600/1028 | 102 | 6528 | 1 | 7.00 | 1600/900 | yes |
| dshot_bidir | esc_driver_bidir#4 | P=100 pulses | 121 | 3872 | 1 | 8.00 | 64.0 | 1600/1028 | 102 | 6528 | 1 | 7.00 | 1600/900 | yes |
| hdlc | hdlc_transmitter | P=30 their clock | 88 | 2816 | 2 | 7.19 | 57.5 | 960/924 | 65 | 4160 | 2 | 5.12 | 960/660 | yes |
| hdlc | hdlc_receiver | P=30 their clock | 78 | 2496 | 1 | 7.00 | 56.0 | 240/452 | 57 | 3648 | 1 | 6.00 | 240/388 | yes |
| i2s_slave | audio_rx | P=20 their clock | 45 | 1440 | 1 | 2.00 | 16.0 | 20/20 | 34 | 2176 | 1 | 2.00 | 20/20 | yes |
| i2s_slave | audio_tx | P=20 their clock | 69 | 2208 | 1 | 2.00 | 16.0 | 20/20 | 53 | 3392 | 1 | 2.00 | 20/20 | yes |
| i2s_master | audio_clocks | P=20 our clock | 62 | 1984 | 1 | 1.25 | 10.0 | 640/324 | 37 | 2368 | 1 | 0.78 | 640/204 | yes |
| i2s_master | audio_rx | P=20 their clock | 45 | 1440 | 1 | 2.00 | 16.0 | 20/20 | 34 | 2176 | 1 | 2.00 | 20/20 | yes |
| i2s_master | audio_tx | P=20 their clock | 69 | 2208 | 1 | 2.00 | 16.0 | 20/20 | 53 | 3392 | 1 | 2.00 | 20/20 | yes |
| ir_nec | ir_tx | P=526 period | 142 | 4544 | 1 | 1.00 | 8.0 | 1052/20 | 94 | 6016 | 1 | 1.00 | 1052/20 | yes |
| ir_nec | ir_rx | P=67500 pulses | 140 | 4480 | 1 | 6.00 | 48.0 | 2160000/1540 | 107 | 6848 | 1 | 4.00 | 2160000/1028 | yes |
| jtag | jtag_host | P=8 our clock | 248 | 7936 | 1 | 14.00 | 112.0 | 8/116 | 182 | 11648 | 1 | 10.00 | 8/84 | yes |
| lin | lin_node | P=2500 period | 1012 | 32384 | 1 | 1.12 | 9.0 | 100000/364 | 812 | 51968 | 1 | 0.90 | 100000/292 | yes |
| mdio | mdio_controller | P=24 our clock | 84 | 2688 | 8 | 0.42 | 3.4 | 792/18 | 62 | 3968 | 4 | 0.36 | 792/28 | yes |
| modbus | master | P=200 period | 274 | 8768 | 1 | 1.18 | 9.5 | 6600/316 | 220 | 14080 | 1 | 1.00 | 6600/268 | yes |
| onewire | onewire_master | P=510 pulses | 563 | 18016 | 1 | 9.00 | 72.0 | 16320/2308 | 444 | 28416 | 1 | 7.00 | 4080/452 | yes |
| ps2 | keyboard_device | P=4800 our clock | 91 | 2912 | 1 | 4.00 | 32.0 | 14400/100 | 68 | 4352 | 1 | 3.67 | 14400/92 | yes |
| qspi | flash_reader | P=8 our clock | 59 | 1888 | 1 | 6.00 | 48.0 | 8/52 | 48 | 3072 | 1 | 5.00 | 8/44 | yes |
| sd | sd_host | P=16 our clock | 792 | 25344 | 1 | 6.00 | 48.0 | 32/100 | 508 | 32512 | 1 | 4.00 | 32/68 | yes |
| sent | sent_transmitter | P=180 period | 198 | 6336 | 1 | 3.33 | 26.7 | 2160/324 | 151 | 9664 | 1 | 2.75 | 2160/268 | yes |
| usb_ls | usb_device | P=40 period | 873 | 27936 | 2 | 10.00 | 80.0 | 1280/1284 | 685 | 43840 | 2 | 9.00 | 1280/1156 | yes |
| wiegand | wiegand_reader | - | 94 | 3008 | 1 | - | - | - | 74 | 4736 | 1 | - | - | yes |
| ws2812 | strip#1 | P=75 pulses | 45 | 1440 | 1 | 8.00 | 64.0 | 2400/2052 | 38 | 2432 | 1 | 7.00 | 2400/1796 | yes |
| ws2812 | strip#2 | P=75 pulses | 45 | 1440 | 1 | 8.00 | 64.0 | 2400/2052 | 38 | 2432 | 1 | 7.00 | 2400/1796 | yes |

The 35 distinct programs total 8,380 A words, down from 11,114.

The slot results that changed:
- **spi_target (1 slot, was >8).** The target decides on the command's read bit 2 cycles after the byte's last read. With the receive split it decides after the first bit (IN 1, BEQI) and queues the first read byte. The other 7 bits are read after that, so there is room R = 70 cycles at P=10 (6 MHz). It costs 4 words.
- **jtag_host (1 slot at top speed, P=8, was >8).** Within a transfer the port never runs dry.
  - TCK pauses only between transfers: between bytes (POP, PUSH) and before the last bit, where TMS must rise after the read that confirms the bits before it went out. The DSL allows both pauses ("TCK can pause between bytes").
  - The old >8 came from a trace that joined the full-byte path to the last-bit path, and from the latent setup bug above.
- **swd_host (4 slots, read 2, at top speed P=15, was >8).**
  - The ACK test was the problem: after the ACK's last read, the next bit is due 1 cycle past the 4-cycle pipe.
  - The early clock sends the bit after ACK before the test. That bit is the first data bit of a read, or the turnaround of a write or a WAIT/FAULT. The read's clocks then run ahead of its INs.
  - A write needs 4 slots: 7 ops lie between the ACK and the first data word (the test, the parity init, LD, PAR, XOR, OUT) and must fit in 16 cycles.
  - On today's RTL (see the caveat in §2) that is 2 slots' speed. Writes then pause once per transfer, after the ACK, for a few cycles.

## 3a. Where the words went, and what changed

Baseline: the code at the start of this work (commit a3fcb23). After: the code now. Both are A words, from `jsc -target barrel-a`; `-noopt -where` shows the breakdown of the code as lowered.

What was found (the big programs, as lowered at the baseline):
- **lin_node (1402):** assignments 717 and data-page LD/ST 445. Its 24-bit adds ran out of temps, so few vars were promoted, and every var access was a LD or ST.
- **can_node / can_fd_node (1192 / 1263):** assignments 332, branches and jumps 249, LD/ST 265. Each `~else_` repeated its error block. Promotion failed on `packed := queued`, which ran out of temps.
- **usb_device (1619):** inline NRZI 360 and bit subroutines 230. The soft subroutines were keyed on their registers, so each frame got its own copy. A CRC inside the stuffed receive blocked promotion.
- **sd_host (932):** CRC 185, transfer setup 181, constant bits 171. The same CRC7/CRC16 and command framing appear in every command.
- **onewire_master (883):** assignments 198, plus duplicated timed tails.

What took the words out, in the order of the work (the first four together took the 35 programs from 11,114 words to 8,648):
1. Shared soft subroutines and one block per `~else_`. Most of usb's cut and part of can's.
2. The promotion search: greedy beside the old rule, both temp orders. Most of lin's cut.
3. Barrel_opt: value numbering, ST elision and DCE. Everywhere.
4. Barrel_outline: tails and CALL subroutines off the timed paths. Mostly sd, onewire, can and cec.
5. Fresh transfers after a branch, a correctness fix: jtag +20. onewire −76, because fewer of its ops count as timed and the outliner can reach them.
6. BEQI/BNEI/BLTUI for constant compares: −1–3% everywhere; lin −34, usb −21.
7. DONE/FAIL liveness, so temps die at a transaction's end: sd −31, modbus −19.

| board | instance | A words before | A words after | change | A slots before | A slots after |
|---|---|---|---|---|---|---|
| spi_pair | spi_target#1 | 22 | 26 | +18% | >8 | 1 |
| spi_pair | spi_target#2 | 22 | 26 | +18% | >8 | 1 |
| i2c_pair | i2c_node#1 | 316 | 262 | -17% | 1 | 1 |
| i2c_pair | i2c_node#2 | 316 | 262 | -17% | 1 | 1 |
| uart_proxy | receiver | 31 | 25 | -19% | 1 | 1 |
| uart_proxy | glitcher | 9 | 9 | +0% | 1 | 1 |
| probe_and_can | swd_host | 121 | 111 | -8% | >8 | 4 |
| probe_and_can | can_node | 1192 | 893 | -25% | 3 | 3 |
| ethernet | eth_tx | 147 | 132 | -10% | 1 | 1 |
| ethernet | eth_rx | 34 | 33 | -3% | 1 | 1 |
| uart | transmitter | 14 | 13 | -7% | 1 | 1 |
| uart | receiver | 31 | 25 | -19% | 1 | 1 |
| biss | encoder_master | 319 | 260 | -18% | 1 | 1 |
| can_fd | can_fd_node | 1263 | 901 | -29% | 1 | 1 |
| cec | cec_device | 567 | 451 | -20% | 1 | 1 |
| dali | controller | 152 | 134 | -12% | 1 | 1 |
| dali | monitor | 11 | 11 | +0% | 1 | 1 |
| dmx512 | transmitter | 38 | 32 | -16% | 1 | 1 |
| dmx512 | receiver | 79 | 71 | -10% | 1 | 1 |
| dshot | esc_driver#1 | 42 | 41 | -2% | 1 | 1 |
| dshot | esc_driver#2 | 42 | 41 | -2% | 1 | 1 |
| dshot | esc_driver#3 | 42 | 41 | -2% | 1 | 1 |
| dshot | esc_driver#4 | 42 | 41 | -2% | 1 | 1 |
| dshot_bidir | esc_driver_bidir#1 | 130 | 121 | -7% | 1 | 1 |
| dshot_bidir | esc_driver_bidir#2 | 130 | 121 | -7% | 1 | 1 |
| dshot_bidir | esc_driver_bidir#3 | 130 | 121 | -7% | 1 | 1 |
| dshot_bidir | esc_driver_bidir#4 | 130 | 121 | -7% | 1 | 1 |
| hdlc | hdlc_transmitter | 91 | 88 | -3% | 2 | 2 |
| hdlc | hdlc_receiver | 101 | 78 | -23% | 1 | 1 |
| i2s_slave | audio_rx | 48 | 45 | -6% | 1 | 1 |
| i2s_slave | audio_tx | 71 | 69 | -3% | 1 | 1 |
| i2s_master | audio_clocks | 69 | 62 | -10% | 1 | 1 |
| i2s_master | audio_rx | 48 | 45 | -6% | 1 | 1 |
| i2s_master | audio_tx | 71 | 69 | -3% | 1 | 1 |
| ir_nec | ir_tx | 165 | 142 | -14% | 1 | 1 |
| ir_nec | ir_rx | 149 | 140 | -6% | 1 | 1 |
| jtag | jtag_host | 248 | 248 | +0% | >8 | 1 |
| lin | lin_node | 1402 | 1012 | -28% | 1 | 1 |
| mdio | mdio_controller | 90 | 84 | -7% | 8 | 8 |
| modbus | master | 309 | 274 | -11% | 1 | 1 |
| onewire | onewire_master | 883 | 563 | -36% | 1 | 1 |
| ps2 | keyboard_device | 98 | 91 | -7% | 1 | 1 |
| qspi | flash_reader | 67 | 59 | -12% | 1 | 1 |
| sd | sd_host | 932 | 792 | -15% | 1 | 1 |
| sent | sent_transmitter | 224 | 198 | -12% | 1 | 1 |
| usb_ls | usb_device | 1619 | 873 | -46% | 2 | 2 |
| wiegand | wiegand_reader | 133 | 94 | -29% | 1 | 1 |
| ws2812 | strip#1 | 45 | 45 | +0% | 1 | 1 |
| ws2812 | strip#2 | 45 | 45 | +0% | 1 | 1 |

Where the words are now (`-where`, the largest):
- **lin_node 1012:** assignments 371, branches and jumps 201, tests 137; LD/ST 240.
- **can_fd_node 901 / can_node 893:** branches and jumps ~200, assignments ~160, CRC 64–83, constant bits ~80; LD/ST ~180.
- **usb_device 873:** branches and jumps 229, field sends 122, stuffing 74, NRZI 36; LDI 157.
- **sd_host 792:** CRC 185, constant bits 167, transfer setup 160.
- **onewire_master 563:** branches and jumps 171, assignments 88.

The rest is state vars that don't fit 8 registers (LD/ST is 20–25% of CAN and LIN) and branch-heavy control.

## 4. Boards and combos (program bits against the SRAMs)

| board | threads | slots A/B | ports | clk | A bits | 512x32 | 1024x32 | 2048x32 | B bits | 256x64 | 512x64 | 1024x64 | resources (A; B) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| spi_pair | 2 | 2/2 | 2 | 0 | 832 | yes | yes | yes | 1600 | yes | yes | yes | yes |
| i2c_pair | 2 | 2/2 | 2 | 2 | 8384 | yes | yes | yes | 14272 | yes | yes | yes | yes |
| uart_proxy | 2 | 2/2 | 1 | 0 | 1088 | yes | yes | yes | 1856 | yes | yes | yes | yes |
| probe_and_can | 2 | 7/4 | 2 | 1 | 32128 | no | yes | yes | 45952 | no | no | yes | yes |
| ethernet | 2 | 2/2 | 2 | 0 | 5280 | yes | yes | yes | 8192 | yes | yes | yes | yes |
| uart | 2 | 2/2 | 2 | 0 | 1216 | yes | yes | yes | 1920 | yes | yes | yes | yes |
| dali | 2 | 2/2 | 2 | 0 | 4640 | yes | yes | yes | 6848 | yes | yes | yes | yes |
| dmx512 | 2 | 2/2 | 2 | 0 | 3296 | yes | yes | yes | 5120 | yes | yes | yes | yes |
| dshot | 4 | 4/4 | 0 | 0 | 1312 | yes | yes | yes | 2112 | yes | yes | yes | yes |
| dshot_bidir | 4 | 4/4 | 4 | 0 | 3872 | yes | yes | yes | 6528 | yes | yes | yes | yes |
| hdlc | 2 | 3/3 | 2 | 0 | 5312 | yes | yes | yes | 7808 | yes | yes | yes | yes |
| i2s_slave | 2 | 2/2 | 2 | 0 | 3648 | yes | yes | yes | 5568 | yes | yes | yes | yes |
| i2s_master | 3 | 3/3 | 3 | 1 | 5632 | yes | yes | yes | 7936 | yes | yes | yes | yes |
| ir_nec | 2 | 2/2 | 1 | 0 | 9024 | yes | yes | yes | 12864 | yes | yes | yes | yes |
| ws2812 | 2 | 2/2 | 0 | 0 | 1440 | yes | yes | yes | 2432 | yes | yes | yes | yes |

| combo (the study's 13) | threads | slots A/B | ports | clk | A bits | 512x32 | 1024x32 | 2048x32 | B bits | 256x64 | 512x64 | 1024x64 | resources (A; B) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| jtag + uart x2 + 4 dshot | 7 | 7/7 | 4 | 1 | 10464 | yes | yes | yes | 15680 | yes | yes | yes | yes |
| 4 dshot_bidir | 4 | 4/4 | 4 | 0 | 3872 | yes | yes | yes | 6528 | yes | yes | yes | yes |
| 8 uart tx | 8 | 8/8 | 8 | 0 | 416 | yes | yes | yes | 576 | yes | yes | yes | yes |
| 8 dshot | 8 | 8/8 | 0 | 0 | 1312 | yes | yes | yes | 2112 | yes | yes | yes | yes |
| eth + can + uart x2 + i2c | 6 | 8/7 | 6 | 1 | 43456 | no | no | yes | 65152 | no | no | yes | yes |
| swd + can + usb + dmx x2 | 5 | 11/8 | 5 | 1 | 63360 | no | no | yes | 94912 | no | no | no | slots 11; yes |
| i2s_slave + can_fd + usb + ws2812 x2 | 6 | 7/7 | 4 | 0 | 61856 | no | no | yes | 93504 | no | no | no | yes |
| 8 x can | 8 | 24/16 | 8 | 0 | 28576 | no | yes | yes | 40768 | no | no | yes | slots 24; slots 16 |
| 8 x usb | 8 | 16/16 | 8 | 0 | 27936 | no | yes | yes | 43840 | no | no | yes | slots 16 |
| qspi + 8 slow | 9 | 9/9 | 9 | 4 | 41440 | no | no | yes | 64896 | no | no | yes | threads 9; slots 9; ports 9 |
| sd + uart x2 + i2c x2 + onewire + ps2 + ir x2 | 9 | 9/9 | 9 | 4 | 64896 | no | no | yes | 94336 | no | no | no | threads 9; slots 9; ports 9 |
| spi x2 + i2c x2 + ws2812 x2 + 4 dshot | 10 | 10/10 | 4 | 2 | 11968 | yes | yes | yes | 20416 | no | yes | yes | threads 10; slots 10 |
| eth + 8 others | 10 | 16/13 | 9 | 2 | 78016 | no | no | no | 117184 | no | no | no | threads 10; slots 16; ports 9; threads 10; slots 13; ports 9 |

The rows to read:
- **At 1024x32:**
  - Every board fits, including probe_and_can (1004 words; it needed 2048 before).
  - Seven combos fit: jtag + uart×2 + 4 dshot, 4 dshot_bidir, 8 uart tx, 8 dshot, 8 × can, 8 × usb, and spi×2 + i2c×2 + ws2812×2 + 4 dshot.
  - eth + can + uart×2 + i2c is 1358 words, almost all CAN.
- **At 2048x32:** every combo fits except eth + 8 others (2438 words). That combo also needs 10 threads and 9 ports.
- **Combos that fail on resources, not size:**
  - 8 × can and 8 × usb fail on slots: 3 and 2 a thread.
  - swd + can + usb + dmx×2 needs 11 slots (swd 4 + can 3 + usb 2 + 2).
  - qspi + 8 slow, sd + 8 and spi×2 + … fail on threads, ports or slots.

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
4. **Decision points.** A branch on bits just read, whose next bit is due within R cycles, needs ops·ceil(8/k) + 4 ≤ R. It is an error naming the slots it would need (spi_target: R = 2). The fixes the compiler now applies should be modelled the same way: the receive split for their clock, and the early clock for our clock (§2).
5. **Resources.** `summary` adds needs per instance: slots, ports, clock blocks (≤ 4), watches (≤ 8), soft flags (≤ 8), ~on (≤ 4) and program words for A/B. A board fails when it has more than 8 threads, Σ slots > 8, more than 8 ports, or a program too big for the SRAM chosen.
6. **Order of work.** Start with the FIFO rule over today's walk, using the barrel_time.ml simulate code as the reference. Then the op table. Then the DIFF against barrel.ml in jsc, with a rule that every board's estimate must be ≥ the real cost. No first version of the checker is written yet.

## 6. Open items

- **barrel_time's gap model against the RTL interlock** (§2 caveat). Either the model uses max(4, ceil(8/k)), or the RTL lets a thread with more than 2 slots issue back to back.
- **Code size, for eth + can + uart×2 + i2c in 1024x32 and eth + 8 in 2048x32:**
  - A register allocator that keeps state vars across items: LD/ST is ~180 words in CAN and 240 in LIN.
  - The ideas not done:
    - delete a def whose register already holds the value;
    - fold EXT of EXT;
    - compute a run-time field clamp once per transfer (jtag, sd: the PCFG period clamps repeat per byte).
  - A table-driven sd command frame (CRC7 and the constant framing repeat per command).
- **The receive split is narrow:** a single-bit test of the first bit of a promoted field, with a following send of one host word. Wider tests (EXT of the first k bits) and unpromoted fields aren't done.
- **A barrel ISA simulator** to run the generated code against the interpreter's board tests (the timing here is a model of the code, not a run of it). After that, integration with hw/src/bdecode.ml and tport.ml once those land.
- **Soft flags** mirror `var != 0` of a watched var's low word. Conditions that need a var's value (`x == 3`) in a watch slot need SFLG of the computed condition. That is not done, and I have not checked which boards' watched conditions are more than a non-zero test.

## 7. Rev 2: the real port, and the ISA/port additions

### 7.1 Reconciled port interface

bisa.ml is the one encoding. bdecode.ml decodes it with Bisa's field
table, and the compiler emits it. Each port op maps to one tport bus
command (barrel-rtl.md "Ports"):

| op | tport | notes |
|---|---|---|
| OUT p, r, n, flags | ITEM, f = {flags[10:4], n-1}, wd = r | n ≤ 16; LSB first, `msb` reverses in W |
| AT p, r, n, flags | ITEM after a hold to T | |
| OUTC p, n, flags / INC p, n | ITEM from the FIFO word / IN to the FIFO | fused, A/B |
| DRV p, r | ITEM seg (held level/drive) | |
| PCFG p, reg, sub, rb / PCFGI p, reg, sub, imm16 | CFG reg (3: ext register sub) | blocks while busy |
| PSTAT p, rd | read {busy, rxv, txr, flags} + CLR of what was read | |
| PABORT p | STOP | drops current, pending and result |
| IN rd, p, n | take the held result | blocks on ~rxv |
| WAIT src0, src1 → L | txr / rxv / flags / pin low per port | |

The compiler's machine model now matches the port:
- a 16-bit item plus one ahead, with accept 2 and a successor due 2
  before its start (barrel_time `simulate`, the checker's sim_tport);
- one port per pin, and a separate clock port only where co is absent;
- a hardware hunt (hs) where the pin's class has it, otherwise a
  software hunt;
- pulses as segment items, or table symbols where the class has the
  table;
- per-class features read from `Bchip.params`.

Pre-existing compiler bugs found and fixed on the way:
- 16-bit pairs on MSB-first lines sent the high byte first;
- words over 16 bits (ws2812's 24) went out as 2×16 in the wrong order,
  and the receive pushed one entry;
- the lead fix-up stopped at loops.

### 7.2 Additions, measured

Totals over the 49 instances: words / sum of slots (>8 counted as 9).
Each row turns one switch off (env `JS_BARREL_<X>=0`); "all" has every
one on. Area is per bchip (barrel-rtl.md, tport.ml §6).

| addition | off | Δ words | Δ slots | area | verdict |
|---|---|---|---|---|---|
| all on | | 10,348 | 79 | 500.6k bchip | |
| DBNZ | 10,397 / 79 | −49 | 0 | ≈0 | keep |
| fused OUTC/INC | 10,359 / 79 | −11 | 0 | 2.6k | marginal: drop unless the FIFO streams grow |
| clock-out (co) | 10,640 / 87 | −292 | −8 (swd >8→4, mdio >8→8, i2c×2 2→1) | 0.3–0.4k × 15 driving ports ≈ 5.3k | keep |
| PCFGI | 10,688 / 79 | −340 | 0 | ≈0.1k | keep |
| port hunt (hs) | 10,358 / 87 | −10 | −8 (eth_rx >8→1) | 1.8k × 13 ports (uio, lead, ui) = 23k | keep on ui (eth's SFD) and uio/lead |
| line-code table | 10,348 / 79 | 0 | 0 | 3.6k × 8 uio/lead = 28.6k | keep for coverage (below) |
| compiler only: packing | 10,357 / 79 | −9 | 0 | – | keep |
| compiler only: receive split | 10,336 / 95 | +12 | −16 (spi_target×2 >8→1) | – | keep |
| compiler only: pinning | 10,506 / 79 | −158 | 0 | – | keep |
| everything off | 11,428 / 111 | | | | |

On the A/B-only port features, T's numbers per port are in tport.ml §6.
- **NRZI + stuffing** (`stuff`): +1.1–1.3k per port, with a 6.02 ns path
  (the longest in the port). The compiler lowering was not built:
  - usb_device needs 2 slots on transfers 2–7, 10 and 11 from software
    NRZI and stuffing (about 128 ops per 16 bits at P = 40);
  - hdlc tx/rx need 2 slots.
  Port stuffing would likely bring those to 1, but that is not measured.
  Not kept (off by default).
- **Port-side select** (`psel`): +2.1k per port. spi_target's decision is
  on the first received bit. The receive split plus a released dummy
  word gets it to 1 slot with no hardware. Dropped.

The line-code table: the 2-segment pulse lines it could take are
ws2812, dshot and onewire.
- ws2812 is placed on uo, which has no table. On a uio pin it is 26
  words instead of 43, per strip.
- dshot and onewire have three distinct phase lengths, which the table's
  a/b pair can't hold.

The table's value is the codings with no fixed mode, each a table
constant in tport.ml (`Code`), proven against the reference model in
tport.sby:
- bmc, fm0, diff_manchester, miller;
- pwm2/pwm3/dcc;
- arinc, spacewire and ami on a pin pair (aux on ck_o).

The fixed modes have constants too (nrz, nrz_inv, manchester, nrzi,
nrzm). Fixed Manchester stays, because rsy (drift tracking) is not
allowed with the table; dropping it saves only 0.04–0.2k. The owner
values programmability, and the held-out set will test new codings. To
save area, put the table on fewer uio ports (−3.6k each).

### 7.3 Per instance (words / slots; each column has one switch off)

| instance | all | nodbnz | nofuse | noco | nopcfgi | nopack | nohs | nosplit | nopin | notable | none |
|---|---|---|---|---|---|---|---|---|---|---|---|
| spi_pair/spi_target#1 | 32 / 1 | 32 / 1 | 34 / 1 | 32 / 1 | 34 / 1 | 32 / 1 | 32 / 1 | 26 / >8 | 38 / 1 | 32 / 1 | 43 / >8 |
| spi_pair/spi_target#2 | 32 / 1 | 32 / 1 | 34 / 1 | 32 / 1 | 34 / 1 | 32 / 1 | 32 / 1 | 26 / >8 | 38 / 1 | 32 / 1 | 43 / >8 |
| i2c_pair/i2c_node#1 | 294 / 1 | 297 / 1 | 297 / 1 | 310 / 2 | 303 / 1 | 294 / 1 | 294 / 1 | 294 / 1 | 330 / 1 | 294 / 1 | 403 / 2 |
| i2c_pair/i2c_node#2 | 294 / 1 | 297 / 1 | 297 / 1 | 310 / 2 | 303 / 1 | 294 / 1 | 294 / 1 | 294 / 1 | 330 / 1 | 294 / 1 | 403 / 2 |
| uart_proxy/receiver | 29 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 30 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 30 / 1 |
| probe_and_can/swd_host | 120 / 4 | 120 / 4 | 120 / 4 | 149 / >8 | 129 / 4 | 126 / 4 | 120 / 4 | 120 / 4 | 122 / 4 | 120 / 4 | 180 / >8 |
| probe_and_can/can_node | 942 / 3 | 942 / 3 | 942 / 3 | 942 / 3 | 956 / 3 | 942 / 3 | 942 / 3 | 942 / 3 | 960 / 3 | 942 / 3 | 992 / 3 |
| ethernet/eth_tx | 132 / 1 | 135 / 1 | 132 / 1 | 132 / 1 | 134 / 1 | 132 / 1 | 132 / 1 | 132 / 1 | 138 / 1 | 132 / 1 | 146 / 1 |
| ethernet/eth_rx | 35 / 1 | 35 / 1 | 35 / 1 | 35 / 1 | 38 / 1 | 35 / 1 | 42 / >8 | 35 / 1 | 35 / 1 | 35 / 1 | 45 / >8 |
| uart/transmitter | 17 / 1 | 17 / 1 | 17 / 1 | 17 / 1 | 18 / 1 | 17 / 1 | 17 / 1 | 17 / 1 | 17 / 1 | 17 / 1 | 18 / 1 |
| uart/receiver | 29 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 30 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 29 / 1 | 30 / 1 |
| biss/encoder_master | 299 / 8 | 301 / 8 | 299 / 8 | 299 / 8 | 311 / 8 | 299 / 8 | 299 / 8 | 299 / 8 | 299 / 8 | 299 / 8 | 313 / 8 |
| can_fd/can_fd_node | 962 / 1 | 965 / 1 | 962 / 1 | 962 / 1 | 975 / 1 | 962 / 1 | 962 / 1 | 962 / 1 | 980 / 1 | 962 / 1 | 1014 / 1 |
| cec/cec_device | 513 / 1 | 515 / 1 | 513 / 1 | 513 / 1 | 531 / 1 | 513 / 1 | 513 / 1 | 513 / 1 | 513 / 1 | 513 / 1 | 533 / 1 |
| dali/controller | 134 / 1 | 139 / 1 | 134 / 1 | 134 / 1 | 140 / 1 | 134 / 1 | 134 / 1 | 134 / 1 | 134 / 1 | 134 / 1 | 145 / 1 |
| dali/monitor | 16 / 1 | 16 / 1 | 17 / 1 | 16 / 1 | 19 / 1 | 16 / 1 | 16 / 1 | 16 / 1 | 16 / 1 | 16 / 1 | 20 / 1 |
| dmx512/transmitter | 36 / 1 | 37 / 1 | 36 / 1 | 36 / 1 | 38 / 1 | 36 / 1 | 36 / 1 | 36 / 1 | 36 / 1 | 36 / 1 | 39 / 1 |
| dmx512/receiver | 71 / 1 | 71 / 1 | 71 / 1 | 71 / 1 | 74 / 1 | 71 / 1 | 71 / 1 | 71 / 1 | 74 / 1 | 71 / 1 | 79 / 1 |
| dshot/esc_driver (×4, each) | 44 / 1 | 44 / 1 | 44 / 1 | 44 / 1 | 47 / 1 | 44 / 1 | 44 / 1 | 44 / 1 | 44 / 1 | 44 / 1 | 47 / 1 |
| dshot_bidir/esc_driver_bidir (×4, each) | 131 / 1 | 131 / 1 | 131 / 1 | 131 / 1 | 135 / 1 | 131 / 1 | 131 / 1 | 131 / 1 | 131 / 1 | 131 / 1 | 135 / 1 |
| hdlc/hdlc_transmitter | 92 / 2 | 93 / 2 | 92 / 2 | 92 / 2 | 95 / 2 | 92 / 2 | 92 / 2 | 92 / 2 | 98 / 2 | 92 / 2 | 108 / 2 |
| hdlc/hdlc_receiver | 96 / 2 | 96 / 2 | 96 / 2 | 96 / 2 | 103 / 2 | 96 / 2 | 96 / 2 | 96 / 2 | 96 / 2 | 96 / 2 | 103 / 2 |
| i2s_slave/audio_rx | 50 / 1 | 50 / 1 | 50 / 1 | 50 / 1 | 52 / 1 | 50 / 1 | 50 / 1 | 50 / 1 | 53 / 1 | 50 / 1 | 57 / 1 |
| i2s_slave/audio_tx | 79 / 1 | 79 / 1 | 79 / 1 | 79 / 1 | 82 / 1 | 79 / 1 | 79 / 1 | 79 / 1 | 85 / 1 | 79 / 1 | 93 / 1 |
| i2s_master/audio_clocks | 65 / 1 | 65 / 1 | 65 / 1 | 75 / 1 | 67 / 1 | 65 / 1 | 65 / 1 | 65 / 1 | 65 / 1 | 65 / 1 | 77 / 1 |
| i2s_master/audio_rx | 50 / 1 | 50 / 1 | 50 / 1 | 50 / 1 | 52 / 1 | 50 / 1 | 50 / 1 | 50 / 1 | 53 / 1 | 50 / 1 | 57 / 1 |
| i2s_master/audio_tx | 79 / 1 | 79 / 1 | 79 / 1 | 79 / 1 | 82 / 1 | 79 / 1 | 79 / 1 | 79 / 1 | 85 / 1 | 79 / 1 | 93 / 1 |
| ir_nec/ir_tx | 137 / 1 | 145 / 1 | 137 / 1 | 137 / 1 | 139 / 1 | 137 / 1 | 137 / 1 | 137 / 1 | 140 / 1 | 137 / 1 | 152 / 1 |
| ir_nec/ir_rx | 134 / 1 | 137 / 1 | 134 / 1 | 134 / 1 | 137 / 1 | 134 / 1 | 134 / 1 | 134 / 1 | 134 / 1 | 134 / 1 | 140 / 1 |
| jtag/jtag_host | 278 / 1 | 278 / 1 | 278 / 1 | 331 / 1 | 307 / 1 | 278 / 1 | 278 / 1 | 278 / 1 | 278 / 1 | 278 / 1 | 385 / 1 |
| lin/lin_node | 1050 / 1 | 1050 / 1 | 1050 / 1 | 1050 / 1 | 1056 / 1 | 1050 / 1 | 1050 / 1 | 1050 / 1 | 1050 / 1 | 1050 / 1 | 1056 / 1 |
| mdio/mdio_controller | 90 / 8 | 90 / 8 | 90 / 8 | 120 / >8 | 99 / 8 | 90 / 8 | 90 / 8 | 90 / 8 | 90 / 8 | 90 / 8 | 135 / >8 |
| modbus/master | 280 / 1 | 283 / 1 | 280 / 1 | 280 / 1 | 282 / 1 | 280 / 1 | 280 / 1 | 280 / 1 | 280 / 1 | 280 / 1 | 285 / 1 |
| onewire/onewire_master | 698 / 1 | 704 / 1 | 698 / 1 | 698 / 1 | 757 / 1 | 698 / 1 | 698 / 1 | 698 / 1 | 698 / 1 | 698 / 1 | 763 / 1 |
| ps2/keyboard_device | 109 / 1 | 109 / 1 | 109 / 1 | 123 / 1 | 122 / 1 | 112 / 1 | 109 / 1 | 109 / 1 | 109 / 1 | 109 / 1 | 146 / 1 |
| qspi/flash_reader | 82 / 1 | 82 / 1 | 82 / 1 | 97 / 1 | 92 / 1 | 82 / 1 | 82 / 1 | 82 / 1 | 82 / 1 | 82 / 1 | 112 / 1 |
| sd/sd_host | 906 / >8 | 909 / >8 | 906 / >8 | 1015 / >8 | 923 / >8 | 906 / >8 | 909 / >8 | 906 / >8 | 906 / >8 | 906 / >8 | 1043 / >8 |
| sent/sent_transmitter | 193 / 1 | 193 / 1 | 193 / 1 | 193 / 1 | 194 / 1 | 193 / 1 | 193 / 1 | 193 / 1 | 193 / 1 | 193 / 1 | 194 / 1 |
| usb_ls/usb_device | 1002 / 2 | 1004 / 2 | 1002 / 2 | 1002 / 2 | 1025 / 2 | 1002 / 2 | 1002 / 2 | 1002 / 2 | 1002 / 2 | 1002 / 2 | 1027 / 2 |
| wiegand/wiegand_reader | 96 / 1 | 97 / 1 | 96 / 1 | 96 / 1 | 96 / 1 | 96 / 1 | 96 / 1 | 96 / 1 | 96 / 1 | 96 / 1 | 97 / 1 |
| ws2812/strip (×2, each) | 43 / 1 | 43 / 1 | 43 / 1 | 43 / 1 | 46 / 1 | 43 / 1 | 43 / 1 | 43 / 1 | 43 / 1 | 43 / 1 | 46 / 1 |
| **total** | 10348 / 79 | 10397 / 79 | 10359 / 79 | 10640 / 87 | 10688 / 79 | 10357 / 79 | 10358 / 87 | 10336 / 95 | 10506 / 79 | 10348 / 79 | 11428 / 111 |

Rev 1 (HEAD, a 32-bit FIFO port that the RTL never had) was 9,442 / 63.
The rise is the real port's cost:
- 16-bit items;
- a released word per decision;
- a clock item per word where the port has no co;
- software hunts on classes without hs.

Still over 1 slot:
- sd_host (>8: the 4-lane block-read hunt is software; hs is not
  allowed with lanes);
- biss (8: the 2-bit start pattern follows a 1-bit field, so hs can't
  take it);
- mdio (8);
- swd (4: the ACK decision, as at HEAD);
- can_node (3);
- usb, hdlc (2: software NRZI/stuffing).

### 7.4 Model mismatches still open

- xcheck bounds the compiler against the checker's study model (M.study:
  32-bit FIFO), so 23 of its bounds are broken. Against M.real (the real
  port), a copy in .hub/tmp/xreal gives 12 broken:
  - usb transfers: checker 1 slot, compiler 2. The checker's
    stuffing/NRZI cost is cheaper than the compiler's;
  - wiegand: checker 0 ports, compiler 1;
  - transfer-count differences (cec, jtag, onewire), where the compiler
    splits a transfer the checker keeps whole.
  xcheck is the issue-rule job's file. Switching it to M.real is theirs.
- The timing model treats a receive entered by goto as a fresh start.
- OUTC replay: an ~on that cuts a replayed OUTC drops the stashed word.
- PCFGI's rd bits hold reg, a false hazard for the interlock (it costs
  cycles, not correctness).
- Watch slots and SFLG are in the compiler and the checker, not the RTL.
- No test runs compiled code on the RTL. The lowered-vs-final check
  can't see a bug that both share: the reversed hoisted region found
  here was one.

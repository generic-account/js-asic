# Barrel engine with timed ports: design study

Status: study only, no shipped code changed. The sizing RTL is in `.hub/tmp/bb/`:
- `barrel.v`, `port.v`, `rf.v`, `crc.v`;
- `syn.sh` and `depth.sh`: yosys, IHP cmos5l typ liberty.

Inputs: d39 (shared issue), 0ce374dd (event-driven study, its P and slack columns), the memory notes, the protocol files and IHP LEF sizes.

## 0. Verdict

- **It fits and is checkable.** 8 threads, 4 stages, static slots, 8 timed ports. Estimated 680k µm² (460k cells + 220k macros), 72% of the die at 75% density, or 89% with +35% timing buffers.
- **Throughput.** At 1 slot of 8, a thread has **P instructions per byte**, where P is cycles per bit. Port-assisted streaming needs 1.5–3 instructions per byte, so every protocol fits at its top speed except qspi, which needs 2 slots.
- **The only hard cases are decision points inside one bit:**
  - spi_target: the command-to-read handoff needs a compiler split of the receive.
  - SWD: the ACK costs a 2-clock pause, which is legal on our clock.
  - CAN at 1 Mbit/s: the error-flag start needs 2 slots.
  - UART at P = 16: the start-bit re-arm must be in the port.
- **Multi-protocol with no interference proofs.** Static slots mean each process is checked alone. All 16 multi-process boards fit, and 9 of 13 combos; the 4 that fail have more than 8 processes.
- **Biggest risks:**
  - the schedule (25 days to 2027-01-18);
  - program-memory size (32-bit instructions, unmeasured);
  - the post-route timing of the X stage;
  - the port becomes the new bit unit to verify.

## 1. Architecture

```
 host SPI ─ reg bus ─┬─ program SRAM 1P 1024x32 ── F │ D │ X │ W  (one shared 4-stage pipeline)
                     ├─ data/FIFO SRAM 1P 1024x16 ────────┘ (X: address, W: data)
                     ├─ ctx rows[T]  RF latch 8x16 [T]
                     └─ 8 ports + 4 clock blocks + timed drives ── pin_share ── 24 pins
 time base (16-bit) ──> F stage, ports, timed drives
```

**Slots.** An 8-entry slot table maps each cycle to a thread. A thread has 1 slot (k = 8 cycles per instruction, 7.5 MIPS) or 2 slots 4 apart (k = 4, 15 MIPS). Σ slots ≤ 8. The table is static and chosen by the compiler; N = 4 is the same pipeline with 4 contexts, each thread at k = 4. Depth 4 ≤ slot spacing, so there are no hazards and no forwarding.

| stage | work | measured |
|---|---|---|
| F | slot → thread; read the context row (PC, wait/on, T); 16:1 event mux ×5 (wait + 4 ~on); `now − T` sign; host stop; priority stop > ~on > end > timeout; fetch address → SRAM | toy pipeline 26 cells max (all stages) |
| D | SRAM q (3.1 / 5.2 ns typ/slow) → decode; RF read ×3 (A, A+1 pair, B) | RF read 8 cells |
| X | ALU16 (add/sub/logic/shift/EXT/INS/BREV/compare), CRC steps 1–4, branch, port/channel/memory request | CRC8 alone 33 cells → split X/W |
| W | CRC steps 5–8; write RF, flags, PC, T; port command lands; LD data returns | — |

**A wait keeps its slot.** The WAIT, blocked IN/OUT and full POP/PUSH instructions re-check at F in each slot without advancing the PC. Freeing slots dynamically, as XMOS does, would make a thread's rate depend on the others, so I don't. Response from an event at cycle e to a dependent pin action, with m instructions: **≤ m·k + 4** cycles (+3 pin round trip if the event was a read).

**Per-thread state, in latch rows indexed by thread:**

| item | bits |
|---|---|
| PC 12, LR 12 | 24 |
| flags Z C N P(port status) | 4 |
| T, the timer compare | 16 |
| wait source, 2 × 6 bits | 12 |
| 4 ~on entries (source 6 + vector 12) | 72 |
| data page base, CRC poly selection | 8 |
| RF: 8 × 16 (pairs r0:r1 .. r6:r7 for CRC-32 and 32-bit times) | 128 |
| one timed drive (pin 5, level 2, at T) | in the drive unit |

## 2. ISA (32-bit words, 16-bit data)

| fmt | 31:26 | 25:23 | 22:20 | 19:17 | 16 | 15:0 |
|---|---|---|---|---|---|---|
| R | op | rd | ra | rb | 0 | aux: shift 4; EXT/INS pos 4 len 4; CRC n 3, lsb 1, hi-byte 1, poly 2 |
| I | op | rd | ra | – | 1 | imm16 |
| B | op | ra | cc 3 | imm8 (19:12) | | target 12 (11:0) |
| P | op | r | port 3 | n 5 (bits 1–16) | flags 5: raw, oe, mon, arb, at-T | rs 3 (T/stamp reg), aux 7 |
| W | op | src0 6 | src1 6 (timeout) | ~on entry 2 | | target 12 |
| M | op | rd | ra (or the page) | ch 3 | 0 | imm16 |

| group | ops |
|---|---|
| ALU | ADD ADDC SUB SUBC AND OR XOR ANDN SHL SHR CMP CMPC MOV LDI SEL (flag ? ra : rb), EXT, INS, BREV n, PAR→flag |
| CRC | `CRC rd:rd+1, rb, n=1..8, lsb/msb, lo/hi byte, poly 0..3`: 1 instruction per ≤ 8 bits. Width ≤ 32, MSB-aligned, so one datapath serves every width; init and xor_out are LDI/XOR. The 4 polys are a chip-wide table. |
| memory | LD/ST rd, [page+imm]; LDX rd, [ra+imm] (tables: GCR, SENT CRC4) |
| channels | PUSH ch, ra; POP rd, ch (blocks, or `else L`); CHK ch → flags (has_data / has_room ≥ threshold) |
| ports | OUT p, ra, n, flags (blocks while the TX buffer is full); IN rd, p (blocks until RX is valid; flags = partial, end, event); PSTART p, now/@T/on-watch; PCFG p, field, ra (run-time period: `cycles_of`); PSTAT rd, p (stamp, events); PABORT p (a cut) |
| time | TIME rd; SETT ra; ADDT imm (timeline arithmetic); DRV pin, level @T |
| control | B<cc>, BEQI/BNEI/BLTUI ra, #imm8, L; JMP; CALL/RET (1 level); WAIT src0[, src1]; ON k, src, L; OFF mask; DONE; FAIL #e |

Event sources, as one thread sees them (6-bit select):
- each port's tx_ready, rx_valid, event, watch (32);
- each channel's data/room (16);
- T;
- 4 pin-watch LUT slots;
- host start/stop.

**Port (one DSL line):**
- 16-bit shift register, plus a 1-word TX buffer and a 1-word RX buffer (double-buffered);
- up to 4 lanes;
- tx, rx and clock pins through pin_share.

| part | contents |
|---|---|
| timing | period (counter, sample point, hard sync and SJW resync); clocked (one of 4 clock blocks: t_low, t_high, idle, pauses while the port has no word, open-drain stretch); clocked_by (synced pin, edge select, t_hold); pulses (2 symbols × ≤ 3 segments) |
| coding | NRZ, NRZI, Manchester (TX mid-bit toggle; RX read at 3/4 with edge resync), push-pull / open-drain / tri-state, MSB/LSB first |
| bit helpers | stuffing (after k bits: insert a value or the complement; remove; stuff error); monitor/arbitration (compare at the read; on a loss release tx and keep reading); hunt (16-bit pattern and mask, with ~within); chars (start/stop/parity, auto re-arm, framing/break); idle/end detector (no edge for t cycles → end, with the partial count); watch (LUT over the port's pins: I2C start/stop) |
| time | start now / at T (16-bit compare) / on watch; STAMP captures the start, hunt hit or edge; sample delay for our clock (round trip 3) |
| events | sticky: stuff error, bit error or lost arbitration, hunt hit, end/idle, framing/parity, watch |

**Timed drives.** Plain pins (CS#, DE, td_en) are driven by DRV @T: the drive lands exactly at T.

**Host (host_spi.ml → reg_bus, 16-bit address, byte data, 15 MHz SCK max).**

| range | what |
|---|---|
| 0x0000–0x0FFF | program bytes, staged into 32-bit words. The SRAM write uses the fetch cycles of halted threads, so one thread can be reloaded while the others run. |
| 0x1000–0x17FF | data SRAM: each thread's param/result/var page, plus raw FIFO memory. Host access takes any cycle whose X stage makes no memory access; threads always win. |
| 0x1800– | per-thread CTRL (start with a transaction index → vector, stop), STAT (running, error); slot table; port, clock block and pin_share config; CRC polys; per-channel DATA/level/room (today's chan_port map) |

**Loading:**
1. halt;
2. write the program (4 KB ≈ 2.3 ms at 15 MHz);
3. write the config, slots and params;
4. START.

The FIFOs are ring buffers in the data SRAM with hardware pointers: channel.ml's frame buffer, generalised to one shared macro.

## 3. Per-protocol budget (60 MHz, top speed from the files)

- **Budget:** instructions per byte = 8P/k; at k = 8 that is **P**, at k = 4 it is **2P**.
- **Need:** a streaming loop per 16-bit port word, with the port doing coding, stuffing, chars and hunt:
  - TX: POP, OUT, SUB, BNZ, plus 2 CRC if in a CRC region → 2 (3) instructions per byte;
  - RX: IN, PUSH, BR, plus 2 CRC → 1.5 (2.5) per byte.
- **Decision:** the room R from the read to the next due bit, against m·k + 4.

| protocol | P cyc/bit | cyc/byte | budget/byte k=8 / k=4 | need/byte | worst decision (R vs need at k=8) | slots (N=8) |
|---|---|---|---|---|---|---|
| eth10 tx | 6 | 48 | 6 / 12 | 3 | none (streaming) | 1 |
| eth10 rx | 6 | 48 | 6 / 12 | 2.5 | end of frame → IFG 576 | 1 |
| jtag | 8 | 64 | 8 / 16 | 2 | our clock | 1 |
| qspi 7.5 MHz (4 lanes) | 2/bit | 16 | 2 / 4 | 2 (1.25 unrolled) | our clock | **2** |
| qspi 15 MHz (port) | 1/bit | 8 | 1 / 2 | 1.25 unrolled | our clock | **2** (tight) |
| spi_target 6 MHz | 10 | 80 | 10 / 20 | 2–3 | cmd → first read: R = 4 vs 28 ✗; with the early split (IN 1 + IN 7) R = 70 ✓ | 1 + split |
| spi_target 10–12 MHz (early-change mode) | 5–6 | 40–48 | 5–6 / 10–12 | 2–3 | split: R = 35 vs 28 (k=8) / 16 (k=4) | 2 |
| biss | 12 | 96 | 12 / 24 | 3 | hunt in the port | 1 |
| swd | 15 | 120 | 15 / 30 | 2 | ACK → data: R = 5 vs 28 → 2-clock pause per packet (−4%), legal on our clock | 1 |
| uart 3.75 Mbaud | 16 | 176/char | 22 / 44 | 4/char | next start: R = 8 → port chars auto re-arm required | 1 |
| sd | 16 | 128 | 16 / 32 | 3 (+CRC16) | response hunt in the port; our clock | 1 |
| i2s rx/tx (3 MHz SCK) | 20 | 160 | 20 / 40 | 1.5 | WS edge +1 bit: port start-on-watch | 1 each |
| mdio | 24 | 192 | 24 / 48 | 2 | TA checked afterwards | 1 |
| hdlc 2 MHz | 30 | 240 | 30 / 60 | 3–4 | flag/abort events in the port | 1 |
| usb_ls | 40 | 320 | 40 / 80 | 3–4 | reply in 2–7.5 bits: R = 80–300 vs 44 ✓ | 1 |
| ws2812 | 75 | 600 | 75 / 150 | 2 | – | 1 |
| dshot (bidir) | 100 (80) | 800 | 100 | 2 | GCR decode after the reply (LDX) | 1 |
| can 500k | 120 | 960 | 15 per bit | ~2 per field (IN + CRC) | ACK: R = 120 ✓; error flag: R = 30 vs 20 ✓ | 1 |
| can 1M | 60 | 480 | 7.5 per bit | same | error flag: R = 15 vs 20 ✗ → k=4 (12) or a port auto error flag | **2** |
| i2c 400k, ctl/target | 150 | 1200 | 150 | 2 | target ACK: R ≈ 74 vs 28 ✓; start/stop via watch | 1 |
| sent | 180 | – | – | – | – | 1 |
| modbus | 200 | 2200/char | – | 4 | 3.5-char gap: port idle | 1 |
| dmx | 240 | 2640/char | – | 3 | break: framing event | 1 |
| can_fd (125k file) | 480 | – | 60 per bit | – | – | 1 |
| onewire od | 510 | – | 64 per bit | – | search: m = 6 → 52 ✓ | 1 |
| ir_nec, lin, ps2, dali, cec, wiegand, glitcher | ≥ 526 | – | – | – | – | 1 |

**Special support needed:**

| protocol | port | ALU |
|---|---|---|
| eth10 | Manchester TX/RX (3/4 read, resync), hunt 0xD555, end detection with the partial count | CRC-32 8 bits per instruction on a register pair; the FCS order is the CRC's lsb mode, or BREV |
| usb_ls | NRZI, stuffing after 6 ones (insert 0, remove, error), sync hunt, SE0/EOP watch over 2 pins, start @T for the turnaround | CRC5 / CRC16 with n bits |
| can | period + hard sync + SJW, stuffing 5 / complement, monitor + arbitration (release and keep reading), bit and stuff error events, raw mode for flags and EOF | CRC-15 with n = 1..8 |
| i2c / swd / 1-wire | open-drain; our clock with stretch (high phase starts when seen high); per-transfer oe for the turnaround; pulses with by_receiver (master starts the slot, reads at `read`); watch for START/STOP | PAR, CRC8 (0x31) |
| spi_target max | clocked_by, CS watch start, TX preload; optional early-change (MISO changes after the sample edge, up to ~12 MHz) | none; compiler split of the receive |
| i2s | clocked_by or a clock block; start on WS sampled at SCK + 1 bit; 2 ports on one clock | none |
| qspi | 4 lanes, clock block, sample delay = round trip, direction per transfer | none; unrolled IN/PUSH |
| hdlc | clocked_by ext, stuffing (0 after 5 ones), raw flags, 6-ones flag / 7-ones abort events with the partial count | CRC16 lsb |
| uart / modbus / dmx / lin | chars (auto re-arm, parity, framing, break), idle timer | CRC16 lsb; ADDC (LIN end-around carry) |

## 4. Multi-protocol

Static slots mean no cross-thread interference. A board fits if:
- Σ slots ≤ 8, ports ≤ 8, clock blocks ≤ 4, pins ≤ 24;
- Σ program words ≤ 1024, and data rows ≤ 1024.

Each process's checks are its solo checks.

| board | threads / ports / clock blocks | N=8 | N=4 |
|---|---|---|---|
| uart duplex, ethernet, ethernet_collision, dmx512, hdlc, ir_nec, ws2812, dali, uart_proxy | 2 / 2 / 0 | ✓ | ✓ |
| i2s_slave | 2 / 2 / 0 | ✓ | ✓ |
| i2s_master (clocks become 2 clock blocks) | 2 / 2–3 / 2 | ✓ | ✓ |
| spi_pair (MISO shared via pin_share) | 2 / 2 / 0 (4 slots above 7.5 MHz) | ✓ | ✓ |
| i2c_pair | 2 / 2 / 2 | ✓ | ✓ |
| probe_and_can | 2 / 2 / 1 | ✓ | ✓ |
| quad dshot, quad dshot_bidir | 4 / 4 / 0 | ✓ | ✓ |
| **all 16 multi-process boards** | | **16/16** (0ce374dd V3: 14/15) | 16/16 |

| combo (0ce374dd's 13) | threads | N=8 |
|---|---|---|
| jtag + uart×2 + 4 dshot | 7 | ✓ |
| 4 dshot_bidir; 8 uart tx; 8 dshot | 4; 8; 8 | ✓ |
| eth + can + uart×2 + i2c | 6 (eth may take 2+2 slots → 8) | ✓ |
| swd + can + usb + dmx×2 | 5 | ✓ |
| i2s_slave + can_fd + usb + ws2812×2 | 6 | ✓ |
| 8 × can, 8 × usb (one shared program copy) | 8 | ✓ (needs 8 full ports; pins not rechecked) |
| qspi + 8 slow; sd + uart×2 + i2c×2 + onewire + ps2 + ir×2 | 9 | ✗ threads (sd also needs 2 ports) |
| spi×2 + i2c×2 + ws2812×2 + 4 dshot; eth + 8 others | 10 | ✗ threads |

- **Score:** 9/13 at N=8 (V3: 7/13). At N=4, only the 4-thread combo fits.
- **Unknown:** whether the distinct programs of the 5–6-protocol combos fit in 1024 words (§7).

## 5. Area (k µm²)

Sources:
- **m:** measured in this job (yosys + IHP typ, toy RTL);
- **L:** LEF;
- **e:** estimate.

| block | N=4 | N=8 | basis |
|---|---|---|---|
| shared pipeline: slots, F events/timer, decode, ALU, EXT/INS/BREV, CRC8 + 4×32 polys, pipe regs | 40 | 40 | m: 25.7 (fit of 43.2 at T4, 60.7 at T8); ×1.5 for the full ISA, LD/ST, channel ops |
| context per thread (PC, LR, flags, T, wait, 4 ~on) | 28 | 56 | m: 4.4 per thread in flops with 1 ~on entry → e: 7 |
| RF 8×16 per thread, latch 2R1W, + window port | 35 | 67 | m: 27.3 (32×16), 51.3 (64×16); +30% for the 3rd read |
| ports, full (21 latch config … 24 flop config) | 6 × 22.5 = 135 | 8 × 22.5 = 180 | m: port.v 24.0 (lite 16.5; 4 full + 4 lite: 152) |
| 4 clock blocks + time base | 9 | 9 | e |
| 4 pin-watch LUT slots | 6 | 6 | e |
| timed drives (1 per thread) | 6 | 12 | e |
| channels (pointers, host staging) | 20 | 25 | e |
| pin_share + host SPI | 58 | 65 | 0ce374dd (pin_share measured) |
| **cells** | **337** | **460** | |
| program SRAM | 79.7 (1P 512x32) | 140.2 (1P 1024x32) | L |
| data / FIFO SRAM 1P 1024x16 | 79.7 | 79.7 | L (holds eth's 1514-byte frame) |
| **total** | **496** | **680** | |
| die at 75% (940k, as 0ce374dd) | 53% | 72% | |
| with +35% timing buffers on cells | 65% | 89% | |

Comparison points:
- today: 1 std engine 738k (79%);
- 0ce374dd V1, 2 hot + 2 cold: 996k (106%);
- the marginal thread here (context, RF, port, drive): **≈ 39k**, against ≈ 357k per process today.

**Routing:**

| wide or muxed | width | note |
|---|---|---|
| RF read | 3 × 16 bits out of 64 latch rows | the densest block; keep it compact next to D/X. Alternative: rotating contexts, all nearest-neighbour, but that rules out weighted slots |
| SRAM → D | 32 | place the pipeline against the macro |
| port bus | ~30 write wires broadcast to 8 ports, 20 read wires through an 8:1 mux | ports along the pin edge, pipeline in the middle |
| events | 8 × 6 → F | |
| time base | 16 bits, broadcast | |
| pin_share | as today | measured |

Today's design muxes ~2.4k flops of random-access bit and core state every cycle (131-bit queue, 4-context tables). Here it is one 4-stage datapath (~650 flops in the toy model), regular latch arrays, and 8 local ports of ~190–260 flops each.

## 6. DSL path (the language stays)

**proto.mli / proto.ml, the checker:**
- `Chip`: engine classes become chip resources (slots 8, ports 8, clock blocks 4, program 1024, data 1024) plus thread params: k = 8/slots, 8 registers, data page.
- Time: every op still costs its count, now × k. A run lasts (1 + ops)·k from the event that starts it, independent of the slot phase. The port lands the drives and starts the next step at exactly that cycle (start @T, DRV @T), so pins stay cycle-exact. Only the waveform's gap lengths change.
- Due: per port word instead of per bit. Word j's work fits while word j−1 shifts: n·P ≥ work·k + 4. RX is double-buffered.
- Decision rooms reuse `room` / `room_after`, compared against m·k + 4 (+3).
- Per-bit features become free (port) or 1 instruction per 8 bits (CRC).
- Our-clock lines: a miss becomes a reported clock pause instead of a build error. Lines already says our clock waits for the item.
- Program level: no interference rule (drop d39's policy b, U_j, the burst bounds). Sum the resources. The minimum slots per process come from `Cost.rooms`, and the compiler fills the slot table.

**compile/:**

| file | change |
|---|---|
| target.ml | allocate 8 registers + page spills (LD/ST), ports, clock blocks, channels, chip-wide CRC polys and symbols |
| lower.ml (biggest) | frames → packed ≤16-bit OUT/IN. `stuffed` → port stuffing; `crc` → CRC instructions; `monitored` / `arbitration` → port mon/arb + ON vectors; `by_receiver` → oe off; `expect` → IN + BNEI to `~else_`; `hunt` / `chars` → port modes; `stream` → an unrolled POP/OUT or IN/PUSH loop. Timed steps → a timeline register (stamp + (1+ops)·k) driving PSTART/DRV @T; `wait` → WAIT (+T for `~timeout`); `~on` → ON k. New pass: split a receive at the last bit a following branch reads (spi_target) |
| expr.ml, ops.ml | mostly reused (16-bit ops, temps), mapped to 3-address code |
| cond.ml | watched conditions → event sources / LUT slots / port watch |
| code.ml, compile.ml | layout, real CALL/RET, cycle check = instructions × k; instances of one process share code (page-relative data) |
| tables.ml | host image: program, slots, port/clock/pin config, polys, vectors |

**Other parts:**
- **hw/src/isa.ml:** rewritten as the one spec for the new words, so there is still one spec per level.
- **Reused as is:** host_spi, reg_bus, pin_share, fifo.
- **Adapted:** channel (shared SRAM), sram, crc (8 bits per step).
- **Interpreter:** keeps its line semantics, with costs from the new Chip.
- **Cosim:** rtl.ml is retargeted to the new top. The exact-cycle test expectations get regenerated.

## 7. Precedent

| | XMOS xCORE | TI PRU | this |
|---|---|---|---|
| threads | 8 per tile, barrel; a thread gets ≥ 1/max(4–5, active) of the issue rate, so free slots speed up the others | 1 thread per core, 200 MHz | 4–8, **static slots** (1 or 2 of 8); rate never depends on the others → exact checker |
| pipeline | 4–5 stages, no hazards | single-cycle RISC | 4 stages, no hazards, no forwarding |
| registers | 12 × 32 | 30 × 32 | 8 × 16 per thread (latch RF) + a data page |
| ports | buffered, serialising (1–32-bit), timed (16-bit port counter, `@t`), clock blocks, conditional input, events with vectors | R30/R31 direct GPIO; shift mode; cycle counting in software | **same model** (timed, clocked, buffered, events, clock blocks), **plus line coding, stuffing, monitor/arbitration, hunt, chars, pulses in the port**, because threads run at 7.5 MIPS against XMOS's 50–100 |
| CRC | crc8 / crc32 instructions (polynomial in a register) | CRC accelerator (ICSS) | CRC 8 bits per instruction, 4-poly table, width ≤ 32 |
| determinism | statically analysable (XTA) | cycle-exact | cycle-exact pins (ports) + worst-case thread latency (checker) |

## 8. Risks

| risk | effect | mitigation |
|---|---|---|
| schedule: 25 days to 2027-01-18, GDS + precheck mandatory | a new ISA, RTL, ports, compiler back end, checker and cosim all at once | go/no-go after the RTL slice's PnR (day ~5); keep the old tree submittable meanwhile |
| program size: 32-bit instructions vs 64-bit microcode (usb 294 words, lin 459 today) | 1024 words may cap the combos | first job: hand-count or prototype-lower 5 protocols; fall back to 1P 2048x32 (+121k) |
| X stage after routing: 26 cells (toy), CRC8 33; today's post-route was 1.5–3× its pre-route | 60 MHz miss | CRC split X/W; SRAM output registered; ports self-timed |
| latch RF and contexts through LibreLane/OpenROAD (unproven in this flow) | STA, CTS or DRC surprises | measured on the slice; fallback flop RF (~+45k for 64×16) |
| port = the new bit unit (resync, OD stretch, clocked_by hold, SPI 1/3 release, pulses by_receiver, Manchester, CAN error frames) | the verification burden moves into the ports | one port spec + SBY props per mode; cosim against the interpreter |
| decision points (spi_target split, SWD pause, CAN 1M, UART re-arm) | lower top speed if not done | as in §3 |
| host access to data SRAM: threads always win | host stalls (it cannot starve in practice, but this is unproven) | a staging register and a bounded wait, or a 2P 512x16 (+43k) |
| toy RTL areas | ±30% | the slice measures them |

**Smallest RTL slice first** (Hardcaml, 3–5 days):
1. **Build:** the 4-stage barrel (8 contexts, slot table, latch RF 64×16, ALU, CRC8), the real 1P 1024x32 program macro, the time base, **2 real ports** (period + Manchester + stuffing + monitor; clocked + one clock block), 6 port stubs for area, and host_spi for loading.
2. **Run:** hand-assembled UART TX/RX loopback and an eth10 TX frame in Cyclesim against expected waveforms.
3. **Harden:** LibreLane on 8×4 cmos5l (area-first and timing-first).
4. **Pass if:**
   - setup slack ≥ 0 at 16.7 ns (typ), and the slow corner is reported;
   - global-route overflow 0 and detailed routing clean;
   - area within 20% of §5.

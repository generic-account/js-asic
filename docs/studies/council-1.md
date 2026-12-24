# Council round 1: reviews of minimal-changes.md (2026-12-24)

Three independent read-only Claude reviewers with assigned stances: minimalist, programmability maximalist, verification/timing hawk. Raw replies below; areas are estimates from cell areas, not synthesis.

## Minimalist

# Minimalist review of minimal-changes.md

The proposal assumes a machine that won't be built. The compiler emits bisa.ml ops: watch slots (`compile/barrel_lower.ml:279`), soft flags (`:831`), TSMP and `ADDT base=stamp` (`:2633`, `:2688`), plus 32-bit FIFOs and hunt. The frozen decoder has none of them: `hw/src/bdecode.ml:28-76` has only a "pin low" watch (`:75`) and `ADDT` is just `T += b` (`:61`). So every "fits 1024 words / N slots" figure is for a phantom machine. `sd_host` is already 1160 words on tport (`barrel-checker.md:58-60`). The proposal mentions this only as a footnote precondition (`minimal-changes.md:299-302`).

## 1. Verdicts

| | verdict | reason |
|---|---|---|
| M1 anchored timing | **adopt, modified** | Rule 3 (`:69-71`, "edges are not remembered") is wrong for any pin with a port. An es-armed RX item catches the edge exactly (`tport.ml:130`). Lower `wait (falls p)` that way, and rule 3 shrinks to the re-arm gap. Anchoring at a wake-up costs 3 ops (`TIME; ADD; SETT`) on the real ISA, so add ADDT base=now (freeze list, rank 5). |
| M2 line alphabets | **adopt, language only** | Make `chars`, `pulses` and `coding` sugar over it rather than keeping parallel constructs. The proposal is also wrong about SpaceWire DS TX (`:131-133`, "~22 ops, tight, LUT helps"). D⊕S toggles every bit, so S_k = D_k ⊕ c ⊕ (k mod 2), and S's 16-bit word is D's word xor 0x5555 (or 0xAAAA): about 5 ops per 96 cycles. |
| M3 routines | **modify** | Don't add `CALL L, rd` and `JR` next to `CALL`/`RET`/`LR` (`bdecode.ml:64`). Replace them with `JAL rd, L` and `JR ra`. `RET` becomes `JR`, and the 12-bit LR per thread (`barrel.ml:328`, 96 latches, ~2.6k µm²) goes. |
| M4 CRC accumulators | adopt | Language and compiler only; the CRC op exists. |
| M5 both-edge timing | adopt | Add one contract test: ck with `erise\|efall` both as sample edges. |
| M6 shared vars | adopt | Nit: `LDX` at an absolute address needs a zero register; `LD [page+imm]` can't reach it, because instances share code. |
| M7 input conditioning | **modify** | (a) Nets become `lut3(a, a_prev, b)` with an 8-bit table, so edge-qualified events work: I2C START = a_prev·¬a·b, STOP = ¬a_prev·a·b. lut2 can't separate START from an ordinary SCL fall. (b) Each net's level and a sticky "fired" bit become WAIT/ON sources in codes that decode as "never" today (kind 3 24-31, kind 2 26-31). PSTAT on pseudo-port 24+k reads and clears "fired". (c) Use an N-cycle stable filter per net, not maj3 per pad (`:200-202`). Maj3 at 60 MHz only rejects 1-cycle glitches (16.7 ns), so it fails I2C's 50 ns spike filter (3 cycles), and it isn't FlexRay's vote either (5 of 8 samples). |
| M8 open drain per item | **modify** | Item `od` replaces mode bit `od` (`tport.ml:123`): one mechanism, not two. The compiler sets it on every item of an od line; idle uses `idle_drv=0`. |
| M9 fractional timer | **reject** | 7k µm² for one feature. Instead, each port gets a 2-bit tick select {every cycle, ÷16, ÷256 (tbase taps), one chip-wide 16-bit NCO}, ~4k total. That covers S/PDIF and I2S rates and also the slow-line bug (§2.1), using the freed od bit plus CFG field 3. |
| M10 semantics fixes | adopt | |
| LUT | **reject** | By the proposal's own account it buys speed, not coverage (`:256`). Its must-have list (`:261-269`: partner pin outputs, state, raw bypass, RX pair decode, violation flag, indexed loads) is a second datapath on 20 ports. Manchester stays the only hardware coding; its inverted form is 1 XOR per word in software. |

## 2. What the proposal missed

1. **Slow lines don't fit the port timer (a latent bug).** Port phases are 12 bits (`tport.ml:235`), so a bit can be at most 8192 cycles (about 7.3 kbit/s). DALI is 50,000 cycles a bit (`dsl/fanout/dali.ml:23`), and Modbus and LIN take 16-bit run-time periods (`modbus.ml:42`, `lin.ml:27`). I found no check in `barrel_model.ml` or `barrel_lower.ml` that rejects these. Also affected: UART or Modbus at 4800 baud and below, SDI-12, low-rate LIN. **Fix:** the tick select above (~40 µm² per port plus shared logic). Widening to w=16 would cost about 14k (`tport.ml:267`).
2. **The frozen ISA can't express most `~on` and `wait` conditions in the examples.** Its only pin source is "pin low" (`bdecode.ml:75`). The examples need `is cs_n high` (`spi.ml:22`), I2C started/stopped and the bus-free `stable` check (`i2c.ml:40-41`, `:110`), USB SE0, Wiegand both-low and PS/2 inhibited. **Fix:** the lut3 nets with level and fired sources from M7. Conditions on the thread's own vars compile to ON/OFF at each assignment, so bisa's 8 watch slots and 8 soft flags per thread never need to be built.
3. **USB full speed (12 Mbit/s, 5 cycles a bit) and the CAN-FD data phase at 2 Mbit/s and up.** Software NRZI and stuffing cost about 5 ops a bit (`tport.ml:64-66`), so these are impossible today; USB FS is near-certain to be on a judge's list. **Fix:** stuffing (configurable count and value) plus NRZI in the uio class only, a 1:1 twin of the DSL's `stuffed` and `Nrzi`. About 0.7k µm² per port; it also shrinks USB LS (1619 words).
4. **SPI target MISO and shared-bus target reads.** The output must stay released while CS is high, yet be ready at the first edge, which can come within half a clock period of CS falling. Reacting in software takes about 15-20 cycles. **Fix:** drive enable gated by a net level (2-bit select plus polarity, uio only, ~1k µm²). The port can then be prefilled before CS falls, and it releases the moment CS rises.
5. **Wasted area: the ON entries.** 4 entries × 20 bits × 8 threads is 640 latches at 27.2 µm² (`dlhrq_1`), about 17k µm². No current program has more than 2 distinct conditions armed at once: DALI's nested machines have 2 (`dali.ml:73`, `:96`), and LIN's and I2C's lists are in separate transactions.

## 3. Freeze-critical list (ranked; areas are rough estimates)

| # | item | area |
|---|---|---|
| 0 | One ISA: make bisa.ml equal bdecode plus what's adopted; retarget the compiler and checker to bdecode+tport and re-measure the 49 instances and the held-out set before freezing anything | 0 |
| 1 | Nets as lut3 (a, a_prev, b), N-cycle filter, level and fired as event sources, PSTAT on pseudo-port clears fired | +4.5k |
| 2 | Per-port tick select plus one NCO (replaces M9, fixes slow lines) | +4k |
| 3 | `JAL rd, L` / `JR ra`, deleting CALL, RET and LR | −2.2k net |
| 4 | Item od replacing mode od | +0.4k |
| 5 | ADDT base=now (the rd field is free) | +0.3k |
| 6 | Drive enable gated by a net (uio) | +1k |
| 7 | Stuffing plus NRZI on uio, only if USB FS or CAN-FD is a demo target | +5.6k |

**Removals that pay for it:**
- ON entries 4 → 2: about −9k.
- Drop CHK: `WAIT src, always, L` is already a test-and-branch on any source, channels included.
- PSTART (`bdecode.ml:50`) and DRV (`:55`) become assembler aliases of OUT with keep / seg.
- Mode bit od goes (into the item).
- Optionally, Manchester off the uio class (−3.5k): eth10 uses uo and ui pins, and slower Manchester is software cells.

Ranks 1-6 net out at about −1k; with rank 7 it's about +4.6k. The proposal's list was +10k plus the LUT.

On the parallel jobs: take DBNZ (decode only, general) before fused OUTC/INC. Keep the 4-cycle interlock (variant A) unless a named protocol is lost: B and C add hazard proofs. A clock-out mode is acceptable only if it reuses the lead port's lane output path.

## 4. The single change that matters most

**Make the frozen ISA the one the compiler targets, before freezing.** Today the M1/M2/M3 lowerings, the 1024-word fits and the slot counts are all costed on bisa features the silicon won't have. Rank 7 and the DALI bug show additions picked on that basis can miss real gaps. The hardware piece that makes the convergence cheap is the lut3 nets with event sources (rank 1). They let the compiler drop the whole watch-slot, stable-counter and soft-flag subsystem it assumes, for ~4.5k µm², instead of building it.

Nothing in the repo was changed. The review is also written to the plan file `/home/agent/.claude/plans/you-are-one-of-agile-wigderson-of-4c08d0e4-4584-45ac-855c-a5cb420d3d96.md`. All areas are estimates from PDK cell areas (`dlhrq_1` 27.2, flop 49.0, `mux2` 18.1 µm²), not synthesis.

Suggested follow-up jobs:
- Retarget the compiler to bdecode+tport and re-measure.
- Add a checker error for periods over 8192 cycles.
- Synthesize ON at 2 entries, the lut3 nets and the tick select with `hw/barrel_area.sh`.######## 9c5da17d1f7747b0be18d0bf5dbc3034

# Council review: the programmability maximalist

## 0. The biggest thing the proposal missed is already in the repo

**The silicon has no condition unit.**
- The barrel's event sources are only port txr, rxv, any-flag and "pin is low", plus channels and T (bdecode.ml:70-76, barrel.ml:353-358, bchip.ml:350). There is no pin-high, no edge, no 2-pin condition and no `stable`. The SFLG, EVT, RDP and TSMP ops are missing too.
- Everything above the RTL assumes they exist:
  - proto.mli:229-244 promises 4-input watched conditions;
  - the compiler emits `src_watch` (barrel_lower.ml:274-289, bisa.ml:26-28);
  - the checker budgets "watches ≤ 8" (barrel-checker.md:36).
- Shipped protocols that therefore can't run on the chip as written:
  - I2C target START/STOP: `falls sda &: is scl high` (i2c.ml:40-41), and i2c.ml:110;
  - CAN bus-idle (can.ml:39);
  - eth10 carrier and collision, which nests `stable` at 200 ns = 12 cycles (eth10.ml:19,37-39). Software cannot do that.
- The only workaround is a spare pin's port in stamp mode on a net. That costs a pin per edge source, and still can't do 2-input or held-for conditions.

**Also not in the RTL:**
- Pin `copy` (proto.mli:718).
- The CAN-FD bit-rate switch and transmitter delay compensation, which are an admitted GAP (fanout/can_fd.ml:24-31) because CFG only works while the port is idle (tport.ml:116).

## 1. Verdicts

| | verdict | reason |
|---|---|---|
| M1 | **adopt** | Needed for soundness. The checker must model the RTL's real event sources, not bisa's. Exact anchors on another pin come from stamp mode on a net, so no new hardware. |
| M2 | **modify** | Keep the language. Lower TX codings to the port LUT (below), not to software tables: those cost about 8 ops per 16 cells and halve the bits per word. Example: S/PDIF TX with the LUT plus segment preambles is about 7 ops per 625-cycle subframe, against more than 32 with tables. The preambles can use fixed-level segments because the P bit makes the start level constant. RX stays raw cells plus tables. |
| M3 | **adopt** | About 0.2k; gives jump tables and routine nesting. |
| M4 | **adopt** | Free (language and compiler only). |
| M5 | **adopt, modify** | Do our-clock DDR as one port whose partner column drives the clock (it toggles every bit), not two ports with two OUTs per word. |
| M6 | **modify** | Add 8 chip-wide soft flags as condition-unit inputs. That gives real cross-thread `~on`, which removes the "polling only" limit in minimal-changes.md:324. |
| M7 | **modify** | Generalise it into condition units (§3, #1). Reject the per-pad maj3 filter (1.6k on 20 pads): put the filter in the unit, which a port can read as data through `nsel`. |
| M8 | **modify** | It becomes the LUT's per-item `alt` bit: the same f[9] wire, from the spare P-format bits 3:0 (bdecode.ml:13). `alt` also selects the raw path and the alternate partner level. Adopt M8 as written only if the LUT is rejected. |
| M9 | **modify** | Use 2 shared NCOs whose tick can be any port's count enable: about 3k for all 20 ports, instead of about 7k for 15. The board clock stays the fallback. |
| M10 | **adopt** | Move "inverted line" into the port maps, which gives the exact idle level and edges with no XOR per word. |
| LUT | **adopt, reshaped** | The proposal under-claims the TX side and over-builds the RX side (cell-pair decode, violation flag, 2 state bits). See below. |

**The LUT, tested hard:**
- **TX table:** 8 entries indexed by {bit, phase (the a or b half), previous pin level}.
  - Covers NRZ and inverted NRZ, NRZI (USB and HDLC), both Manchester conventions, differential Manchester, biphase-mark and biphase-space (S/PDIF/AES3), unipolar RZ, and IrDA-SIR (a/b = 3/16 and 13/16).
- **oe maps:** 4 entries indexed by {level, alt}. Covers od, pp, open-source, and I3C's per-item switch (M8).
- **Partner column on the paired pin:** 16 entries indexed by {bit, phase, previous level, t}, where t toggles every bit.
  - Covers a clock-out with pause (SPI modes 0-3, JTAG, SWD, SD, MDIO), which replaces the separate clock-out-mode job.
  - Also covers the SpaceWire DS strobe (bit ⊕ t), ARINC bipolar RZ, USB D− (D− = ~D+), and RS-485 DE timed exactly to the stop bit (Modbus RTU, DMX, Profibus).
  - With an alt level for both pins it gives USB SE0.
  - A "stall while the partner reads low after release" mode bit gives I2C clock stretching.
- **RX map:** 4 entries indexed by {sample, previous sample}. Covers inversion (S.BUS) and NRZI decode. With the existing Manchester-RX edge mode it plausibly decodes biphase-mark as well; that needs verifying.
- **Cost:** about 1.7k per driven port gross. Taking out Manchester TX, od, M8 and clock-out mode (about 0.5k) leaves about 1.1k net. With the partner column only on even pins, the total is about 13k.
- **What it does not replace:** readback/arbitration, segments and Manchester RX are already general; keep them. Stuffing changes timing, so it is not a LUT function.
- **A full per-port micro-sequencer** (PIO-like: an 8×16-bit store plus a sequencer) would be about 3.5-4k per port, or about 75k for 20 ports. That is over the headroom and breaks the exact tport_props contract. Reject.

## 2. Missed protocols and features, with the smallest general fix

| need | why today fails | fix |
|---|---|---|
| I2C target, CAN idle, eth10, USB SE0, `wait (rises p)`, `is p high` | no condition hardware (§0) | condition units |
| **USB Full-Speed, 12 Mbit/s (P = 5)**: the first "can it do USB?" question | soft NRZI and stuffing need about 5 ops per bit | port stuffer plus the LUT's NRZI and the RX map (8-bit words at 1-2 slots) |
| **CAN-FD bit-rate switch and TDC** | one timing per transfer; CFG only while idle | a second (a, b) timing set chosen by an item flag. It takes effect from the previous item's read, which is exactly CAN's "at the sample point". Optional: delayed readback for TDC. |
| RS-485 DE (Modbus RTU, DMX, Profibus) | needs a second port in lockstep, or software | LUT partner column |
| 8-bit parallel buses: 8080 LCD, DVP camera, HUB75, ONFI NAND | only one lane leader (bchip.ml:19-20) | lane leaders also on uio[4] and uo[0] (about 0.7k each) |
| Variable-length RX ends (HDLC, USB) once destuffed in the port | tport has no partial word (bisa assumed one) | deposit the partial word plus a bit count on a stuff error or a condition-unit event |
| Copies, MITM forwarding, "glue" (an emulator's bread and butter) | not in RTL | route condition-unit outputs to uo/uio pads (about 4k) |
| Reading a pin or condition into a register | no RDP or EVT in RTL | EVT rd, src, reusing the WAIT source mux (≤1k) |

## 3. My freeze-critical list (ranked; areas are estimates)

1. **Condition units: 8 chip-wide, replacing the 4 nets.** About 17k gross, about 15k net.
   - Each unit: 2 selectable inputs (pins or the 8 soft flags), the previous value of input 0 (for edges), and the unit before it (so units chain) feed a 16-bit LUT. Then an optional 8-bit held-for counter (on 4 of the units) and a maj3 filter.
   - Outputs go to event sources (bdecode kind 3, indices 24-31 are free: no format change), to the ports as nets (csel/nsel), and optionally to pads.
   - Also add SFLG for 8 chip-wide soft flags, and EVT.
2. **Port line maps:** the TX table, oe maps, alt bit, partner column on pairs, RX map and stall bit. About 13k net, after removing Manchester TX, od, M8 and the clock-out mode.
3. **Port stuffer on the 8 uio ports:** insert after N equal bits (of one value, or either), drop and flag on N+1, raw items bypass it; plus the partial-word deposit. About 7k. Gives USB FS and frees slots for CAN (3 slots today), HDLC and USB LS.
4. **A second timing set per port:** an item flag selects a1/b1 (uio only). About 6k. Gives CAN-FD BRS, and in general switching rate mid-frame.
5. **M3** JR and CALL L, rd: 0.2k.
6. **2 shared NCO ticks**, replacing M9: about 3k.
7. **Lane leaders** on uio[4] and uo[0]: about 1.4k.
8. Decode-only ops from the other jobs (DBNZ, fused OUTC/INC): support them.

**Total: about 46k of the 65k headroom.**

**To pay for it, remove or simplify:**
- Manchester TX, the od mode, the clock-out mode, M8, the per-port M9 and the pad maj3 (already netted out above).
- Optionally, cut the 5 ui ports from d16 to d8, saving about 7.5k. Measure the spi_target cost first.
- The largest lever is outside the ISA and port: bchan costs 47.5k (barrel-rtl.md:65). Cutting from 8 to 4 channels might save about 20k, but that needs a study.

## 4. The single change that matters most

**Condition units.** They are the only item that fixes protocols the repo already ships: the I2C target, CAN and eth10 run on the DSL, compiler and checker today, but the silicon lacks the hardware they assume. They are also the most general thing you can freeze: user-programmable glue logic (any 2-4-input event, edge, held-for or filter, a derived clock such as data-strobe XOR or quadrature, cross-thread flags, and pin copies) costs about 15k and is used by protocols nobody has listed. And nothing after tape-out can add it.


# Verification/timing-hawk review of minimal-changes.md

## Before the verdicts: the proposal sits on a machine that won't be taped out

- **H1. The compiler emits ops the RTL doesn't have.**
  - `compile/barrel_lower.ml` emits TSMP, RDP, SFLG, EVT, watch sources, hunt (PSTART mode 3), PSTART on a watch, ADDT now/stamp, POP nowait, and PCFG fields 3-7 (e.g. :2506, :2861).
  - None of these are in `hw/src/bdecode.ml:23-76`. tport's CFG has only fields 0-2 (`tport.ml:116`).
  - Nothing in `compile/` references Bdecode or Tport.
  - So "all 49 fit" (barrel-isa-ab.md:11-21) is a result about bisa.ml's study machine. minimal-changes.md:299-302 calls this a "precondition"; it is the main freeze issue.
- **H2. The checker counts hardware the RTL lacks.** It allows 8 watch slots, 8 soft flags and stable counters per thread (barrel-checker.md:36, barrel_model.ml:212-230). The RTL's only watch source is "the port's synchronised pin is low" (bdecode.ml:75): no edges, no "pin high", no stable, no combinations. These shipped programs depend on them:
  - i2c START/STOP, `falls sda &: is scl high` (i2c.ml:40-41);
  - CAN `bus_idle` (can.ml:39);
  - eth10 carrier/collision, stables nested in stables (eth10.ml:19-39);
  - onewire presence.
- **H3. A late or out-of-range @T silently gives the wrong delay.**
  - The delay is `wp_t - time - 3`, computed in W with no range check and no busy check (barrel.ml:580).
  - The segment count keeps the low 12 bits, and 0 means 4096 (tport.ml:112-113).
  - So a late @T, one more than 4095 cycles ahead, or one on a busy port is wrong by up to 68 µs, with no flag. The contract requires an idle port (tport.ml:147-152).
- **H4. Long or stale T values alias.** "T reached" is `~msb(time - T)` over 16 bits (barrel.ml:348). A T more than 32767 cycles away, or a T left stale by an unbounded host POP, reads as "not reached" for up to 546 µs.
- **H5. Slow lines exceed the port's counters, and the checker doesn't notice.**
  - The port's phases are at most 4095 cycles (w = 12).
  - The checker table passes DALI as a period line at P = 50000, and IR at P = 67500 and CEC at P = 144000 as pulse lines (barrel-isa-ab.md:129-150).
  - I found no 4095/4096 limit anywhere in barrel_model.ml.
  - Stamps wrap at 2^16, so widths over 1.09 ms alias: the NEC 9 ms leader, the CEC 4.5 ms start bit.
- **H6. The issue rate assumes evenly spaced slots.** The checker assumes it (barrel_model.ml:9, :55). The RTL gives a gap of 8 for slots {0,1} (barrel-rtl.md:31-33), and nothing checks the table that is actually loaded.
- **H7. Replay is not modelled.** An item refused in W replays (barrel-rtl.md:132-136), costing +g. On their-clock lines whether it happens depends on the other side's clock phase. The checker has no term for it.
- **H8. The proofs don't cover what ships.**
  - tport_props runs at d=4, w=3, with lanes off and silicon=false (tport_props.ml:44-56). So the lanes and the latch storage that ship are unproven.
  - barrel.sby proves the scheduler only (barrel_props.ml:1-18). No per-instruction RTL-vs-ISA proof exists, so "barrel.sby gains the PC-from-register path" (minimal-changes.md:157) has nothing to extend.
- **H9. Unassigned opcodes decode as NOP** (bdecode.ml:67). A corrupted SPI load or a compiler bug runs silently. Also, opcode 63 is not free: it is the NOP (bdecode.ml:131).

## 1. Verdicts

| item | verdict | reason / change |
|---|---|---|
| **M1** anchored timing | **modify** | Right diagnosis. Add these checker rules: @T needs an idle port and 4 ≤ T−w ≤ 4098 (H3); any T distance is under 2^15 − g, and longer waits are chained (H4, LIN slots); P ≤ 4095 per phase unless prescaled (H5); slots must sit 4 apart (H6); +g on item ops that can replay (H7). Back the windows with a silicon `late` flag (§3 #2), so a broken promise is visible on the board, not only in interp jitter mode. Prefer exact anchors from condition-unit stamps over WAIT-quantised ones: windows then become points again. Rule 3 (`~min_gap`) is only needed for counting loops once edges are latched. |
| **M2** line alphabets | **adopt** (language) | Software tables keep the hardware proofs unchanged. For the port side, see the LUT row. |
| **M3** routines | **modify** | Adopt `CALL L, rd` and `JR ra`. JR may only target a CALL link or a compiler-certified bounded table (BLTUI guard first), and translation validation gets the target set as a certificate. Make unassigned opcodes FAIL (H9). Keep the 1-level LR: GPR pressure is already the code-size problem (LD/ST is 20-25% of CAN/LIN, barrel-isa-ab.md:257). |
| **M4** CRC accumulators | **adopt** | Language only. Recheck CAN slots afterwards, since spilled pairs add LD/ST. |
| **M5** both edges | **adopt** | With clock-out mode it becomes one port's timer, not two ports aligned on @T. |
| **M6** shared vars | **modify** | One-word vars only: a var over 16 bits can be read torn. 1-bit shared conditions go into the condition unit's soft flags, which gives real cross-thread events at no extra cost. That contradicts §6's "would need per-thread hardware". |
| **M7** lut2 nets + maj3 | **modify** | lut2 over levels can't express i2c START (an edge qualified by a level) or eth10's chained stables. Fold it into the condition unit (§3 #3), whose entries 0-3 drive the port nets. Keep the per-pad maj3 filter, with its fixed +latency added to the checker's pin time. |
| **M8** od per item | **adopt** | About 0.2k; one more term in the pin property. The motivation is weak: an I3C target at 12.5 MHz is out anyway because of the round trip. Real users are I3C at reduced rates and the 1-Wire strong pull-up. |
| **M9** fractional timer | **reject** | It adds a b/b+1 sequence to every port ghost and to the checker. A 1-cycle (16.7 ns) jitter is ≈0.1 UI on S/PDIF's 163 ns cell; AES3 allows about 0.025 UI. The board clock at 61.44 MHz is exact: 10 cycles a cell, 20 a bit for I2S at 3.072 MHz, and the path is 7.0 ns. That saves the proposal's 7k. |
| **M10** semantics fixes | **adopt** | Compiler only. `~inverted` needs no pad hardware. |
| **LUT** | **reject** | About 192 config bits per port. Driving a partner pin couples two ports' ghosts, so port proofs stop being local. RX violation decode adds state. Replace it with two mode bits, `rel` and `inv` (level := previous level XOR cell; segments relative too). That covers NRZI, NRZ-M/S, biphase-mark/space (S/PDIF, AES3), FM0 and differential Manchester, at about 50 µm² a port and one XOR in the ghost. |
| other job: issue rate | A keep; C only if the gap stays a function of the slot table alone (no load-use or branch penalties that depend on the instruction mix); **B reject** | barrel_model costs IR-level op counts × g. A rate that depends on the instruction mix can't be bounded from the IR, so the checker would have to analyse the compiled code and xcheck's one-sided bound would break. |
| other job: OUTC/INC | adopt, with a rule | POP+OUT over a W replay would double-pop. So OUTC blocks in X while a keep word is in flight (no replay is possible then). |
| other job: DBNZ, clock-out | adopt | Clock-out removes the obligation to start two ports on one @T. |

## 2. What the proposal missed

1. **Watched conditions are missing from the RTL (H2).** As listed above, i2c, CAN bus idle, the eth10 carrier and collision checks, the onewire presence pulse, the DMX/LIN break and USB SE0 can't run as written. Smallest general fix: the condition unit (§3 #3).
2. **There is no "pin high" event, and edges are not latched.** A WAIT samples every g cycles, so `rises p` (one cycle, "not remembered", proto.mli:243) is missed about 7 times in 8 at 1 slot. Fix: sticky fire bits in the condition unit, and change the language to "edges are remembered from the step's start".
3. **Exact responses to an input edge.** Examples: the 1553 RT response (4-12 µs), the LIN response, the UPDI guard time, the PS/2 host start. Fix: a 16-bit stamp per condition entry, then `SETT stamp+Δ` and @T. That is exact, and removes M1's g−1 jitter.
4. **Slow lines (H5).** DALI, CEC and IR NEC. Fix: a 2-bit per-port prescaler (×1/×16/×256), reset at each event so timing stays exact, applied to stamps too. About 0.3k a port. Alternatively, checker limits plus chained segments.
5. **CAN FD data phase at 2 Mbit/s or more, HDLC at 2 Mbit/s or more.** Soft stuffing needs about 5-10 ops a bit, against P ≤ 30 at g ≥ 4, so no slot count works. The general fix is port bit stuffing (a run of k equal bits or ones, insert/remove, a stuff-error flag) on uio. It makes bit positions depend on the data, so I'd take it only with interval due/deposit rules (earliest due = no stuffing) and the stuff count in PSTAT. Measure it first; it is not on my freeze list.
6. **Out of reach; say so in the write-up:** USB FS, MII/RMII, SPI target above about 15 MHz, an I3C target at full SDR speed.

## 3. Freeze-critical list (ranked)

| # | item | area (rough) | proof obligation |
|---|---|---|---|
| 1 | **One ISA.** bisa.ml becomes the single source that generates bdecode's decode. Compiler and checker target tport. Run all 49 instances on the RTL sim. Unassigned opcodes FAIL. | ~0 | the RTL-vs-ISA trace check (prior-art #4) becomes possible |
| 2 | **Timing guards.** W checks @T range and port idle; a sticky port flag `late` (an event source the thread can FAIL on). A sticky T-reached per thread. | ~1.3k | one W property; one ghost flag |
| 3 | **Condition unit, 8 entries, chip-wide.** Each entry: 4 inputs (synced pins with level/rise/fall/either, other entries, 8 chip soft flags) → 16-bit LUT → optional 16-bit stable counter → sticky fire bit + 16-bit stamp. Entries 0-3 drive the nets (this subsumes M7). Uses free source indices kind 3, 24..31. Plus the maj3 pad filter. | ~20-25k + 1.6k | small SBY ghost like pin_share.sby; fixed latency (sync 2 + 1) |
| 4 | OUTC/INC (with the no-replay rule) and DBNZ | ~1k | decode; W-path property |
| 5 | Clock-out mode on uio and uo | ~4k | clock level = phase in the ghost |
| 6 | `CALL L, rd` and `JR ra` | 0.2k | PC from a register |
| 7 | od per item (M8) | 0.2k | pin term |
| 8 | `rel` and `inv` mode bits (replaces the LUT) | ~1k | one XOR |
| 9 | per-port prescaler, optional | ~6k | tick enable, reset per event |

Total is about 32k without the prescaler and about 38k with it, inside the ~65k headroom.

**Remove or simplify to pay for it:**
- Drop `es` and Manchester RX from the uo class (~3-4k). uo pads only read back their own output (barrel-rtl.md:101).
- Drop the 4 standalone net muxes (~1k); the condition unit drives the nets.
- Don't take M9 (−7k against the proposal) or the LUT.
- In software: delete the study-port model (`Fifo`, `study` in barrel_model.ml:46-50). xcheck then compares against one machine.
- Before freeze: extend tport_props to lanes, and prove the silicon latch build equivalent to the sim build (eqy).

## 4. The change that matters most

**Make the compiled code target the ISA and port that will be taped out (§3 #1).** Today the DSL → compiler → checker chain targets bisa.ml's study machine. bdecode.ml and tport are a different machine, with different opcodes, no watch unit, no TSMP, no hunt, and 16-bit items instead of 32-bit FIFOs.

Until they are one machine:
- every word and slot figure, and every "protocol shown", is unverified for the silicon;
- the RTL-vs-ISA proof, translation validation and the end-to-end claim have nothing to connect.

Doing this also settles the freeze list from evidence: the retarget will fail on exactly the hardware the language already promises (the watched conditions, H2), which is why the condition unit is #3. Everything in M1-M10 should be decided after it.

I changed no repo files. The review is also saved in the plan file. Nothing was run beyond reads and greps: the area figures are estimates, and the soundness holes are from code reading, not reproduced in simulation.


Suggested follow-up jobs:
1. Retarget barrel_lower to bdecode+tport and run all 49 instances on the RTL sim.
2. Add checker rules for @T range/idle, T distance, phase ≤ 4095 and slot spacing.
3. Prototype the condition unit and measure its area.
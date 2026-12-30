# Area study 2: ISA and hardware minimisation at R5 (measure only)

Branch r5-area2 off dsl-v4 19cee1b. This is a study: nothing here changes a
default build. The variants are tokens in the environment variable `AREA2`
(hw/src/area2_var.ml; read by barrel.ml, bdecode.ml and bchip.ml), and the
compiler gets `CORE_NREGS` / `CORE_RASTAT` (core_lower.ml). With both unset,
the RTL and the code are the same as dsl-v4's.

**Method.** `hw/pkg_area.sh R5` per variant (yosys with the abc area script,
CMOS5L typ, OpenSTA without wires; no PnR), one run at a time, with yosys
under 1.5 GB (tools/area2/run.sh). Base **R5 = 348,036 µm², 9.18 ns**. A
second base run gave the same 348,036, so the flow is deterministic. Still,
any structural change moves abc's result by about ±1-2k, so deltas under
~1.5k are noise.

Compiler side: tools/area2/area2_regs.ml lowers every core process in
dsl/core/boards/registry.ml on its own (83 processes; pin k on port k; host
names local, no code sharing; flash_reader is refused because of its lanes
placement). It reports words, slots (Core_time) and op classes. The images
of the 23 board instances are from corec at R5 (`LIST=1`).

Numbers: pkg_area µm², with the delta from 348.0k and the longest path.

## 0. Summary for the owner (A/B list)

| # | candidate | area (measured) | path ns | risk | effort | recommendation |
|---|---|---|---|---|---|---|
| 1a | ISA trim: INC, POP nowait, SAR, TST, ADDC/SUBC/CMPC, SEL, INS, BREV (+ PUSH/POP pair, PCFG mode from a register: 0 hardware) | **-2.7k** (345.3k) | 9.02 | low | S (W4 style: bisa, bdecode, formal-isa, Bisa bump) | **remove** |
| 1b | RDP, EVT | (in 1a's first cut: INC+RDP+EVT+nowait+CIN cnt+IN raw -2.6k) | | high: the core emits both | | **keep** |
| 1c | CIN cnt (cond counter read) | ~0 alone | | medium: the core cannot read a counter today, but quadrature (set 2) needs it | | **keep, generalise** (give the core an expression that reads a counter) |
| 1d | IN raw | ~0 | | high: qspi lanes use it | | **keep** |
| 2 | RF 8 -> 6 regs a thread | **-7.6k** (340.4k) | 9.05 | medium | M (3-bit fields stay, compiler nregs 4) | A/B: words +5.4%, 0 slot change |
| 2 | RF 8 -> 4 regs a thread | **-13.5k** (334.6k) | 9.19 | high | M | A/B: words +14.3%, lin / sd / modbus / jtag images past 1024 |
| 2 | RF 8 -> 16 (reference) | est. +15-17k, plus a re-encoded ISA (4-bit register fields) | | | L | not proposed |
| 3 | hunt (hs) off lead + uio; hunts as coder rows | **-3.4k** (344.6k) | 9.21 | high | M | **keep hs**: clocked hunts (sd, biss) cannot use the coder, usb_ls's 9-cell SYNC needs 10 rows |
| 4 | one event mux for the 2 ~on entries (checked in turn) | **~0** (348.0k) | 9.09 | medium | S | **keep** (no gain) |
| 4 | WAIT's 2nd source only T (deadline) | **-1.5k** (346.5k) | 9.57 | low | S | **generalise**: 2 events -> EVT poll (as > 2 already is) |
| 5 | CRC 4 bits an op (no W steps) | **-7.2k** (340.8k) | 9.37 | medium | S-M | A/B (eth10 and CAN FD at the limit) |
| 5 | CRC 2 / 1 bits an op | -10.5k / -12.0k | 9.03 / 9.18 | high | | no |
| 5 | CRC 16-bit only (no wide) | **-11.8k** (336.3k) | 9.14 | high | M | **keep wide**: eth10, CAN FD, USB PD, FlexRay need CRC-17..32 |
| 5 | CRC polys 4 -> 2 | **-3.2k** (344.8k) | 9.18 | medium | S | A/B (3 polys: CAN FD; combos) |
| 6 | wd_q / f_q (29 bits) off the port bus | est. ~+1k area, -29 x 6 sinks of wire | | low (semantics unchanged) | M | **routing lever**, measure at PnR |
| 6 | cond counters 4 -> 2 | -5.9k (area-levers, C) | | high | | keep |
| 6 | X-stage decode (known) | -5.2k (area-c 7.3) | 7.73 barrel | low | S | still open |

**Sums against R5 (348.0k pkg_area; dsl-v4's R5 recorded ~345k pkg_area / ~335k LibreLane synth):**
- low-risk set (1a + 4 wait1), measured together: **345.0k, -3.1k** (8.97 ns). Adding X-stage decode (-5.2k) and the pin_low sources (-0.8k, area-c), both low risk: ~**-9k** -> ~339k (not measured together).
- low + medium set (1a, wait1, polys 2, CRC 4 bits an op), measured together: **334.7k, -13.3k** (9.10 ns). With RF 6 (medium, about -7.6k): ~327k.

Main reading: the "unused ISA" is cheap (~3k). The real levers are the
datapath widths: RF depth, CRC bits per op, CRC width. Each costs code, or
line rate on named protocols. The event-mux copies cost far less at R5 than
area-c's source split suggested (10.8k for 4 copies): abc already shares most
of the 128:1 decode, so removing 2 of 4 copies saves 1.3k (measured, `onalt,wait1`).

## 1. ISA ops the core never emits

Op classes over the 83 core processes at R5 (area2_regs OPS). The 23 board
images come from corec, which also sees CALL / RET (151 / 36 uses, from
shared code past the word budget) and one IN raw (qspi).

| op | core uses | old jsc (area-c §6) | hardware it holds |
|---|---|---|---|
| INC (IN + PUSH fused) | 0 | 0 | ch mux, fused decode, mem_din mux |
| POP nowait | 0 | 31 | the W zero source, a flag source |
| POP pair / PUSH pair | 0 | 1 (PUSH pair) | none (a hint bit) |
| PCFG mode from a register | 0 (PCFG a / b / x from a register: 46 / 46 / 14) | 0 | none (decode) |
| CIN, CIN cnt | 0 | CIN cnt (some) | c_q read path (stamps 0 at R5: only the counter) |
| IN raw | 1 (qspi lanes) | 1 | right-shift bypass |
| RDP | 6 (wiegand, i2s rx/tx, i2c: the `Pin` expression) | | pin_lvl mux (bsrc) |
| EVT | 22 in 8 procs (Wait with > 2 sources: the poll) | | shares WAIT's ev0 |
| ANDN r | 2 (biss) | 0 | one ALU leg |
| SAR, TST, ADDC, SUBC, CMPC, SEL, INS, BREV | 0 | 4, 2, 3-44, 215, 175, 88 | sar bit, carry chain / Z chain, SEL mux, INS mask and merge, BREV input reverse |
| CRC wide | 0 (the core is 16-bit) | 52 (eth, can_fd) | the low 16 bits of the CRC engine + poly latches (see 5) |
| B always | 0 (JMP) | 0 | none |
| WAIT with 2 events | 4, test benches only (wait_leader, mon_sender, mon_into_sender, until_reader) | | the ev1 mux (see 4) |

Sources the core uses: wait0 T 120 / level 67 / rxv 26 / fired 18 / room 4 /
event, data, txr 1-2; wait1 never 156 / T 79, other 4; on: fired 30 / event 4 /
data 1. **pin_low sources: none** (the core reads pins by RDP or a cond level).
~on entry 1: only usb_device and i2c_node.

### 1a. Low-risk trim

| | INC | POP nowait | ALU: SAR TST ADDC SUBC CMPC SEL INS BREV | pair hints, PCFG mode r |
|---|---|---|---|---|
| (a) area | measured together: **345,327 µm² (-2.7k)**, 9.02 ns | | | 0 hardware |
| (b) why added | ISA A rev 2 (c18bbd3, 2026-12-25): fused port-channel ops for FIFO streams; barrel-isa-ab.md 7.2 already said "marginal: drop unless the FIFO streams grow" (-11 words over 49 programs) | rev 2: polling a FIFO without blocking (jsc's `stream` with a room or level check) | ISA A (a3fcb23): ADDC family for 32-bit times and LIN's end-around carry; SEL / INS / BREV for jsc's field packing and MSB-first lines | rev 2 hints; PCFG r for run-time rates |
| (c) users today | none | jsc 31; core 0 | jsc only; core 0 | none |
| (d) could need | eth10 / sd block streaming (IN + PUSH is 2 ops; at 6 cycles a bit a 16-bit word is 96 cycles, 12 ops at 1 slot: room for both) | a non-blocking channel check: the core's `Ev (Data c)` in an If does this (EVT) | 32-bit arithmetic is library code over 16-bit words (core rule); INS / BREV: msb-first is in the port (OUT msb, IN msb) | none |
| (e) without it | IN + PUSH (+1 word, +1 issue a word) | EVT + B (+1 op) | ADDC: ADD + B C + ADD #1 (+2); SEL: B + MOV (+1-2); INS: AND + SHL + OR (+2); BREV: IN/OUT msb, or a table | - |
| (f) risk | low | low | low (none emitted, all composable at a few ops; no line-rate path depends on them: msb reversal is OUT / IN's) | none |

### 1b-1d. Kept

- **RDP, EVT**: the core lowers `Pin` to RDP and a Wait over more than 2 sources to an EVT poll (core_lower `wait1`). Removing them takes the
  `Pin` expression and the multi-way Wait. High risk; ~0.5k between them.
- **CIN cnt**: no core expression reads a condition counter (`Count` is visible only through Fired / Level via `Count_to`). The quadrature
  encoder in held-out set 2 (A/B edges at 1 MHz, a position count) needs the count without software per edge (60 cycles an edge, 7 ops at
  1 slot: marginal). **Generalise**: a core expression for the counter (CIN cnt) instead of removing it.
- **IN raw**: qspi's lanes (`IN ... raw`, corec). Keep.

## 2. Register file: 8 / 6 / 4 registers a thread

The brief assumed 16 today. **R5 has 8 registers a thread** (r0..r7: 4 latch
pairs, 3-bit fields; barrel.ml `regfile`). core_lower keeps r0, r1 as
expression temps and allocates vars into r2..r7 (`nregs = 6`) by an
interference coloring, most used first. The rest go to the page (LD / ST).

**(a) Area** (variant `rfpairs=k`: pairs past k read 0; the fields stay 3 bits):

| regs a thread | pkg_area | Δ | path |
|---|---|---|---|
| 8 (R5) | 348,036 | | 9.18 |
| 6 (3 pairs) | 340,389 | **-7.6k** | 9.05 |
| 4 (2 pairs) | 334,574 | **-13.5k** | 9.19 |
| 16 (est.) | ~+15-17k, plus 4-bit fields (an ISA re-encode) | | |

**Liveness** (CORE_RASTAT: colors that the same greedy coloring needs with
no limit, so the most vars live at once; plus the 2 temps; expression spill
depth was 0 everywhere except mdio, 1):

| process | vars | colors (regs for vars) | spills at 6 vars (8 regs) | at 4 (6 regs) | at 2 (4 regs) |
|---|---|---|---|---|---|
| lin_node | 44 | 30 | yes | yes | yes |
| modbus master | 34 | 21 | yes | yes | yes |
| sd_host | 17 | 10 | yes | yes | yes |
| jtag_host | 13 | 8 | yes | yes | yes |
| wiegand, swd, i2s audio_rx | 6 | 6 | - | yes | yes |
| sent, anchorer | 7 / 6 | 5 | - | yes | yes |
| i2c_node, audio_tx, audio_clocks | | 4 | - | - | yes |
| 13 more (wider, saturator, mdio, encoder_master, ...) | | 3 | - | - | yes |
| the other ~50 | | <= 2 | - | - | - |

**Cost of spilling** (all 83 processes lowered at nregs 6 / 4 / 2; words; slots by Core_time):

| regs a thread | words | Δ | sum of slots (>8 = 9) | processes whose words change |
|---|---|---|---|---|
| 8 | 9,065 | | 196 | |
| 6 | 9,553 | **+488 (+5.4%)** | 196 | 12: lin +174, sd +76, usb +72, master +67, nrzi_stuffer +32, jtag +26, swd +18, wiegand +8, sent +6, anchorer +5, audio_rx +4 |
| 4 | 10,359 | **+1,294 (+14.3%)** | 192 | 21: lin +354, sd +255, master +193, usb +107, anchorer +68 (64 -> 132), nrzi_stuffer +75, jtag +78, ... |

Each spilled access is an LD or ST: one more op and one more issue on the
path. No slot count got worse at 6 or 4. (i2c_node goes 8 -> 4 slots at 2
regs. That is a scheduling artefact of the check; it is no gain.) The word
cost is what bites: at R5 the images of lin (1019 words), sd (1042,
refused), probe_and_can (1035, refused) and usb_ls (951) are already at the
1024-word program SRAM. +5% puts lin and usb at or past it before code sharing.

| (b) why | barrel-study (r1): "RF 8 x 16, pairs r0:r1 .. r6:r7 for CRC-32 and 32-bit times"; bisa 3-bit fields; barrel-isa-ab: "that is all of them" |
|---|---|
| (c) users | every board. Colors needed above 6: lin, modbus, sd, jtag |
| (d) could need | held-out protocols are 1-2 processes with small state (the set 1-4 tables list no register gap). Large-state protocols are BACnet MS/TP, POCSAG BCH and FlexRay (many vars, like lin / modbus) |
| (e) without | above: +5.4% / +14.3% words, about +1 issue a spilled access in a loop |
| (f) risk | 6: medium (words, the 1024 budget; the compiler could recolor around blocks first). 4: high |

## 3. The hunt (hs) as coder rows

**(a)** `nohs` (hs off the lead and the uio port): **344,615 (-3.4k)**, 9.21 ns.

**(b)** ISA A rev 2. barrel-isa-ab 7.2: hs took eth_rx from >8 slots to 1 (the SFD). It is kept on lead + uio (area-levers; arch §3.2: "short patterns can be coder rows").

**(c) Users:** usb_ls (nrzi, the 9-read SYNC 1 0000000 1), sd (CMD response and DAT start bit, on our clock), biss (start bit, clocked), fb_receiver (a 0 start bit), coded / misc_fuzz benches, hunter (0x7E). The coder already has hunt rows (`Linecoder.hunt`: the KMP automaton of the pattern, rx_only; eth_rx = manchester + 4 rows).

**Fit as rows** (a pattern of k cells is k rows, on top of its code's rows, in the one shared bank of R = 8):

| pattern | code rows + hunt rows | fits R = 8? |
|---|---|---|
| eth10 SFD end 0101 | manchester 2 + 4 = 6 | yes (already so) |
| usb_ls SYNC as hunted today (9 reads) | nrzi 1 + 9 = 10 | **no** |
| usb SYNC end shortened to "0 1" (needs the idle line before it) | nrzi 1 + 2 = 3; with the usb stuffing code 7 + 2 = 9 | yes / **no** |
| HDLC flag 01111110 | 8 (+ hdlc code 7) | **no** |
| hunter 0x7E | 1 + 8 = 9 | **no** |
| fb / uart-like start bit 0 | 1 + 1 | yes |
| sd start bit, biss start | on Clock_out / Clock_in timing | **no: the coder is illegal with ck / co** (tport legal configs) |
| POCSAG 32-bit sync | 32 | no (and hs is 16 bits too) |

The rows are shared by every line of the image, so even the patterns that fit take rows from the other codes.

**Line rate:** USB FS (5 cycles a bit) cannot hunt in software. At 8 slots a
thread issues every cycle, which is 5 ops a bit, not enough for a shift,
compare and branch with stuffing. So USB FS needs either the port hunt or
rows (and with rows, the usb code plus the SYNC end is 9 > 8).

**(e)** Without hs: the clocked hunts (sd, biss) go to software bit loops (sd at 16 cycles a bit: 2 ops a bit at 1 slot; a hunt loop is >= 3: 2 slots or a slower clock). usb_ls needs a shorter pattern, or R = 10 rows (+~0.4k a row in the bank plus each port's row mux).
**(f)** High. **Keep hs** on lead + uio. Generalising the coder to clocked timing (so a hunt could be rows on sd / biss) is a separate, larger item.

## 4. The event-source mux

**Today** (barrel.ml): one 128:1 mux per use. That is 2 in F (~on entry 0, 1 of the fetched thread) and 2 in X (WAIT src0, which EVT shares, and src1).

| variant | pkg_area | Δ | path |
|---|---|---|---|
| R5 | 348,036 | | 9.18 |
| `onalt`: one mux for the 2 ~on entries, checked in turn (a per-thread toggle, 4 flops) | 347,973 | **~0** | 9.09 |
| `wait1`: WAIT src1 only T / always / never (no second general source) | 346,495 | **-1.5k** | 9.57 |
| both (2 general muxes left) | 346,708 | -1.3k | 9.05 |

So area-c's 2.7k a copy is a share of a mostly shared structure. After abc the copies cost little. A single mux for every thread and use is not worth the latency:
- **Sketch, one mux for all four uses:** F and X need sources in the same cycle for different threads, so one mux serves one use a cycle (a round robin over on0, on1, w0, w1). It adds up to 3 cycles to every wake and every ~on fire.
- The ~on check could move to X, using X's mux when the op is not a WAIT or EVT. That costs a redirect (the ~on target fetched 2 cycles later) and breaks "On acts at once" (fuzz F4) unless the check also runs at the ON itself.
- Estimated saving under 2k, against 1-3 cycles on every event. **Not recommended.**

| | onalt | wait1 |
|---|---|---|
| (b) why | barrel-study: "16:1 event mux x5 (wait + 4 ~on)"; ~on 4 -> 2 at the packages (area-levers) | barrel-study: "W: src0, src1 (timeout)": src1 was the deadline; generalised to a second event later |
| (c) users | entry 1: usb_device, i2c_node | 2 general events: 4 test benches only |
| (d) could need | protocols with 2 preemptions (i2c START + STOP, usb reset + EOP) | Wait for one of 2 events, no deadline (e.g. data or a pin) |
| (e) without | at most +1 issue of the thread for the other entry; priority between the two by toggle unless the ON sets the toggle | that Wait becomes the EVT poll (as > 2 sources already is): 2 ops a round, so the wake is up to ~2 issues later |
| (f) risk | medium (a semantic change for no area): **keep** | low: **generalise** (a Wait's second source is the deadline; more events are the poll) |

## 5. CRC

Today: one CRC op steps 1..8 bits (steps 1-4 in X, 5-8 in W) over a 32-bit
MSB-aligned engine, with 4 chip-wide 32-bit polys (latches).

| variant | pkg_area | Δ | path |
|---|---|---|---|
| R5 (8 bits an op, 32-bit, 4 polys) | 348,036 | | 9.18 |
| `crcw=0`: 4 bits an op (X steps only) | 340,786 | **-7.2k** | 9.37 |
| `crcx=2,crcw=0`: 2 bits an op | 337,526 | -10.5k | 9.03 |
| `crcx=1,crcw=0`: 1 bit an op | 336,016 | -12.0k | 9.18 |
| `nowide`: 16-bit CRCs only (low engine half and poly bytes gone) | 336,273 | **-11.8k** | 9.14 |
| `polys=2` | 344,794 | **-3.2k** | 9.18 |
| `polys=1` | (generator refused a 1-input mux elsewhere; ~-4.8k by extrapolation) | | |

An iterative CRC (the same op held 2 cycles, 4 bits a cycle) has crc4's area
plus a small stall control. It costs no words, but it costs an issue: in
slot terms it is the same as 2 ops. Moving the polys to the data SRAM does
not work, because steps 1-4 need the poly in X and a 1P SRAM read lands in W.
The poly as a register operand needs a third RF read port. So the lever is
the number of polys, not where they live.

**Ops a byte, by bits an op:** 8 -> 1, 4 -> 2, 2 -> 4, 1 -> 8.

| board | line | budget a byte at its slots | CRC need today -> at 4 bits | effect |
|---|---|---|---|---|
| eth10 (stretch goal; old jsc) | 6 cycles a bit, CRC-32 | 6 ops at 1 slot (barrel-study: need 2.5-3) | 1 -> 2 | 3.5-4 / 6: fits at 1 slot; at 2 bits 5.5-6: 2 slots |
| USB FS (stretch) with the coder | 5 cycles a bit, CRC16 | 40 ops at 8 slots | 1 -> 2 | fits (8 slots already) |
| usb_ls (core, 8 slots) | 40 cycles a bit | 320 at 8 | 1 -> 2 | fits |
| sd (core, >8 slots unchecked) | 16 cycles a bit, CRC7 + CRC16 | 16 at 1 slot | 2 a word -> 4 | words +~20, the slot check already fails |
| CAN (old jsc), CAN FD (stretch) | 60 cycles a bit at 1M; FD data 7.5-12 cycles a bit, CRC-17/21 | 7.5-12 ops a byte at 1 slot | 1 -> 2 a byte | FD data phase tight; **CRC-17/21 need the wide engine** |
| modbus, biss (core) | 200 / 12 cycles a bit | ample / biss 5 CRC ops a frame | x2 | fits |

| | 4 bits an op | 16-bit only | 2 polys |
|---|---|---|---|
| (b) why | barrel-study: "1 instruction per <= 8 bits"; "CRC8 alone 33 cells -> split X/W" | "width <= 32, MSB-aligned, so one datapath serves every width" (eth CRC-32) | "the 4 polys are a chip-wide table" |
| (c) users | core: modbus, sd, usb_ls, biss, crc_sender (162 ops of n > 4) | wide: old jsc's eth, can_fd (52) | one image uses <= 2 today (usb 5 + 16, sd 7 + 16) |
| (d) could need | eth10 and CAN FD at line rate (stretch goals) | eth10 CRC-32, CAN FD 17 / 21, USB PD CRC32 (set 3), FlexRay CRC24 (set 1), BACnet CRC16 | CAN FD uses 15 + 17 + 21 = 3; BACnet 8 + 16; any 2-protocol combo |
| (e) without | 2 ops a byte; the lowering splits n > 4 (core_lower already splits n > 8) | a 32-bit CRC as two 16-bit halves in software (~4-6 ops a byte) | a poly reload by the host is impossible mid-run: a third CRC in software |
| (f) risk | medium | high: **keep** | medium |

## 6. Other candidates

| candidate | finding | area | risk / reco |
|---|---|---|---|
| **wd_q / f_q on the port bus** (29 of the 80 broadcast bits) | They exist only because the ports' config and pending-command latches need D stable while open (tport §6). A port could load its config latches from its own `buf` flop (load buf on CFG too: the port is idle at a CFG, so buf is free) and keep the 13 item-command bits as gated flops. Then the barrel stops sending the late copy. | est.: the 29 bchip flops (-1.4k) out; the buf load mux and 13 flops for latches a port (+~0.4k x 6); net ~+1k. Wire: 29 bits x 6 sinks fewer | low (no semantic change: Port_spec unchanged, tport proofs rerun). **A routing lever: measure at PnR, not here** |
| cond counters (4, 11.7k) vs port timers | A `Held t` needs a counter that restarts on the pin's edge. A spare port does this only approximately (es + a Seg read), not as the cond contract. | 4 -> 2: -5.9k (area-levers) | high (cec, i2s, modbus, ps2, wiegand use counters): keep |
| host tables (pages, polys, read back 4.4k, prog staging) | The thread read back (PC, flags, T, LR) is debug and test only. The polys are §5. | read back ~4.4k (area-c) | medium (tests and e2e read it): keep for bring-up |
| X-stage decode | known: barrel -5.2k, barrel path 6.67 -> 7.73 (the chip's 9.2 ns path is elsewhere) | -5.2k | low: **do** (no ISA change) |
| ~on entry 1 | only usb_device and i2c_node use it | not measured at R5 (area-levers, 8 threads: ~on 4 -> 1 was -29.2k; per entry a thread ~1k at 4 threads, est.) | high (usb, i2c): keep |
| pin_low event sources | the core never uses them | -0.8k (area-c 7.2, at C) | low: **remove** (RDP and cond levels cover pins) |

## 7. Reproduce

- `tools/area2/run.sh NAME AREA2=<tokens>`: one pkg_area R5 run (yosys under prlimit 1.5 GB). Tokens: `rfpairs=k`,
  `rmop=OP+OP..` (INC RDP EVT, ALU names, ...), `nonowait`, `nocincnt`, `noinraw`, `crcx=k`, `crcw=k`, `polys=k`, `nowide`, `nohs`,
  `onalt`, `wait1`. queue1-3.sh are the runs above.
- `CHIP_PKG=R5 CORE_NREGS=n CORE_RASTAT=1 _build/default/tools/area2/area2_regs.exe OPS`: words, slots, colors, op classes.

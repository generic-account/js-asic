# Barrel engine RTL (hw/src/barrel.ml, bchip.ml)

The product version of docs/studies/barrel-study.md, grown from its
measurement prototype (proto/barrel/, since deleted). `make gen` writes
the chip to `src/` as the TT top; its LibreLane config is
`src/config.json`.

## Files

| file | what |
|---|---|
| hw/src/barrel.ml | slot table + issue policy (`Sched`, `Hz`), 4-stage pipeline, latch RF and contexts, ALU, CRC (X/W split), waits, ~on vectors, timers, host control registers |
| hw/src/bdecode.ml | the study's 32-bit ISA: `decode` → `Ctl` (all the pipeline sees), `Asm` for tests |
| hw/src/bchan.ml | 8 FIFO channels: pointers for ring buffers in the data SRAM, thread side + host side |
| hw/src/bchip.ml | the TT top: barrel + program SRAM + 2P data SRAM + channels + 20 timed ports (tport.ml) + pad synchronisers and nets + host SPI + pins |
| hw/src/tport.ml | the timed pin port (its spec is the top comment) |
| hw/src/data1p.ml | the 1P packages' data SRAM arbiter (threads first; the host's write and read buffer in free cycles; yield) |
| hw/src/host_spi.ml | the host SPI target (and hsnap's byte snapshot) |
| hw/src/barrel_props.ml, bchan_props.ml | SBY properties (formal/barrel.sby, formal/bchan.sby) |
| hw/test/test_barrel.ml | chip tests over the SPI pins (port tests: UART, Manchester, SPI target, replay) |
| hw/bin/barrel_blocks.ml, hw/barrel_area.sh | area / timing measurement |
| src/config.json, src/*.bb.v, src/synth_exclude_cmos5l.cells, src/pdn_cfg.tcl | LibreLane inputs |

## Slots and hazards

One issue policy: a scoreboard with forwarding (round 3's variant C;
the interlock A and the scoreboard without forwarding B were deleted in
round 4, see Cost below). barrel.ml's `Hz` and the shared rule in
dsl/src/barrel_model.ml (the compiler's timing and the checker) are the
same rule.

- **Issue and reject.** A thread fetches in any of its slots. D accepts
  or rejects the instruction (`Hz.reject`). A rejected fetch is retried
  at once: in F of the same cycle if the thread owns it (F then fetches
  the PC, which still holds the rejected instruction), else in its next
  slot. D rejects a read of a late result (LD, LDX, POP: the data SRAM;
  CRC: steps 5–8 run in W) of an older instruction of the thread still
  in X, and a port user (port op, channel op, WAIT, EVT, RDP) right
  behind a port or channel op in X (port state is up to date the cycle
  after W). The reads are the op's real ones (`Bisa.effects`; the
  decoder's `rd_a` / `rd_b`): a field that holds no register (PCFGI's
  reg and port, OUTC / INC's channel, an OUT that neither drives nor
  sends a segment) is no read, so no false RAW.
- **Forwarding.** W to D (any result, the CRC's and the data SRAM's
  included) and W to X (an X result, W's flopped `w_res`).
- **Control.** A branch (taken or not), CALL, RET, WAIT, ON, OFF, SETT,
  ADDT, DONE, FAIL, and an ~on vector entry hold the thread's next fetch
  until they have left X. There is no fall-through prediction, so
  timing does not depend on which way a branch goes. An X redirect (a
  taken branch; a blocked op retries) cancels the thread's younger D and
  F; a port item W refuses (replay) also cancels its X.
- **~on.** No ~on check while a port or channel op of the thread is in
  D (accepted), X or W; the port's flags reach the check the cycle after
  W. So the compiler puts an OFF of no entry (`OFF 0`, a control op)
  between a checked region's last IN (monitored, arbitration:
  barrel_lower's `drain_checked`) and the OFF that disarms its handler:
  the real OFF's fetch, 3 cycles later, is then the check that sees a
  difference in the last bits.
- **SRAM address.** The program SRAM is read for any running slot thread
  (`cand`). Its address waits for D's verdict on the same thread
  (`advance`) but not for X's (`allow_f`, which only gates the issue
  into D).

The rule, in issue cycles (the F of an instruction that goes on to X):
op i issues at the thread's first slot at or after the previous issue + 1
and issue(j) + sep(j, i) for each older op j:

| sep(j, i) | cycles |
|---|---:|
| independent | 1 |
| i reads a word j writes (a wide CRC: the pair) | 1 |
| … and j is LD/LDX/POP/CRC | 2 |
| j is a control op or an ~on entry, taken or not | 3 |
| j a port/channel op, i a port user | 2 |

Flags, T, LR and the ~on state are written at the end of X and read in X
or F, so they never stall. Blocking ops and event arrival are inputs.
The compiler applies the rule op by op to its code
(compile/barrel_time.ml `facts`, the same rule as `Hz` over the ISA's
ops); the checker has op counts only and costs each op at the worst
separation, 3.

Tests (hw/test/test_barrel.ml): the chip tests; random programs with 1
to 4 threads and random slot tables (ALU, LD/LDX/ST, CRC, EXT/INS/BREV,
branches, a counted loop, CHK, PSTAT, ADDT) whose results must be the
recorded ones (those of the deleted interlock A, which ran them in
order) and whose every issue must be the rule's (the test's own model of
it, from each op's meaning); directed gaps at 8 slots and at fewer.
barrel.sby proves the scheduler (the stage valid/thread registers carry
exactly what was issued and accepted) and the forwarding mux against a
word-level model.

Cost (hw/barrel_area.sh: yosys + CMOS5L typ, OpenSTA, no wires; core
1.21 mm², macros 295k µm²):

| policy | barrel µm² | bchip cells µm² | + macros, of the core | longest path to a flop |
|---|---:|---:|---:|---|
| C (the RTL's) | 212,627 | 429,801 | 59.9% | 8.45 ns: program SRAM → decode → D verdict → F address (pcd) |

A (the interlock) and B (the scoreboard without forwarding) were deleted
in round 4 (the owner chose C); their rows, measured the same way (A
smaller and with a shorter path), are in git history (this file before
the round-4 commit "barrel: issue variant C only").

The table is staged by the host and committed, then applied whole at the
next slot-0 cycle (barrel.sby).

## Memories

| instance | macro | µm² | use |
|---|---|---|---|
| prog_sram | RM_IHPSG13_1P_1024x32 | 140k | 1024 instructions shared by all threads |
| data_sram | RM_IHPSG13_2P_1024x16 | 155k | port A: thread LD/ST/PUSH/POP; port B: host data and channel windows. Holds pages, rings and a 1514-byte frame (757 words) |

Host program writes take a cycle with no issue.

Placement (src/config.json): prog_sram is at (297.6, 359.1) and
data_sram at (1308.48, 309.96), both N. data_sram's halo reaches the
right core edge. In the OpenROAD floorplan check with the real ports,
core utilisation is 59.6% (cells + macros), pdngen with src/pdn_cfg.tcl
runs clean, and VPWR/VGND are fully connected.

## Area and timing

Measured with yosys (abc area script) and OpenSTA, CMOS5L typ corner,
ideal clocks, 60 MHz, clk path group. Run: hw/barrel_area.sh.

Rev 2 (ISA A rev 2, ports with clock-out, line-code table, hunt):

| block | cells | µm² | flops | latches | ns |
|---|---|---|---|---|---|
| sched (rev 1) | 539 | 8,854 | 112 | 0 | 1.67 |
| bchan (rev 1) | 3,787 | 47,528 | 360 | 0 | 4.78 |
| tport ui (1 port, standalone; hs) | 704 | 10,244 | 82 | 56 + 10 gates | 2.60 |
| tport uo (co) | 649 | 9,460 | 73 | 63 + 10 | 4.43 |
| tport uio (co, table, hs) | 1,068 | 14,986 | 94 | 119 + 15 | 4.58 |
| tport lead (the same + lanes) | 1,121 | 15,648 | 97 | 120 + 15 | 4.64 |
| barrel (latch RF/contexts) | 15,789 | 216,382 | 914 | 2,240 + 176 gates | 6.24 |
| bchip, 20 ports | 34,488 | 500,613 | 3,165 | 3,914 + 416 | 7.35 |

Freeze (round 2 item 5: AT guard and late, sticky T reached, tick
select, undefined-opcode fault): bchip 35,803 cells, 522,681 µm² (+21.9k,
+4.4%), 3,403 flops (+238), 3,994 latches (+80), 6.86 ns. Per port: ui
11,452 (+1.2k), uo 10,603 (+1.1k), uio 15,986 (+1.0k); almost all of it
the tick select (8-bit prescaler, x8, the raw bit). With the macros:
818k µm² = 67.7% of the core.

Rev 1, for comparison: tport ui 8,213, uo 8,696, uio 9,041, lead 9,736;
barrel 208,529 (6.71 ns); bchip 424,706 (7.00 ns). Rev 2 adds 75.9k:
- barrel: +7.9k. That is DBNZ ≈0, OUTC/INC with the stash 2.6k, msb
  reversal 1.5k, SET/PAR/SEL 0.8k, PCFGI ≈0.1k; the rest is synthesis noise.
- ports: per-feature costs per class are in tport.ml §6. co is about
  0.3–0.4k per driving port; the table 3.6k per uio/lead port; hs 1.8k
  per port on uio, lead and ui; rnet 0.2k. The 4 clock nets and pin
  drivers come to 10.3k; the shared-clock merge (pin drivers 1, 2, 3:
  6 flops and a few gates) about 0.1k (round 2).

Chip ID (round 4, Bhost 9): a read-only register of 5 constant bytes
at 0x32E0 (the package's number, then the Bhost, Bisa, Tport and Cond
versions; bchip.ml's header), on the host read mux. Package B, whole chip
(hw/pkg_area.sh): 356,234 → 356,289 µm² (+55, +0.02%), the same cell
count. The longest path went from 8.85 ns to 7.99 ns, which is synthesis
noise: the ID's read is off the critical path.

1P yield and host byte snapshot (round 4 Tier 1, F3 / R5, Bhost 10; chip
tokens `yield` and `hsnap`, hw/pkg/pkg.ml):
- yield: barrel.ml's `mem_req` (data1p.ml's t_req) is an op that goes, so
  a blocked POP / PUSH / INC / OUTC leaves the port to a pending host
  write or the read buffer's fill; bchan's thread-versus-host push
  conflict goes (it closed a loop t_ok → t_req → service → h_push). The
  image builder fills the 8th slot entry when it shows a free data SRAM
  cycle in every 8 (barrel_image.ml `free_cycle`), else keeps one empty.
  data1p_props.ml 9 and 10: under that contract a pending write goes
  within 8 cycles, and a read is buffered within 10 (`Data1p.read_bound`),
  so `host_gap` is 8 (was 16).
- hsnap: host_spi.ml's `snap`, 8 + 1 flops, and the high bytes it is fed
  (a channel's count, 3 flops; a cond stamp / counter, 8 flops; the data
  SRAM / window word, none): the odd byte of a 16-bit read shows the byte
  kept at the even byte's sample (host_snap_props.ml).

hw/pkg_area.sh (synth noise is a few hundred µm²; "SRAM in" is the worst
path to the data SRAM's pins, OpenSTA):

| package | tokens | um2 | flops | path ns | SRAM in ns |
|---|---|---|---|---|---|
| B | neither (r4-tier1) | 357,846 | 2268 | 8.11 | 7.21 |
| B | yield | 357,829 | 2268 | 8.68 | 7.38 |
| B | hsnap | 358,078 | 2285 | 9.28 | 8.02 |
| B | both | 358,404 | 2285 | 8.27 | 7.48 |
| C | neither | 331,232 | 2216 | 9.23 | 8.04 |
| C | yield | 330,898 | 2216 | 9.06 | 8.68 |
| C | hsnap | 332,945 | 2233 | 8.48 | 8.06 |
| C | both | 332,374 | 2233 | 8.47 | 7.14 |

yield costs nothing measurable (it removes a term); the t_ok → t_req →
SRAM address path is at most 8.7 ns of the 16.7 ns cycle. hsnap is 17
flops, +0.2 to +1.7k in these runs.

Condition unit v4 (round 4, r4-t1-cond; cond.ml §1, Cond 4): the counter
cascade (token cascade: ts 3 counts the previous entry's wraps, an entry
whose successor is cascaded restarts at its thr and wraps in held mode)
and the filtered nets (token netf, with cond_filters 2 in the mux
packages: a filtered entry with N > 1 puts f on the nets). The mux
packages' unit alone (hw/bin/cond_blocks.ml cond_pkg_*, silicon build):
33,819 µm², 2.06 ns; + cascade 34,614 (+795; without the restart at thr,
the sketch's wrap alone, +290, but a held time is then a multiple of
4096 u plus up to two more entries); + 2 filters 34,600 (+781); + 2
filters and netf 34,829 (+1,010); both 35,644 (+1,825), 2.44 ns. Whole
chip (hw/pkg_area.sh): B 357,846 → 359,047 µm² (+1.2k), 8.11 → 8.20 ns;
C 331,232 → 333,440 (+2.2k), 9.23 → 9.08 ns. With one token dropped the
whole-chip deltas are within synthesis noise (±1k): B 357,067 without
cascade, 359,287 without F10; C 332,595 and 333,591.

The standalone tport numbers include a few tie cells for constant
outputs; these disappear in the chip. Each port's gates are dllrq + and2
(the PDK excludes lgcp_1).

The macros add 140k + 155k µm². Cells + macros = 796k µm² = 65.9% of the
1.208 mm² core (1718.4 × 703.08), against a ~65% budget at density 0.75.
(After the freeze: 818k = 67.7%.) Options for trimming (owner's call):
- the tick select on fewer ports (only the slow-line pins): about −1.0k
  per port without it;
- drop hs on ui: −8.9k (eth_rx needs it: >8 slots without);
- drop OUTC/INC: −2.6k (−11 words);
- 2 nets instead of 4: ≈−5k;
- the table on fewer uio ports: −3.6k each.

Rev 1 note: pdngen with src/pdn_cfg.tcl ran clean on that netlist, and
VPWR/VGND were fully connected. All flop and latch resets come from the
reset synchroniser. The tie cells are on the SRAM BIST pins. This has not
been rerun on rev 2.

2048 instructions (`Barrel.prog_abits = 11`, 1P 2048x32, 416.64 × 626.7)
would add 121k µm²: 841k = 69.6% of the core, over the ~65% budget at
density 0.75. It does not fit with these ports. prog_abits stays 10.

## Ports

There is one `Tport` (hw/src/tport.ml, d = 16, w = 12) per pin. Its spec,
in the top comment, includes the barrel-side mapping.

Pin variants (`Bchip.cls`, tport.ml §5):

| ports | pins | class | features |
|---|---|---|---|
| 0 | uio[0] | lead | everything + 4 lanes (qspi io0; io1..3 = uio[1..3]); co, line-code table, hs |
| 1..7 | uio[1..7] | uio | everything but lanes; co, line-code table, hs |
| 8..14 | uo[0..6] | uo | no od, no stamp; the pad always drives pin_o (TT uo has no enable); the port reads back its own output; co |
| 15..19 | ui[0..4] | ui | input only: no drive, od, mon, co; hs |

Every class has rnet (receive from a net). The compiler reads the classes
from `Bchip.params` (barrel_lower.ml `port_feat`), so a program uses the
table, hs or co only on the ports that have them.

In the mux packages (hw/pkg/pkg.ml, the any-pin mux) the classes are port
0 lead, port 1 uio, the rest uo (with od and stamp), none with the table;
the package's tokens add features per class. Port 1 has the line coding
(tport.ml §9; tokens +stuff +nrzi +lend +pair: bit stuffing, NRZI / NRZ-M /
inverted NRZ, the end of an RX word on a net, and D- as the complement of
D+), so any one stuffed / NRZI line goes on it: the image builder gives
that pin port 1 or refuses. Every od class has +odr: pin_oe is a flop of
the next state's drv & ~(od & lvl), the same value in every cycle without
the static hazard on an open-drain line (rev-chip #6).

TT leaves 20 pins after the host SPI (ui[5..7], uo[7]), not the spec's 24.
uio[1..3] carry the leader's lane outputs while `lane_oe` is high, and
their own ports otherwise.

Chip-wide: every pad has a 2-flop synchroniser (pin_s). A uo pad is the
port's own output, synchronised the same way, so readback timing is the
same on every pin. There are 4 nets: net k is the synchronised pin that
the host wrote to 0x3200 + k. Every port sees the same 4 nets and
picks one with csel. The bus copy one cycle late (wd_q, f_q, for the
silicon latches) is one register in bchip.

Barrel side (barrel.ml, W stage). The encodings are in bisa.ml, the one
source; bdecode.ml decodes them with `Bisa`'s field table into `Ctl`:
- OUT p, r, n, flags → ITEM, f = {flags, n-1}, wd = r (low n bits,
  LSB first; `msb` reverses them in W). The flags are tport's f[10:4]
  (tx, keep, last, rep, seg, mon, arb).
- AT p, r, n, flags → the same item, started at T: a delay segment that
  holds the pin with count d = T - w - 3 goes first. One subtractor in W
  serves all ports. Guard (freeze, council H3): d in 2..4095 (T - w in
  5..4098) is exact; a past or too near T (d <= 1; d = 1 would land a
  cycle late, rev-tport 5) starts at once (count 1), T more than 4098 ahead
  (d >= 4096, msb clear) counts 4095, and a busy port queues it as is;
  each of those three marks the item f_late, and the port sets its
  sticky flag late (flag 4) when it takes the item. late is seen through
  the port event source (64+p) and PSTAT bit 7; e2e treats it as a fault.
  The delay segment counts cycles whatever the port's tick (f_raw).
- OUTC / INC (A/B: fused channel ops) → ITEM with wd = the bchan FIFO
  word popped in W, or IN with the word pushed to the FIFO. A stash holds
  a popped word over a W replay.
- DRV p, level → a held segment: count 1, last; the level is the op's
  aux 1:0 (0 low, 1 high, 2 released), not a register (bisa.ml §1).
- PCFG p, reg, sub, rb / PCFGI p, reg, sub, imm16 → CFG (f[1:0] = reg,
  f[8:2] = the ext register for reg 3). Blocks while the port is busy,
  so it doubles as a wait for idle.
- PSTAT → r = {late, busy, rxv, txr, flags[3:0]} (bit 7 late), plus a
  CLR of exactly the flags it read.
- Tick select (x8, PCFG reg 3 sub 8; council H9): 0 = a phase count is
  cycles, 1 = 16 cycles, 2 = 256 cycles (a per-port 8-bit prescaler that
  restarts at every load, so timing is exact: c counts = c·u cycles).
  Segments marked raw (AT's delay, DRV) count cycles. The compiler sets
  x8 for lines with a phase over 4095 cycles (DALI, CEC, IR NEC) and
  rounds phases to the tick (Barrel_model.tick_for / in_ticks).
- PABORT → STOP (drops current, pending and the held result).
- IN → rd in W: the word in the low n bits (`msb` reverses).
- DBNZ ra, L: ra - 1, branch if non-zero, in X (no port side).
- Event sources: txr (kind 0), rxv (1), any flag (2, late included),
  pin low (3). Source 88 (T reached) is sticky per thread: the 16-bit
  compare ~msb(time - T) sets it, and only SETT/ADDT clear it, so a T
  passed more than 2^15 cycles ago still reads reached (council H4).
- Undefined opcodes (31, 45 (SFLG's, freed in Bisa 3), 47, 61..63; opcode
  0 with a non-zero word) run as FAIL #255 (`Bisa.fail_undef`, reserved:
  `encode_a (Fail 255)` raises): the thread stops, the host sees failed
  (status bit 2) with code 255 at 0x3011 (council H5). One definition,
  `Bisa.defined_opcode`: bdecode's undef and `Bisa.decode_a` (which gives
  such a word as `Fail {e = 255}`) both read it (test_barrel: "an
  undefined opcode stops the thread").

PCFGI's rd bits hold reg; the hazard logic takes the real reads from the
decoder's `rd_a` / `rd_b` (`Bisa.effects`), so it sees no read there
(test_barrel: "PCFGI reads no register").

X blocks an item on ~txr, IN on ~rxv, and PCFG on busy. txr can still
fall between X and W, when a keep word reaches its last bit. The port then
refuses the write, and the barrel replays the instruction: the thread's
PC goes back to it, as if it had been blocked. Test: "an item refused in
W replays".

`Bchip.ports_blackbox` instantiates modules tport_<class> in place of the
ports, for the area numbers without them.

## ISA

ISA A rev 2 (its `Bisa.version`: docs/flow.md's interface table, the one
place versions are written down; since the freeze: undefined opcodes fault, AT
guard and flag late, tick select x8), in bisa.ml's top comment (formats, opcodes, the port-op
mapping above). bdecode.ml builds `Ctl` from `Bisa.F` field positions and
`Bisa.op_*` codes, so there is no second encoding. The bisa round trip in
test_barrel covers all 90 forms. ISA B (a 64-bit two-op word, never
built: it would need a second ALU/Ctl path in X) was deleted from the
compiler and bisa.ml in round 4; docs/studies/barrel-isa-ab.md keeps the
study.

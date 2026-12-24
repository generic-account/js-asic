# Barrel engine RTL (hw/src/barrel.ml, bchip.ml)

The product version of docs/studies/barrel-study.md, grown from
proto/barrel/. Build the chip with `make gen-barrel` (the default
`make gen` still emits the std engine). Its LibreLane config is
`src/config_barrel.json`.

## Files

| file | what |
|---|---|
| hw/src/barrel.ml | slot table + issue policy A/B/C (`Sched`, `Hz`), 4-stage pipeline, latch RF and contexts, ALU, CRC (X/W split), waits, ~on vectors, timers, host control registers |
| hw/src/bdecode.ml | the study's 32-bit ISA: `decode` → `Ctl` (all the pipeline sees), `Asm` for tests |
| hw/src/bchan.ml | 8 FIFO channels: pointers for ring buffers in the data SRAM, thread side + host side |
| hw/src/bchip.ml | the TT top: barrel + program SRAM + 2P data SRAM + channels + 20 timed ports (tport.ml) + pad synchronisers and nets + host SPI + pins |
| hw/src/tport.ml | the timed pin port (its spec is the top comment) |
| hw/src/barrel_props.ml, bchan_props.ml | SBY properties (formal/barrel.sby, formal/bchan.sby) |
| hw/test/test_barrel.ml | chip tests over the SPI pins (port tests: UART, Manchester, SPI target, replay) |
| hw/bin/barrel_blocks.ml, hw/barrel_area.sh | area / timing measurement |
| src/config_barrel.json, src/*.bb.v, src/synth_exclude_cmos5l.cells, src/pdn_cfg.tcl | LibreLane inputs |

## Slots and hazards

The issue policy is fixed when the chip is generated: `BARREL_VARIANT=A|B|C`
(default A) for gen.exe, barrel_blocks.exe, the tests, jsc and xcheck
alike (barrel.ml, the shared rule in dsl/src/barrel_model.ml).

- **A, interlock.** A thread issues in one of its slots only if none of
  its instructions is in D, X or W (three tid compares in F). No
  forwarding. At most one issue per 4 cycles per thread.
- **B, scoreboard.** A thread fetches in any of its slots. D accepts or
  rejects the instruction (`Hz.reject`). A rejected fetch is retried at
  once: in F of the same cycle if the thread owns it (F then fetches the
  PC, which still holds the rejected instruction), else in its next slot.
  D rejects a read of a register word that an older instruction of the
  thread in X or W still has to write, and a port user (port op, channel
  op, WAIT) right behind a port or channel op in X (port state is up to
  date the cycle after W).
- **C, B plus forwarding.** W to D (any result, the CRC's and the data
  SRAM's included) and W to X (an X result, W's flopped `w_res`). D
  rejects only a read of a late result (LD, LDX, POP: the SRAM; CRC: steps
  5–8 run in W) still in X.
- **B and C, control.** A branch (taken or not), CALL, RET, WAIT, ON,
  OFF, SETT, ADDT, DONE, FAIL, and an ~on vector entry hold the thread's
  next fetch until they have left X. There is no fall-through
  prediction, so timing does not depend on which way a branch goes. An X
  redirect (a taken branch; a blocked op retries) cancels the thread's
  younger D and F; a port item W refuses (replay) also cancels its X.
- **B and C, ~on.** No ~on check while a port or channel op of the
  thread is in D (accepted), X or W.
- **B and C, SRAM address.** The program SRAM is read for any running
  slot thread (`cand`). Its address waits for D's verdict on the same
  thread (`advance`) but not for X's (`allow_f`, which only gates the
  issue into D).

The rule, in issue cycles (the F of an instruction that goes on to X):
op i issues at the thread's first slot at or after the previous issue + 1
and issue(j) + sep(j, i) for each older op j:

| sep(j, i) | A | B | C |
|---|---:|---:|---:|
| any (the interlock) | 4 | – | – |
| independent | – | 1 | 1 |
| i reads a word j writes (CRC: the pair) | – | 3 | 1 |
| … and j is LD/LDX/POP/CRC | – | 3 | 2 |
| j is a control op or an ~on entry, taken or not | – | 3 | 3 |
| j a port/channel op, i a port user | – | 2 | 2 |

Flags, T, LR and the ~on state are written at the end of X and read in X
or F, so they never stall. Blocking ops and event arrival are inputs, as
in A. The compiler applies the rule op by op to its code
(compile/barrel_time.ml `facts`, the same rule as `Hz` over the ISA's
ops); the checker has op counts only and costs each op at the worst
separation (A 4, B and C 3).

Tests (hw/test/test_barrel.ml): every chip test on each variant; random
programs with 1 to 4 threads and random slot tables (ALU, LD/LDX/ST,
CRC, EXT/INS/BREV, branches, a counted loop, CHK, PSTAT, ADDT) whose
results must be A's and whose every issue must be the rule's (the test's
own model of it, from each op's meaning); directed gaps at 8 slots and
at fewer. barrel.sby proves the scheduler (A: no two in flight; B/C:
the stage valid/thread registers carry exactly what was issued and
accepted) and, for C, the forwarding mux against a word-level model.

Cost (hw/barrel_area.sh: yosys + CMOS5L typ, OpenSTA, no wires; core
1.21 mm², macros 295k µm²):

| variant | barrel µm² | bchip cells µm² | + macros, of the core | longest path to a flop |
|---|---:|---:|---:|---|
| A | 208,465 | 425,481 | 59.5% | 6.61 ns |
| B | 209,449 | 426,364 | 59.6% | 8.13 ns: program SRAM → decode → D verdict → F address (pcd) |
| C | 212,627 | 429,801 | 59.9% | 8.45 ns: the same path |

(A's area moves ±0.2% between runs of the same logic: 424,706 / 7.00 ns at
the previous commit.)

The table is staged by the host and committed, then applied whole at the
next slot-0 cycle (barrel.sby).

## Memories

| instance | macro | µm² | use |
|---|---|---|---|
| prog_sram | RM_IHPSG13_1P_1024x32 | 140k | 1024 instructions shared by all threads |
| data_sram | RM_IHPSG13_2P_1024x16 | 155k | port A: thread LD/ST/PUSH/POP; port B: host data and channel windows. Holds pages, rings and a 1514-byte frame (757 words) |

Host program writes take a cycle with no issue.

Placement (config_barrel.json): prog_sram is at (297.6, 359.1) and
data_sram at (1308.48, 309.96), both N. data_sram's halo reaches the
right core edge. In the OpenROAD floorplan check with the real ports,
core utilisation is 59.6% (cells + macros), pdngen with src/pdn_cfg.tcl
runs clean, and VPWR/VGND are fully connected.

## Area and timing

Measured with yosys (abc area script) and OpenSTA, CMOS5L typ corner,
ideal clocks, 60 MHz, clk path group. Run: hw/barrel_area.sh.

| block | cells | µm² | flops | latches | ns |
|---|---|---|---|---|---|
| sched | 539 | 8,854 | 112 | 0 | 1.67 |
| bchan | 3,787 | 47,528 | 360 | 0 | 4.78 |
| tport ui (1 port, standalone) | 552 | 8,213 | 66 | 50 + 8 gates | 2.81 |
| tport uo | 593 | 8,696 | 70 | 54 + 8 | 3.51 |
| tport uio | 617 | 9,041 | 70 | 56 + 8 | 4.26 |
| tport lead (lanes) | 691 | 9,736 | 73 | 57 + 8 | 4.38 |
| barrel (latch RF/contexts) | 15,302 | 208,529 | 842 | 2,240 + 176 gates | 6.71 |
| bchip without ports | 18,727 | 260,420 | 1,350 | 2,240 + 176 | 6.63 |
| bchip, 20 real ports | 28,899 | 424,706 | 2,733 | 3,317 + 336 | 7.00 |

The 20 ports, with the pad synchronisers and nets, add 164k µm² (8.2k per
pin). The earlier 20 stub ports added 207k. The standalone tport numbers
include a few tie cells for constant outputs; these disappear in the
chip. Each port's gates are dllrq + and2 (the PDK excludes lgcp_1), about
+0.6k over the lgcp figures in tport.ml §6.

The macros add 140k + 155k µm². Cells + macros = 720k µm² = 59.6% of the
1.208 mm² core (1718.4 × 703.08), with the placement unchanged.
pdngen with src/pdn_cfg.tcl runs clean on this netlist, and VPWR/VGND are
fully connected. All flop and latch resets come from the reset
synchroniser. The tie cells (271) are on the SRAM BIST pins.

2048 instructions (`Barrel.prog_abits = 11`, 1P 2048x32, 416.64 × 626.7)
would add 121k µm²: 841k = 69.6% of the core, over the ~65% budget at
density 0.75. It does not fit with these ports. prog_abits stays 10.

## Ports

There is one `Tport` (hw/src/tport.ml, d = 16, w = 12) per pin. Its spec,
in the top comment, includes the barrel-side mapping.

Pin variants (`Bchip.cls`, tport.ml §5):

| ports | pins | class | features |
|---|---|---|---|
| 0 | uio[0] | lead | everything + 4 lanes (qspi io0; io1..3 = uio[1..3]) |
| 1..7 | uio[1..7] | uio | everything but lanes |
| 8..14 | uo[0..6] | uo | no od, no stamp; the pad always drives pin_o (TT uo has no enable); the port reads back its own output |
| 15..19 | ui[0..4] | ui | input only: no drive, od, mon |

TT leaves 20 pins after the host SPI (ui[5..7], uo[7]), not the spec's 24.
uio[1..3] carry the leader's lane outputs while `lane_oe` is high, and
their own ports otherwise.

Chip-wide: every pad has a 2-flop synchroniser (pin_s). A uo pad is the
port's own output, synchronised the same way, so readback timing is the
same on every pin. There are 4 nets: net k is the synchronised pin that
the host wrote to 0x3200 + k. Every port sees the same 4 nets and
picks one with csel. The bus copy one cycle late (wd_q, f_q, for the
silicon latches) is one register in bchip.

Barrel side (barrel.ml, W stage; ISA fields in bdecode.ml):
- OUT p, r, n, flags → ITEM, f = {flags, n-1}, wd = r. The flags are
  `Bdecode.Pf` (tx, keep, last, rep, seg) = f[8:4].
- PSTART → the same with keep. DRV p, r → a held segment (r[0] level,
  r[1] drive).
- `@T` (aux[0]; `Asm.at`) → only a delay segment that holds the pin's
  current level and drive, with count T - w - 3. One subtractor in W
  serves all ports. Write it to an idle port by T - 4 and the next item
  by T - 3; the next item's first level is on the pin at exactly T.
- PCFG → CFG; it blocks while the port is busy, so it doubles as a wait
  for idle.
- PSTAT → r = {busy, rxv, txr, flags}, plus a CLR of exactly the flags it
  read.
- PABORT → STOP.
- IN → rd in W. The word sits in the top n bits.
- Event sources: txr (kind 0), rxv (1), any flag (2), pin low (3).

X blocks an item on ~txr, IN on ~rxv, and PCFG on busy. txr can still
fall between X and W, when a keep word reaches its last bit. The port then
refuses the write, and the barrel replays the instruction: the thread's
PC goes back to it, as if it had been blocked. Test: "an item refused in
W replays".

`Bchip.ports_blackbox` instantiates modules tport_<class> in place of the
ports, for the area numbers without them.

## ISA

See bdecode.ml. Changes from the study's table:
- 5-bit port field;
- n stored as n-1;
- 7-bit event sources;
- a separate ON format.

A new ISA (bisa.ml) needs only a new `decode` producing `Ctl`. A 64-bit
two-op word would also need a second ALU/Ctl path in X: a pipeline change.

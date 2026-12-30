# Package C area map (r5-area, tree a43fbe0 = origin/r5-arch)

These numbers use the hw/barrel_area.sh method: yosys with the abc area script, IHP CMOS5L typ
1.20 V 25 C, silicon build. Paths are OpenSTA's longest path to a register, without wires, in ns
(the 60 MHz period is 16.7 ns). abc's spread from run to run is a few hundred µm² on a block and
1-2k on the chip. Standalone blocks carry tie cells for their constant outputs, which go away in
the chip. Raw outputs are in area-c-raw/. The generators are area_gen.ml (cond / host_spi /
data1p / tport variants), uidmap.ml + split.py (the barrel split) and opclass.ml (op usage).

Reproduce:
- `CHIP_PKG=C hw/bin/barrel_blocks.exe D; BLOCKS=.. hw/barrel_area.sh true D`
- `CHIP_PKG=C area_gen.exe D`
- `hw/pkg_area.sh C D`

## 1. Blocks

| block | µm² | flops | latches | path ns | note |
|---|---|---|---|---|---|
| whole chip C (pkg_area.sh, TT top) | 332,834 | 2216 | 1759 | 8.64 | same as bchip |
| barrel | 150,620 | 809 | 1024 | 6.67 | latch RF; with a flop RF 187,797 |
| sched (slot table + issue, alone) | 8,616 | 112 | 0 | 1.70 | inside barrel, ~6.2k after cross-optimisation |
| bchan | 47,528 | 360 | 0 | 4.78 | 8 channels, all flops |
| cond (cond_params C: 8 entries, 4×12-bit counters, tick 8) | 33,819 | 128 | 316 | 2.06 | |
| tport lead (×1) | 13,538 | 103 | 72 | 4.58 | |
| tport uio (×1) | 12,907 | 100 | 71 | 4.59 | at C, uio = uo + hs |
| tport uo (×4) | 11,024 | 84 | 69 | 4.35 | |
| 6 ports, standalone sum | 70,541 | | | | in place: bchip − bchip_noports = 66,803 |
| data1p (1P arbiter) | 6,027 | 56 | 0 | 2.00 | |
| host_spi | 4,362 | 46 | 0 | 1.89 | 334 ties; built without its async reset |
| glue: pin mux, clock nets / pin drivers, cond host cmd, reset, ID, pin sync | ~19.9k | | | | chip − the blocks above |
| (tport ui, not in C) | 11,623 | 93 | 60 | 4.22 | |

Shares of the chip: barrel 45%, ports 20%, bchan 14%, cond 10%, glue 6%, host + 1P 3%.

**Broadcast bus to the ports.** Every port gets the same inputs: tbase 16, op 2, f 13, wd 16,
wd_q 16, f_q 13 and nets 4. That is **80 shared bits** per port, plus wr, rd and pin_s each
(lane_s 3 on port 0), so ~83 inputs per port and ~500 sinks over 6 ports. wd_q and f_q (29 bits)
are only the latch data a cycle late. Back to the barrel each port sends q 16, flags 5, txr, rxv
and busy: 24 bits, which the barrel muxes by port.

## 2. Inside the barrel (150.6k)

**Method.** This is a source-site attribution, not a hierarchy (the barrel is one flat
`create_probed`). The steps:
1. uidmap.ml builds the barrel with Hardcaml caller ids (Full_trace) and writes its Verilog, which
   is identical to barrel_blocks'. It also writes each signal's uid and construction frames.
2. yosys runs `synth -flatten -noabc` to get fine gates. Each gate's `src` is a barrel.v line, the
   line's lhs is a uid, and the uid's innermost frame inside create_probed is a barrel.ml line.
   Each line belongs to a section.
3. Sequential cells get exact library area (68.4k). The remaining 82.2k of combinational area (the
   real abc result) is shared out by fine-gate weight (AND/OR 1, NOT 0.5, XOR/MUX 2).

The combinational column is therefore an estimate (±20%), because abc optimises across sites.
There are two blind spots where OCaml inlining drops the call site: the `pick` per-thread mux
helper and some of `create`. A reg built by the `r` helper is placed at its D input. The full
per-line list is in area-c-raw/barrel_split.txt.

| part (barrel.ml lines) | µm² | seq | comb | regs/latches | % |
|---|---|---|---|---|---|
| register file: 4 thr × 16 words latches, write gates, 2 read muxes (579-594) | 29,466 | 16,724 | 12,742 | 576 | 19.6 |
| per-thread contexts: PC, run/done/fail/err, flags, T, LR, ~on armed/src/vec (783-816) | 14,861 | 12,018 | 2,844 | 376 | 9.9 |
| X result mux + CRC steps 1-4 (967-985) | 11,607 | 4,308 | 7,299 | 88 | 7.7 |
| event-source mux, 128:1, used for ev0 and each ~on entry (524-546) | 10,781 | 0 | 10,781 | 0 | 7.2 |
| ALU: adder, shifters, mask, result mux (642-693) | 9,149 | 930 | 8,219 | 19 | 6.1 |
| D→X control regs, the decoded fields (595) | 7,881 | 7,881 | 0 | 161 | 5.2 |
| W: port bus (item fields, AT guard, cond cmd, OUTC stash) (835-966) | 7,783 | 2,447 | 5,335 | 50 | 5.2 |
| W: RF write, CRC steps 5-8 (986-1011) | 6,706 | 196 | 6,510 | 4 | 4.5 |
| slot table + issue (Sched) | 6,199 | 5,580 | 619 | 114 | 4.1 |
| `pick`: per-thread read muxes (pc, flags, T, LR, ~on, pages) (509) | 6,045 | 783 | 5,262 | 16 | 4.0 |
| host tables: pages, 4 CRC polys (latches) (502-514) | 5,638 | 5,291 | 346 | 180 | 3.7 |
| operand forwarding + a32x/bx (598-619) | 4,472 | 2,350 | 2,123 | 48 | 3.0 |
| host read back (1012-1122) | 4,430 | 392 | 4,038 | 8 | 2.9 |
| time base, host prog staging (452-470) | 4,371 | 4,014 | 358 | 82 | 2.9 |
| context write banks (754-760) | 3,445 | 2,350 | 1,095 | 48 | 2.3 |
| decode, Bdecode.decode (577) | 3,357 | 0 | 3,357 | 0 | 2.2 |
| F: ~on fire check, next-PC mux (548-576) | 2,545 | 1,958 | 587 | 40 | 1.7 |
| per-thread T reached, 16-bit compares (515-523) | 2,375 | 196 | 2,180 | 4 | 1.6 |
| X: flags, port/cond operand picks, cc (620-641) | 2,132 | 49 | 2,083 | 1 | 1.4 |
| rest: create (inlined), hazards, branch, blocking, mem req, bus input | ~6.2k | | | | 4.1 |

Regrouped into the asked buckets. These overlap the rows above, so they do not add up:

| bucket | ~µm² | from |
|---|---|---|
| register file (+ forwarding) | 29.5k (34.0k) | rows RF, forwarding |
| decode: logic + D→X field regs | 3.4k + 7.9k = 11.2k | decode is cheap; registering 161 decoded bits is not |
| CRC alone (lines 979-985, 996-1003) + poly latches | 15.1k + 4.4k ≈ 19.5k | about 13% of the barrel |
| ALU without CRC | ~9.1k | |
| per-thread timer: time base, T latches/bank, T reached, AT guard | 7.9k (AT guard 0.6k) | |
| ~on: armed/src/vec latches, banks, fire check | 8.7k + its share of the 10.8k event mux | |
| slot table / issue | 6.2k (8.6k standalone) | |
| W-stage port bus | 7.8k | |
| OUTC stash (lines 713-725, 950-965) | ~1.5k | the stash regs sit partly in the W-bus row |

**Per-thread cost, cross-check.** The barrel at package B (6 threads, same 6 ports and ~on 2) is
174,888 µm² against C's 150,620, so **+12.1k per thread** (+220 latches each). That matches the
split: RF 7.4k, contexts 3.7k, plus a share of the pick muxes and T.

## 3. tport per feature at C

Each row turns one feature off in the class's package set and gives the Δ µm² and the block path
(ns). Base: tport_lead 13,538, uio 12,907, uo 11,024. Feature sets at C:
- lead: all without code (lanes, hs, od, stamp);
- uio: the same without lanes;
- uo: od and stamp added; no lanes, no hs.

"off" means the feature is not in that class.

| feature off | lead | uio | uo |
|---|---|---|---|
| -manch | -54 (4.21) | -185 (3.62) | -185 (4.07) |
| -ck | -308 (4.34) | -346 (4.48) | -318 (3.92) |
| -mon | -333 (4.98) | -401 (3.87) | -468 (4.86) |
| -rsy | -125 (4.14) | -156 (4.41) | -131 (4.43) |
| -es | -179 (3.33) | -183 (3.84) | -163 (3.59) |
| -stamp | -250 (4.53) | -293 (4.53) | -227 (4.26) |
| -lanes | -631 (4.59) | off | off |
| -co | -268 (4.77) | -370 (4.27) | -319 (4.75) |
| -rnet | -214 (4.22) | -230 (4.24) | -151 (4.37) |
| -hs | **-1701** (4.30) | **-1883** (4.35) | off |
| -tick (x8 select) | **-1167** (3.93) | **-1265** (3.98) | **-1013** (3.52) |
| -od | +100 (4.19) | -96 (4.66) | -13 (4.57) |
| hs → hs1 (1-bit pattern) | -1565 (4.37) | -1614 (4.38) | - |
| +code (+code_rx; off at C) | +3439 (4.48) | +3406 (5.01) | +3391 (4.11) |
| base: drive only, nets 4 | 7,597 (-5941) | 7,597 (-5310) | 7,597 (-3427) |
| base, nets 0 | 7,468 | 7,468 | 7,468 |

The base (66 flops, 46 latches, 2.99 ns) is 56-69% of each port. Every mode is small except hs
(1.7-1.9k) and tick (1.0-1.3k). code_rx alone and stuff/psel/hs1 are not built at C, so they have
no off-row. Mode deltas under ~150 are inside abc noise (od reads +100 on lead).

## 4. cond at C (33,819 µm², 2.06 ns)

At C the cond unit has 8 entries, 2 sources, a 16-bit LUT, 4 counter entries of 12 bits with the
tick-8 prescaler, and 0 stamps / 0 filters.

| variant | µm² | Δ vs C | reading |
|---|---|---|---|
| bare: 8 entries, no counters | 22,101 | -11,718 | 4 counters ≈ 11.7k, **~2.9k each** (cnt1 24,883, cnt2 27,905, cnt3 31,010) |
| no tick select (4 counters) | 30,539 | -3,280 | the 4 prescalers ≈ 0.8k each |
| 4 entries, 4 counters | 22,555 | -11,264 | entry without counter **~2.8k** (e4_bare 10,870 vs bare 22,101: same) |
| 1 source (4-bit LUT) | 22,903 | -10,916 | second source + 12 LUT bits ≈ 1.36k per entry |
| + 1 stamp | 34,808 | +989 | ~1.0-1.1k per stamp (4: 38,390, +4.6k) |
| + 1 filter | 33,967 | +148 | ~0.36k per filter (4: 35,243, +1.4k) |

An entry costs ~2.8k: src selects, a LUT of 16 latches with its mux, and edge/out flops. About half
of that (1.36k) is the second source with the 16-bit LUT. A counter adds ~2.9k.

## 5. Tier 1+2 tokens: measured area (quoted from origin/r4-intC, not merged)

| token | measured | source |
|---|---|---|
| F2 line coding (stuff, nrzi, lend, pair) on port 1 | uio 12,806 → 14,802 (+2.0k; pair +0.22k), 4.40 → 5.23 ns; chip B +3.1k, C +3.0k | tport.ml §9 (r4-intC) |
| odr (R6') | 1 flop a port: lead +138, uio +91, uo +36; ≈ +0.37k on C | tport.ml §9 |
| yield (F3) | C 331,232 → 330,898 (≈0, removes a term); SRAM-in path ≤ 8.7 ns | barrel-rtl.md (r4-intC) |
| hsnap (R5) | 17 flops; C 331,232 → 332,945 (+1.7k; +0.2 to +1.7k across runs) | barrel-rtl.md |
| cascade (F4) | cond 33,819 → 34,614 (+795); chip within noise | barrel-rtl.md |
| netf (F10, + cond_filters 2) | 2 filters +781, 2 filters + netf +1,010; with cascade +1,825 (2.44 ns); chip C +2.2k (both) | barrel-rtl.md |
| ahead (F8+F9) | uio 14,811 → 15,532 (+721: 16 flops, 2 latches), 4.80 → 4.85 ns; chip C +0.5k (noise) | freeze.md |
| cursor (F6) | chip C +1.9k (one token at a time) | freeze.md |
| bytes (F7) | chip C +6.5k | freeze.md |
| thresh (F5) | chip C +4.3k | freeze.md |
| cursor + bytes + thresh | C 332.8k → 350.8k (+18.0k; the sketches said 10.6k), 8.64 → 8.88 ns | freeze.md |
| all of Tier 1+2 (r4-intC) | C 356.8k, 9.56 ns | flow.md (r4-intC) |

## 6. ISA A op usage (static)

The counts are op classes from the Bisa.op constructors. The "jsc" column covers the 29 board
images from `CHIP_PKG=C jsc -target barrel-a -emit` on this tree (11,925 words; combo images left
out; dali/dmx512 controller-receiver not compiled). "img" is how many of those images use the
class. "core" covers the dsl-core prototype lowering of its 6 examples (1,098 words). For SEL, SET,
EXT, INS and BREV the R and I forms are one op (aux carries the immediate). Full list:
area-c-raw/opclass.txt.

**Used by neither** (removal candidates):
- ALU ANDN (both forms), SAR r, TST r, MOV imm (LDI covers it);
- POP pair, POP pair nowait;
- CHK (but cursor/MARK/COMMIT/REWIND on r4-intC sit in CHK's sub-ops);
- PSTAT on a cond pseudo-port;
- OUTC and INC (the fused ops: OUTC stash ~1.5k plus decode/fused paths);
- B always (JMP is used);
- PCFG mode with a register.

**Only today's jsc** (the prototype has not needed them yet):
- ALU: ADD r; ADDC, SUBC and CMPC (both forms, 3-44 uses); XOR r; SHL r; SHR r; SAR imm (4); TST
  imm (2); SEL (215); INS (175); BREV (88);
- CRC wide (52);
- PUSH pair (1), POP nowait (31);
- OUT n=reg (22), IN raw (1), IN n=reg (2);
- PCFG cond r, CIN cnt;
- TIME (20); ADDT T (r/imm), ADDT now r;
- BLTUI (62), DBNZ (57), CALL (482), RET (118), OFF (39).

**Only the prototype:** STX (2), PSTAT (8).

The heaviest classes in jsc are:
- LDI 1235, LD 812, ST 649, JMP 576, CALL 482;
- EXT 363, BNEI 350, SHR imm 340, BEQI 342, OUT tx 331;
- CMP imm 250, PABORT 245, OUT rx 246, CRC 235, WAIT 229.

Decoder area per op class: skipped. All of Bdecode.decode is 3.4k (2.2% of the barrel), so
deleting an op class saves little decoder. The saving is in the datapath it uses: the CRC 19.5k,
the OUTC stash 1.5k, the shifter/INS mask in the ALU 9.1k, and the 161 decoded field regs.

## 7. Follow-up: scratch variants

The method is the same: barrel_area.sh, applied to variants of the real RTL. The bchan variants
were in bchan_var.ml, a parameterised copy of bchan.ml (`BCHAN=1 area_gen.exe`); its pow2 variant
became hw/src/bchan.ml at r5 W4 and the copy was deleted. The
barrel, tport and cond variants are one-line scratch edits, listed below. They were built and then
reverted, and none is committed. Raw outputs are in area-c-raw/followup/.

### 7.1 bchan

| channels | today (mod size) | pow2 rings | today, no host read back | pow2, no read back |
|---|---|---|---|---|
| 8 | 47,528 (360 ff, 4.78 ns) | 43,933 (296 ff, 4.09) | 41,790 | 39,480 |
| 6 | 37,233 (4.98) | 33,262 (3.67) | 32,390 | 30,039 |
| 4 | 27,153 (4.34) | 23,479 (2.82) | 22,963 | 20,452 |

The pow2 variant works like this:
- k is 4 bits per channel (0..10, else off) and replaces the 11-bit size.
- The address is `base | (ptr & mask)`, with no adder.
- The wrap is a mask: no size compare and no mod.
- head and tail run free in k+1 bits. Empty and full are read off `(tail ^ head) & mask1` (0, or
  only bit k), so there is no subtract and no full flop.
- count is tail − head, and it is computed only for the read back.

pow2 saves **3.6-4.0k at any channel count** (-7.5% at 8 channels) and shortens the path by about
0.7-1.5 ns. The host read back (count, base, size) is 5.7k at 8 channels (4.5k with pow2).

Where the 47.5k goes at 8 channels:
- config regs base + size: 168 flops, ≈ 8.2k plus the write decode;
- pointers head / tail / full: 184 flops, ≈ 9.0k;
- read back: 5.7k;
- the remaining ≈ 24k is logic shared by both sides (thread and host): 8:1 picks of head / tail /
  size / base per side, the per-channel 3-way pointer update muxes, the has_data / has_room
  compares, and conflict handling.

Each channel costs ≈ 5.1k today and ≈ 4.7k as pow2. The channel count is the lever, not the
ring arithmetic.

### 7.2 Barrel event-source mux

Today there are **4 copies**: one per ~on entry in F (2 at C), plus WAIT's src0 and src1 in X.
The split puts them at 10.8k, ~2.7k each.

| variant | barrel µm² | path | ev mux (split est.) |
|---|---|---|---|
| today | 150,620 | 6.67 | 10,781 |
| src_pin_low dropped (scratch: `a.(src_pin_low p) <- bit p_watch p` → nothing) | 149,839 (**-0.8k**) | 7.00 | 10,444 |

At C the 128-code table is already sparse. It holds 6 ports × (txr, rxv, event) + 8 × (data,
room) + 8 levels + 8 fired + T + always + 6 pin_low: 58 live codes. Dropping pin_low takes it to
52 live codes and saves only 0.8k. The other unused codes are already constant 0, and abc folds
them away. A dense 6-bit code over the 52 live sources would save little more. The lever is the
number of copies: each one costs ~2.6k.

### 7.3 D→X decoded registers

These are 161 bits (Ctl), 7.9k.
- **Removing** OUTC / INC / CHK / RDP / EVT, POP pair / nowait and PCFG-mode-from-register frees
  only **~3-5 bits**: fused, nowait, the fl_src chk code, and part of res and of the ch mux. That
  is ≈ 0.2k of flops plus a little decode. These ops add almost nothing to the field set: they
  reuse port / ch / imm / src fields that other ops also need.
- **The real overlap:** about 60 of the 161 bits are plain slices of the instruction word: target
  12, imm8 8, src1 7, on_src 7, port 5, on_k 2, rd / pa / rb 9, and most of imm 16.
- **Measured scratch variant:** register the 32-bit instruction into X and decode there, with
  `let c = Bdecode.decode (r i.instr)`. D keeps its own decode for the RF read and the hazards.
  The result is barrel 145,450 (**-5.2k**), 708 flops (-101), decode-related regs 51 (5.6k
  including decode logic). The cost is a **longer path: 6.67 → 7.73 ns**, with decode now in X's
  path; the chip's 8.64 ns path is elsewhere.

### 7.4 tport tick: per-port prescaler vs a shared strobe

Scratch variant: the 8-bit per-port prescaler `pre` is removed. The /16 and /256 strobes are read
from the chip time base (`tbase[3:0]`, `tbase[7:0]` all ones), which every port already receives.
This is a stand-in for 2 shared strobe wires. It is not exact: phases are exact only to within
u cycles, where today the prescaler restarts at each load.

| class | per-port prescaler (today) | shared strobe | Δ | path | no tick at all |
|---|---|---|---|---|---|
| lead | 13,538 | 12,898 | **-640** | 4.58 → 3.74 | -1,167 |
| uio | 12,907 | 12,225 | **-682** | 4.59 → 4.17 | -1,265 |
| uo | 11,024 | 10,445 | **-579** | 4.35 → 4.30 | -1,013 |

On the 6 ports at C this saves about 3.7k (8 flops and an incrementer per port). The x8 select and
its use in the counter stay (~0.4-0.6k a port).

### 7.5 cond: the counters' prescalers

| variant | µm² | path |
|---|---|---|
| today (4 restarted prescalers) | 33,819 | 2.06 |
| shared strobe from tbase (scratch: `pre <== tbase[7:0]`) | 31,088 (**-2.7k**) | 2.22 |
| no tick select at all | 30,539 (-3.3k) | 2.18 |

The shared strobe keeps the 2-bit ts select per entry, which is the remaining 0.55k. The same
exactness caveat applies: a held time becomes exact only to within u cycles instead of
`thr × u + 1`.

# Barrel chip PnR study (LibreLane 3.1, ihp-sg13cmos5l, TT 8x4)

Baseline pnr3 (runs/wokwi): std area 410k (synth) -> 441k (repair_design, 4165 fanout bufs, 31k)
-> 511k (CTS 70k: 1331 x buf_16 = 60k) -> 588k (hold: 4713 bufs, 77k). GRT overflow 19,471 (M2 83.5, M3 87.7, M4 48.4 %).

## Root causes found
1. Hold buffers: LibreLane default clock uncertainty 0.25 ns applies to hold too; + hold margin 0.1.
   On the post-CTS odb (35): hold violators (fast corner, my STA) at unc 0.25+0.1 margin: 2986 endpoints
   (2604 flops, 282 dllrq, 100 SRAM pins); at unc 0.05+0.05: 106 (99 SRAM pins, 7 flops); unc 0.05+0.1: 650.
   Skew is only 0.26-0.6 ns; the uncertainty is what kills it. Hold uncertainty is not jitter (same edge),
   OCV is already in the 5% derates -> custom PNR_SDC with set_clock_uncertainty -hold 0.05.
2. SRAM hold: library hold 0.51 ns on A_DIN/addr etc (typ), flop clk->Q 0.17: ~100 SRAM input pins need
   ~0.5-0.75 ns delay each; small (~100-200 dly cells, ~3-5k um2). Not worth RTL.
3. CTS area: CTS_ROOT_BUFFER buf_16 is used as root of each of 338 gated-clock subnets (and2 outputs, 4-16 sinks)
   and then more: 1331 buf_16 (45.4 um2 each). root buf_4 + buf_list {buf_4 buf_2}: CTS 70.3k -> 27.6k um2,
   same hold picture (skew 0.59 vs 0.51). (+clustering 30/80: 26.9k.)
4. repair_design fanout buffers (4165 bufs, 30k): lib default_max_fanout 8 (liberty) binds, not the SDC's 10;
   set_max_fanout 20/50 changes nothing (914 fanout violations either way). Left as is (30k, buf_1 trees).
5. Routing: GRT (pnr3/40) guide map: M2 and M3 >= 90% of raw tracks over almost the whole std-cell area,
   M4 only 20-60%. M3 is the only horizontal layer (M1 = rails/pins), so horizontal capacity is half the
   vertical. GRT demand: H 1.23 m (M3) vs V 1.52 m (M2+M4).
   Pre-repair net estimate (28): H 1.11 m, V 0.67 m; nets with fanout > 10 carry ~0.5 m of the H.
   Biggest: the port broadcast buses: wd_q bits -> 60 dlhrq (20 ports x mode/a/b config) each with
   ~2000 um H / 1250 um V Steiner estimate; tbase/f/wd to all ports; reset (6049) and clk.
   Pins are all at the top-left (x 30-191 um). Macros at top (prog x 297-714, data x 1308-1711) cut the
   std-cell area into an E (3 lobes joined by a 350 um bottom strip) -> long horizontal nets.

## Per-block area (hw/barrel_area.sh on HEAD 95f0d0b, yosys abc area, typ; area4.log)
bchip 425k (LibreLane synth of pnr3 netlist: 410k). barrel 208k (842 flops, 2240 RF latches = 61k, 176 gates),
20 ports ~164k (ui 8.2k, uo 8.7k, uio 9.0k, lead 9.7k each), bchan 47.5k, rest (host spi, pin sync, nets) ~5k.

## pnr4 (= pnr3 + hold-unc SDC + CTS buf_4 root/{buf_4,buf_2}, NDR none, hold margins 0.05/0)
After hold repair (37): 473k um2 std (util 51.8%) vs 588k (64.5%). Hold: 180 endpoints, 274 buffers (was 3086/4713).
CTS 1865 bufs 26.7k (was 70.1k). setup ws 0 (typ).
pnr5 = pnr4 + prog_sram moved right to x=768 (gap 124 um to data_sram; 61 um gap fails PDN-0179 channel).
pnr4 GRT: overflow 16,473 (M2 78.9% / 2938, M3 82.2% / 13073, M4 41.0% / 462), WL 3.53 m (pnr3: 19,471, 3.92 m).
-> the area fixes are real (-115k) but do not make it route. M3 (sole horizontal layer) is the bottleneck;
   vertical has room (M2+M4 60%). Placement was identical to pnr3 up to CTS (deterministic).
Net analysis (28, HPWL): 768 nets > 400 um carry 0.51 m of 1.6 m HPWL; chip-wide fanout>=15 nets only 56 (0.10 m H).
   i.e. no single bus dominates: it is the general density of logic wiring (avg net ~65 um) on 1 H layer.
pnr6 = pnr4 + PL_TARGET_DENSITY_PCT 55 (spread over the core).
pnr5 (prog_sram x=768, compact left region) GRT: overflow 16,432 (M2 74.4%/4361, M3 80.5%/11559, M4 34.3%/512), WL 3.29 m (-7%).
   std 471k. HPWL after GPL 1.102e6 vs 1.145e6 (-3.8%). Not a fix by itself.
Capacity probe on pnr5's pre-GRT odb (standalone GRT, lower GRT_ADJUSTMENT = pretend more tracks):
   adj 0.20: overflow 8,945 (M3 69% / 6643); adj 0.10: overflow 4,141 (M3 60% / 3294), WL 2.99 m.
   -> even with 90% of the raw tracks it overflows: local hot spots (cell density map: 80-100% bins
      in the bottom strip / left lobe at PL_TARGET_DENSITY 75).
pnr6 (pnr4 + PL_TARGET_DENSITY_PCT 55): GRT overflow 7,908 (M2 77.1%/1538, M3 78.8%/6160, M4 32.7%/210), WL 3.22 m, std 472k.
   Density is the strongest knob so far (16.5k -> 7.9k).
   probe adj 0.10 on pnr6's odb: overflow 861 (M3 59%/841), WL 2.92 m (pnr5 dense at adj 0.10: 4,141).
pnr7 (pnr5 floorplan + density 55): overflow 7,966 (M3 6189), WL 3.17 m.   pnr8 (pnr4 + density 48): 8,014 (M3 6076), WL 3.21 m.
   -> density saturates at ~8k; floorplan move is neutral once spread. pnr6 -> DRT (runs/d).
   probe adj 0.20 on pnr6: overflow 3,462 (M3 2781). Curve for pnr6: adj .3 7.9k, .2 3.5k, .1 0.86k
   (halves every ~7% of capacity) -> ~0 overflow needs ~1.4x the M3 capacity, i.e. ~30% less wire demand.
pnr6 timing (my STA, typ, est. parasitics after hold repair): worst flop setup slack 9.40 ns (7.48 ns path);
   latch endpoints borrow (ws reported 0). hold ws +0.067 typ.
Clock gating: CTS traces through the and2 gates (338 roots: clk for "macros" = the 336 gates + 2 SRAMs,
   clk_regs 2014 flops, one subtree per gated net with 4-16 sinks), latency-balanced (15-23 delay bufs).
   Skew 0.26-0.6 ns. No ICG cell needed (lgcp_1 exists but is on the PDK exclude lists; would save
   ~11 um2 x 336 = 3.7k). Enable-muxed flops instead of the port clock gates: +mux2 (18.1) per gated
   flop bit (~70/port) - 8 gates x 38/port = ~+1k/port = +19k total, plus a Q->mux feedback net per bit:
   worse for area and wiring; gating is not what caused the hold explosion (uncertainty was).
pnr9 (pnr6 + GRT_LAYER_ADJUSTMENTS [0,0.45,0.3,0.12,0]): GRT overflow 7,492 (M2 78.7%/1475 on 128.6k, M3 78.6%/5814, M4 38.5%/203); moves 23k of M2 demand to M4.
pnr6 DRT (runs/d): iter 0: 63,015 violations (M2 shorts 19.6k + spacing 9.4k, M3 shorts 9.1k, M4 shorts 13.1k); WL 2.41 m (M2 0.89, M3 1.11, M4 0.42).
pnr6 DRT: iter1 35,302 (M2 short 13.6k/spacing 7.6k, M3 short 2.0k, M4 short 10.6k), iter2 30,203 (M2 11.8k+6.9k, M3 1.6k, M4 8.9k). Slow convergence. pnr9 DRT restarted with DRT_OPT_ITERS=3 to get a located DRC report.
pnr6 DRT iter3 13,484 (M4 shorts 8,491 of it), iter4 11,349 (M2 2.1k, M3 0.46k, M4 8.8k): M4 shorts are persistent and M4 is nearly empty -> a structural M4 problem, not congestion.
pnr6 DRT iter5 10,197, iter6 9,785, iter7 9,613 (plateau; killed). M2/M3 were converging (iter6: M2 1.0k, M3 0.3k), M4 ~8.4k stuck.
pnr9 DRT (3 iters) report: 12,037 violations; 7,231 M4 shorts, ALL over the SRAM macros (x 300-700 and 1300-1700,
   y 300-700), with inst:prog_sram/data_sram and VPWR/VGND (the macros' M4 power columns).
ROOT CAUSE (DRT): the SRAM LEFs obstruct M1 and M3 fully but M4 only partly (61k of 140k um2 for the 1P:
   power columns VDD!/VSS!/VDDARRAY! every ~11.2 um plus OBS strips). GRT sees free M4 tracks over the
   macros and sends vertical wires across them; DRT cannot legalise them there.
   Fix: Metal4 routing obstruction over each macro (ROUTING_OBSTRUCTIONS in LibreLane; inset 1 um in y
   to keep the PDN stubs clear). pnr10 = pnr9 config + that obstruction (added to pnr6's pre-GRT odb), GRT+DRT.
   pnr10 GRT identical to pnr9 (7,492): GRT never used M4 over the macros. It is DRT: routed DEF of pnr9 has 2,105 M4
   segments (24.9 mm, half of them wrong-way horizontal) over the macros from only 64 nets (SRAM A_DIN/A_DOUT/B_DOUT
   nets and others whose guide gcells straddle the macro edge), which then short the macros' M4 power columns.
pnr10 DRT: iter0 54,363 (M4 shorts 14.3k), iter1 27,969 (M4 shorts 11.9k): the M4 obstruction does NOT help.
   Reason: DRT's maze search routes through blockages (reported as shorts) when the legal detour is too costly;
   routed DEF of pnr9: e.g. time_base[7] runs horizontally on M4 straight across prog_sram (x 297->714, y 478):
   left lobe <-> middle lobe traffic that otherwise has to go under the macro through the congested bottom strip.
   So the persistent M4 shorts are trapped nets = congestion + the E-shaped floorplan. ROUTING_OBSTRUCTIONS dropped.
pnr7d: DRT on pnr7 (compact floorplan, density 55). pnr12: pnr7 + layer adj + FP_OBSTRUCTIONS on the
   100 um column between the macros (no cells there), Floorplan -> DRT.
pnr12 GRT: overflow 10,373 (M2 77.2%/1597, M3 79.3%/8455, M4 35.6%/321), WL 3.23 m: blocking the column costs GRT overflow.
pnr7d DRT iter0: 60,643 (M2 short 19.9k, M3 short 8.9k, M4 short 11.0k).
pnr7d DRT iter1: 33,183 (M2 short 14.0k/spacing 7.4k, M3 short 2.1k, M4 short 8.4k) vs pnr6 iter1 35,302 (M4 10.6k).
pnr12 DRT iter0: 59,571.

## Summary / what must shrink
- Config fixes (hold-uncertainty SDC, CTS buffers, NDR none, hold margins, density 55, layer adj) take std area
  588k -> 472k and GRT overflow 19.5k -> 7.5k, timing typ +9.4 ns flop slack. Still not routable:
  DRT plateaus ~9.6k (pnr6, iter 7): ~8k are M4 shorts of a few dozen nets that DRT pushes straight across the
  SRAMs because the legal detour (M3 under/around the macros) is full; the M2/M3 rest was still falling (1.3k).
- Capacity probe (pnr6): overflow 7.9k/3.5k/0.86k at 70/80/90% of raw tracks -> needs ~1.4x the M3 capacity,
  i.e. ~30% less wire demand. With placement spread over the whole core (density ~55), demand ~ cell area,
  so ~25-30% less std-cell area: 472k -> ~330-350k after PnR (synth 410k -> ~290-300k, i.e. -110..-120k um2 of logic).
pnr12 DRT iter1 31,588 with M4 shorts 13.4k (worse; killed). pnr7d iter2 28,860 (M2 11.9k+7.0k, M3 1.8k, M4 7.2k).
pnr7d DRT iter3 12,910 (M2 4.3k, M3 1.1k, M4 7.4k) -> same plateau shape as pnr6; killed. Best config: pnr-best/ (pnr7 + layer adj).

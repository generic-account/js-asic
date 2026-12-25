# Area levers of the barrel chip (measurement study, 2026-12-25)

Base: dsl-v4 at c5a67c4. Goal (docs/studies/pnr/notes.md): the chip does not
route; GRT needs ~30% less wire demand, i.e. roughly <= 300k um2 of synthesised
logic (yosys/LibreLane) instead of today's ~572k. Branch `area-study` holds the
generator flags used here (environment variables, area study only) and this note.

Method: hw/barrel_area.sh (yosys abc area script, CMOS5L typ liberty, OpenSTA,
no wires) on each block and on whole-chip variants. The "path" column is the
longest path to a flop in ns, at a 16.67 ns clock. Capability: `jsc -target
barrel-a -emit` under the same flags, using the image fit of the 29 boards and
13 combos (42 images; 22 fit at base). Some flags also limit the compiler and
image builder: threads, ports, condition entries, channels, and port features
through `Bchip.params`. The held-out sets (docs/studies/heldout-2.md and
heldout-1-src/results_*.md) are judged by the features each protocol uses.

## 1. Breakdown of the current chip (571.8k um2, path 8.69 ns)

| block | um2 | share | flops / latches / comb (um2) | signal pins (wire proxy) |
|---|---|---|---|---|
| barrel | 225.2k | 39% | 46.1k / 61.3k / 117.8k | 58.0k |
|   of which RF (8 thr x 8 x 16 b, latches + 2 async read muxes) | 53.2k | | 1.6k / 29.8k / 21.9k | 13.6k (densest: 3.8 pins/net) |
|   of which per-thread context excl. RF (PC, LR, T and its sticky compare, flags, 4 ~on entries, page) | ~8k x 8 = 64k | | | |
|   of which CRC unit (4 polys, steps 1-4 X, 5-8 W) | 19.0k | | | |
|   of which slot table / sched | 8.9k | | 5.5k flops | 1.6k |
|   of which decode | 2.6k | | | |
|   rest (X/W pipeline, ALU, shifters, port/event muxes, host staging) | ~77k | | | |
| 20 ports (on chip: 571.8 - 328.8 with ports blackboxed) | 243.0k | 42% | | 53.1k |
|   ui x5 (in only, hunt) | 11.5k each | | 4.6k / 1.6k / 5.2k | 2.5k |
|   uo x7 (out, readback) | 10.6k each | | 4.1k / 1.8k / 4.6k | 2.3k |
|   uio x7 (code table + hunt) | 16.0k each | | 5.1k / 3.4k / 7.5k | 3.7k |
|   lead x1 (+ lanes) | 16.8k | | 5.3k / 3.4k / 8.1k | 4.0k |
| bchan (8 rings) | 47.5k | 8% | 17.6k / 0 / 29.9k | 12.9k |
| cond unit (8 entries, 4 counters, 4 stamps, 4 filters) | 39.8k | 7% | 10.0k / 9.2k / 20.6k | 10.3k |
| other: host SPI, pin sync, clock nets, pin drivers, host cond regs, readback | 16.3k | 3% | | |
| chip | 571.8k | | 179k / 119k / 274k | 137.7k |

The ports and the barrel each carry ~40% of the signal pins. The long nets
are the port broadcast bus: tbase, wd, wd_q, f, f_q and op, about 76 bits
going to every port. Each port also sends about 25 bits back to the barrel.
So the wiring grows with the port count, not just with the port area.
About one buf_1 per flop (6.8k um2 in the barrel) is a yosys artefact of
this flow; LibreLane's synthesis comes out ~3.5% smaller (306.0k vs 315.3k
on package C).

## 2. Levers (measured)

Area deltas are whole-chip numbers where a chip was built (marked chip);
otherwise they are block deltas times the instance count.

| lever | area | path | capability lost (49 programs / 42 images; held-out) |
|---|---|---|---|
| **a. ports, fixed pins** 20 -> 16 (ui1-4 lose their port) | chip 525.1k (-46.7k) | 8.89 | spi_pair, i2s_slave, i2s_master, wiegand (they read ui1-4): 22 -> 18 |
| ports, fixed pins 20 -> 12 (uo4-6 and all ui lose) | chip 477.6k (-94.2k) | 8.25 | 10 images: + uart, uart_proxy, can_fd, jtag, modbus, jtag combo |
| **pin mux** (any port to any of the 20 pins, 5-bit select per port, port select per drivable pin) | +21.9k at 20 ports (chip 593.7k); ~+6k at 6 ports | 8.42 | gains flexibility: a port count instead of a pin plan |
| ports 10 + mux | (in pkg A) | | none of the 22. Needs: jtag combo 9, 8x uart/dshot 8, singles <= 4 (clock pins via clock nets, qspi lanes via the lead) |
| ports 8 + mux | -2 ports ~ -20k | | jtag+uart x2+4 dshot (9 ports). Held-out: none (HD44780 7 pins is the max) |
| ports 6 + mux | -4 ports ~ -40k | | + 8 uart tx, 8 dshot; held-out HD44780 (7 pins) unless RW is tied |
| **b. code table** off (uio, lead) | -3.3k / port, -26k on 8 | 4.01 | none: no board uses it; minimal-changes.md: LUT not needed for held-out coverage. Lost: future NRZI/biphase/pulse-width coding in the port |
| hunt (hs) only on lead + 1 port | -1.7k / port, ~-20k | 4.50 | none if a board has <= 2 hunting receives (eth SFD, dcc, sd); without any hs: ethernet slots 2 -> 9, eth combos +7 slots |
| uo without rx (mon/rsy/es/rnet/ck) | -1.6k / uo | | i2c/can readback, spi-target miso (ck), rnet pairs on uo pins; small area, real loss: not worth it |
| ui without the hunt | -1.8k / ui | | as hs above |
| tick select (prescaler) off | -0.9..-1.2k / port, ~-20k | 3.77 | cec, dali, ir_nec, onewire reset, wiegand gaps; held-out RC-5, PT2262, SDI-12, KNX, MDB, DHT22, IO-Link (heldout-2 gap 2). No |
| other single features (od, manch, rsy, es, stamp, ck, rnet, co) | -0.1..-0.5k each / port | | each serves named protocols (i2c/onewire, eth, can, uart, stamps, spi target, jtag tdo, our clock): keep |
| **c. threads** 8 -> 6 | barrel -30.7k (194.5k) | 6.49 | combos with 7-8 threads: jtag+uart x2+4 dshot, 8 uart tx, 8 dshot (22 -> 19). Held-out: none (single protocols, 1-2 threads) |
| threads 8 -> 4 | barrel -58.6k (166.6k); chip 514.3k (-57.5k) | 5.81 (chip 9.10) | the same 3 combos; also any future combo of 5-8 processes |
| ~on entries 4 -> 2 per thread | barrel -18.6k (206.6k) | 6.11 | none: max ~on in use is 2 (can_fd, i2c, modbus, usb, can). Risk: held-out smbus first draft needed 7 (engine) |
| ~on 4 -> 1 | barrel -29.2k | 6.08 | 7 instances use 2 |
| RF 8 -> 4 regs / thread (ISA change) | ~-26k (half the RF) | | not measured on the compiler: bit subroutines take 3-4 registers plus temps; heavy spills to the page. High |
| RF as flops instead of latches | barrel 311.1k (+85.8k) | 6.87 | (worse) |
| RF in an SRAM macro | std -51k, macro +105k to +210k | ~+3 ns in X (macro clk->Q 3.1 ns) | timing fits (read in D, data in X, write in W, interlock A has no same-thread RAW). But the RF needs 2 reads + 1 write per cycle and half-word writes. 2P_64x32 (52.6k, 703 x 75 um) has no bit mask, so it takes 2 macros plus pair-only writes (an ISA/compiler change), or 4 macros (210k). 2P_1024x16 (155k for 1k bits) is absurd. Not viable on area |
| CRC unit off | barrel -19.0k | 6.75 | CRC in software: can, can_fd, usb, eth, sd, hdlc, modbus, dshot, onewire (+8 ops/byte). No |
| **d. cond** stamps + filters off (4 counters kept) | -6.0k (33.8k) | 2.06 | none: the compiler never uses stamps or filters (Layout.cond has no such field). Lost: host-read edge stamps, glitch filter |
| cond reads only the port pins (6 sources, pin mux) | -3.9k more (29.9k) | 2.17 | watches on non-port pins (a clock pin we drive); low |
| cond counters 4 -> 2 | -5.9k more (27.9k) | 2.16 | 22 -> 13: can_fd, cec, i2s x2, modbus, ps2, wiegand ... |
| cond 8 -> 4 entries | -17.0k (22.8k) | 2.15 | 22 -> 14: spi_pair, i2c_pair, cec, i2s x2, modbus, ps2, wiegand. No |
| **e. bchan** 8 -> 6 rings | -10.3k (37.2k) | 4.98 | dshot_bidir (8 rings), 4 dshot_bidir, 8 uart tx, 8 dshot, jtag combo (22 -> 17) |
| bchan 8 -> 4 | -19.9k (27.6k) | 4.85 | the same 5 |
| bchan power-of-2 sizes | -1.3k | 4.29 | not worth it |
| **f. port item 16 -> 8 bit** (d 8; tport needs w <= d, so timer 8 bit) | -2.2..-3.3k / port (~-19%) | 3.58 | 8-bit stamps; every phase > 255 cycles on a tick (16-cycle steps from 4.3 us); 16-bit streams take 2x the ops (eth P=6: an item per 48 cycles); qspi lanes 2 bit times per item. High |
| timer 12 -> 10 bit (tick kept) | -0.4k / port | 4.81 | phases 1024..4095 cycles (17-68 us) run on the /16 tick: exact to 16 cycles (uart <= 57.6k: < 0.5%). Low |
| **g. prog SRAM** 1024 -> 512 words | macro -60k (no std) | | > 512 words: i2c_pair, can_fd, cec, onewire, dshot_bidir ... No |
| **data SRAM 2P -> 1P_1024x16** (host shares port A in thread-idle cycles, like the prog SRAM) | macro -75k (155k -> 80k), +~1k std | | none for the threads; host data access waits for a free cycle. A floorplan lever (below) |

## 3. Packages (chip measured; capability from jsc -emit under the same flags)

All three drop the code table, keep the hunt on the lead and one more port,
use 2 ~on entries per thread, and turn the cond stamps and filters off. The
pin mux (any port to any pin) turns the port count into a pool. Flags:
`BP_MUX=lead,uio,uo,... BR_PORTS=n BR_THREADS=t BR_ON=2 BP_LEAD=-code
BP_UIO=-code BP_UO=+od,+stamp BP_COND=stamp_entries=0,filt_entries=0`.

| package | chip um2 | path | images fit (base 22) | lost |
|---|---|---|---|---|
| A: 8 threads, 10 ports + mux | 415.6k (-27%) | 7.94 | 22 | none. Not enough area (the old 425k did not route) |
| B: 6 threads, 6 ports + mux | 339.5k (-41%) | 7.57 | 19 | jtag+uart x2+4 dshot, 8 uart tx, 8 dshot (all 7-8 processes) |
| **C: 4 threads, 6 ports + mux** | **315.3k (-45%)**; LibreLane synth 306.0k | 8.20 | 19 | the same 3 as B, plus any future combo of 5-6 processes; held-out HD44780 (7 pins) |
| C': C + cond on port pins + timer 10 bit | ~309k (est.) | | 19 | + low items above |
| B8: 6 threads, 8 ports + mux | 365.2k | 7.57 | 19 | as B; 2 more ports for combos (GRT 139, borderline) |
| A8: 8 threads, 8 ports + mux | 392.5k | 8.23 | 21 | jtag+uart x2+4 dshot (9 ports); does not route (GRT 5.5k) |
| (D: 4 threads, 8 ports, 4 rings, cond 4 entries) | 306.8k | 7.44 | 9 | 13 boards: cond/rings. Shown only to contrast with C |

Recommendation: **B plus the 1P data SRAM floorplan**. It is the most
capable package that routes at GRT: 6 threads, 6 ports through the pin mux,
19 of 22 images, every board alone, and no held-out protocol lost except
HD44780's 7th pin. C buys margin (GRT 0 at M3 61% instead of 65%) for 2
fewer threads. Neither changes per-thread speed or the ISA.

Package C's 315k splits into barrel 145.2k, bchan 47.5k, cond 33.8k, and
~89k for the 6 ports, the mux and the rest. Per-thread speed is unchanged
because the slot table keeps 8 entries. Every board on its own still fits,
since each needs at most 4 threads and 4 ports through the mux. What C gives
up is multi-protocol combos. B keeps 6 processes for 24k more.

## 4. Floorplan ideas (wire demand)

- Pins: the TT template fixes them at the top-left (x 30-191 um), so they
  cannot be spread out. With the pin mux, only the mux (20 pads, 6 ports)
  needs to sit at the pins. The ports can then sit next to the barrel's W
  stage, which keeps the 76-bit broadcast bus short; with 6 sinks instead of
  20 it is ~3x less wire.
- Macros at the core edge: both SRAMs top-right (pnr5/pnr7: prog x=768,
  data x=1308) remove the E-shaped std region. The study found this neutral
  once density is 55, but it was measured at 471k of std cells.
- Data SRAM 2P -> 1P_1024x16 (237 x 336 um): 75k more std area (+8%).
  Prog (417 x 336) and data could then sit side by side in the top-right
  corner (~780 um wide with the 124 um PDN gap), which leaves one
  1724 x 690 um region less a corner.
- Keep the RF in latches but give it one compact region. It is the densest
  block (3.8 pins/net), and its 32:1 and 64:1 read muxes should stay local.

## 5. GRT probe (package C)

LibreLane 3.1, the best config from the PnR study
(docs/studies/pnr/config_merged.json + pnr.sdc: hold-uncertainty SDC, CTS
buf_4, layer adjustments), run `--to OpenROAD.GlobalRouting`. Package C's
netlist (pkgC.env) synthesises to 306.0k (LibreLane).

| run | floorplan | std after CTS | GRT overflow (M2 / M3 / M4) | M3 use | WL |
|---|---|---|---|---|---|
| pnr7 (study's best, today's 572k chip at the old HEAD's 410k) | prog x=768, data 2P x=1308, density 55 | 472k | 7,966 (1,494 / 6,189 / 283) | 80% | 3.17 m |
| pkgC-a | same as pnr7 | 349k | 2,991 (162 / 2,782 / 47) | 61% | 2.37 m |
| pkgC-b | same, density 40 | 346k | 1,959 (47 / 1,902 / 10) | 67% | 2.52 m |
| **pkgC-c** | **data SRAM 1P_1024x16 at x=933.6, prog at x=1294.6 (both top-right, 124 um PDN gap), density 40** | **348k** | **0 (0 / 0 / 0)** | **61%** | **2.28 m** |
| **pkgB-c** (6 thr, 6 ports; synth 330.5k) | the pkgC-c floorplan | **376k** | **0 (0 / 0 / 0)** | **65%** | **2.43 m** |
| pkgB8-c (6 thr, 8 ports; synth 353.7k) | the pkgC-c floorplan | 403k | 139 (7 / 131 / 1) | 67% | 2.63 m |
| pkgA8-c (8 thr, 8 ports; synth 376.8k, ours 392.5k) | the pkgC-c floorplan | 430k | 5,521 (548 / 4,881 / 92) | 74% | 3.23 m |
| pkgA-c (8 thr, 10 ports; synth 401.2k) | the pkgC-c floorplan | 459k | 3,521 (274 / 3,142 / 105) | 73% | 3.13 m |

The limit is about 330-350k of LibreLane synthesis (~375-400k of std cells
after CTS) with this floorplan. B routes at GRT; B8 is borderline. A and A8
do not; their two overflow numbers are out of order, which shows how noisy a
single GRT run is.

In pkgC-a and pkgC-b the overflow sat in two places: the 124 um channel
between the macros, and the strip below them on the side toward the left
lobe (guide map, pnrx/guide.py). The 1P data SRAM is 166 um narrower and
50 um shorter, which removes most of that pinch. pkgC-c's config is
docs/studies/area-levers/config_pkgC_1p.json. Its netlist uses
`BP_DATA1P=1`, a probe-only stand-in: the host takes data SRAM cycles the
threads leave free but is not held off, so the real RTL needs a host wait.
DRT was not run. Stacking prog and data in one column at the right edge
does not fit: the pdn_cfg bars need about 17 um between the macros and
8.5 um outside them, and 2 x 336.5 + 34 > 703 um of core height.

## Reproduce

Area-study branch only, not for dsl-v4: Barrel.threads/ports/on_entries
(BR_THREADS, BR_PORTS, BR_ON, BR_NOCRC), Bchan.channels (BC_CH, BC_POW2),
Bchip port features per class (BP_UI/UO/UIO/LEAD/ALL: +f/-f, tick=, d=, w=),
pin mux (BP_MUX), cond (BP_COND=key=v,...), and the compiler's
Cond_net.entries/low_entries (CN_ENTRIES, CN_LOW). The image builder takes
max_threads from Barrel.threads, and in mux mode it counts ports instead of
checking pins. `hw/bin/bvar.exe DIR NAME chip barrel bchan cond rf dec
tport_<cls>` writes the Verilog, then hw/barrel_area.sh measures it. In mux
mode the image builder's port count underestimates combos (8 uart tx counts
as 1), so the lost-combo rows above use jsc's prt - clk column.

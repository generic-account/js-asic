# Review: the chip top as silicon (rev-chip)

Scope: hw/src/bchip.ml, host_spi.ml (the SPI host; bhost.ml is the host
protocol / image side), data1p.ml, the SRAM macro hookup, the pad
synchronisers, the latch / clock-gate storage (barrel.ml `word`,
tport.ml `store` / `gr`), the generated TT top. Base origin/dsl-v4 @
81a5132, BARREL_VARIANT=C, packages `default` and `C`.

What was run (scripts in tools/chipcheck/, nothing in hw/ changed):

- `check.sh OUT PKG`: the silicon build (`gen --top barrel`) through yosys
  (`proc; check; flatten`, IHP cells as behavioural models, cells_beh.v),
  then `cdc.py` (bit-level fan-out of every pad input, reset and clock
  sources, ICG structure) and `loops.py` (SCCs of the combinational graph,
  with and without latches).
- `xsim.sh OUT PKG TEST...`: each e2e test's own pad stimulus (E2E_VCD ->
  `vcd2stim.py`) replayed in Icarus into three builds with the PDK's cell
  UDP models and SRAM behavioural models: the sim build (`simgen.ml`, what
  Cyclesim runs), the silicon build with X init (every flop, latch and
  SRAM word X until reset), the silicon build with random SRAM contents.
  Pass = no X on any pad and the three pad traces identical, cycle by
  cycle. `gce.sh` ran it on GCE (results below).
- `xscan.py`: whole-chip VCD of a silicon run, which state elements hold X
  after reset.
- OpenSTA on the synthesised package C netlist (hw/pkg_area.sh method)
  with latch endpoints and clock-gating checks included.
- Verilator `--lint-only -Wall` on both silicon netlists.
- tools/chipcheck/rst: a 10-line Cyclesim model of bchip's reset
  synchroniser.

## Findings, ranked

### 1. risk — Cyclesim never applies bchip's reset; the e2e / hw tests never exercise reset

bchip.ml:392 builds `reset = ~(reg (reg vdd))` with async reset `~rst_n`.
Hardcaml Cyclesim treats an async reset as edge-triggered: a reset that is
high from cycle 0 (the synchroniser's flops start at 0, so `reset` = 1)
never has a rising edge and is never applied. tools/chipcheck/rst/rst.ml
shows it: with rst_n held 0, a counter on `reset` counts from edge 0, and
`reset` itself falls after edge 1 while rst_n is still 0. Icarus (and
silicon) hold every flop through edge 3 and release at edge 4.

Consequences, measured: (a) in the e2e the slot counter runs 3 cycles ahead
of the RTL as silicon would run it for the same rst_n / SPI waveform (the
replay of the same pad stimulus in Icarus shows every port edge 4 cycles
later, relative to MISO, than in the Cyclesim VCD); (b) no test, block or chip, ever runs with reset applied:
the e2e's 2-cycle rst_n pulse is a no-op. Today this is benign only because
every flop's reset value is 0 (checked: 1171 async-reset flops, 0 non-zero
reset values) and Cyclesim zero-initialises: a non-zero reset value added
later, or a mid-run rst_n, would diverge silently.
Confidence high. Fix (test side, no area): in e2e/rtl.ml and the hw tests,
start with rst_n = 1 for one cycle, then 0 for 2, then 1 (a real edge on
`~rst_n`), or use Cyclesim's `Config` reset handling; add an assertion that
`reset` is 1 during the pulse. tools/chipcheck/xsim.sh is the
silicon-accurate cross-check.

### 2. risk — 2P data SRAM: same-address collisions are undefined on silicon, read-before-write in the model

The IHP datasheet (RM_IHPSG13_2P_1024x16: "there is no conflict handling
included"). bchip.ml:461-464: port B reads every cycle it does not write
(`ren = ~wen`), at the host's bus address (data window) or the channel head.
Port A (threads) can write that word in the same cycle: a thread ST to a
result/var word the host is reading (the case that matters), or a PUSH into
an empty to-host channel whose head the window previews (benign: the host
checks count first and B re-reads the next cycle). The B output of that cycle is
undefined on silicon; Cyclesim's `Read_before_write` returns the old word,
so the e2e cannot see it. The host takes bit 7 live and bits 6:0 at the
synchronised SCLK rise (host_spi.ml:76-79), so a collision in the 1-3
cycles before a byte's sample gives a byte that is neither old nor new.
Also write/write (host data write vs thread ST, same word): word undefined.
Package C (1P, data1p.ml) has none of this: the arbiter serialises.
Confidence: mechanism high (datasheet + code); frequency low (needs a
thread writing the word the host polls within ~3 cycles of the sample).
Fix: B-port collision guard in bchip, `coll = a.wen & (a.addr == b.addr)`
registered, and hold b_dout (skip the update) for that cycle, the next
continuous read refreshes it: a 10-bit comparator + 1 flop + B_REN gating,
~150 µm², no timing risk (B is not on a critical path). Model: make the sim
RAM return X/random on a collision so the e2e can see it.

### 3. risk — the committed TT top and its gate-level test are the engine (see tapeout.md)

Covered by docs/reviews/tapeout.md (J8, P10, T2, T3, Y1, Y3): src/,
info.yaml and test/test.py are still the engine's (0x95F pin_share), so the
GL test of the real submission would test nothing of the barrel. Confirmed
here. tools/chipcheck/tb_replay.v + xsim.sh already run the silicon build
with the PDK cell and SRAM models in Icarus on real e2e stimulus: the same
file list (-gspecify -DFUNCTIONAL, the 3 macro models + core_behavioral)
is what test/Makefile needs for T2.

### 4. weakness — uo pads drive 0 from reset until the boot program runs

TT uo has no enable; bchip's uo pins (ports 8..14, mux "none") are low from
reset through the whole image load (program over SPI: milliseconds) until
the boot puts each line at its idle level. A line that idles high on a uo
pin (UART TX, an active-low enable, SPI CS) sees a long low: a break /
spurious select at every load and every reset. uio pins are released (oe =
0) in that time, which is correct. Fix (no RTL): the image builder prefers
uio pins for idle-high outputs, and the docs tell the user to pull them up;
or a host-written "reset idle level" register for uo (7 flops, written
first in the load).

### 5. weakness — torn host reads of live registers (bit 7 vs bits 6:0)

host_spi.ml:79/87: miso shows `msb rdata` live until the synchronised
rise, and `tx` loads bits 6:0 at that rise (2-3 cycles after the master
sampled bit 7). rdata for 0x3408/9 (cond level / fired), 0x3420+ (a
counter, `c_byte`, bchip.ml:664, updates every cycle), the channel counts
and the 2P word preview change at any cycle. A change in that window gives
a byte that is neither the old nor the new value (counter 0x7F->0x80 can
read 0x00 or 0xFF). Confidence high (code path); impact low (the host
re-reads status). Fix: capture rdata into an 8-bit register when the byte
starts (count = 0, at the synchronised fall that ends the previous byte)
and send all 8 bits from it: 8 flops, ~120 µm².

### 6. weakness — combinational, unregistered pad outputs; one static hazard on open-drain oe

uo_out, uio_out, uio_oe are combinational: pin driver mux (3-bit select),
clock-net pmux (5-bit select over the ports), the lane mux, and the
shared-clock merge (bchip.ml:588-600). Most are single-input changes of
flops with static selects (hazard-free), but an od port's
`pin_oe = drv & ~(od & lvl)` (tport.ml:1418) has both drv and lvl changing
in one edge (seg_start / wbit set both): drv 0->1 with lvl 0->1 (a released
low segment followed by a TX 1 bit) is a static-0 hazard, a sub-ns pull-low
pulse on an open-drain line (SDA during SCL high would look like a START).
Select writes (0x3220, 0x3210, 0x3260) glitch the pin once (load time).
Confidence: hazard exists logically; whether the pad passes a ~100 ps
pulse is unknown (likely filtered by pad slew). Fix: register uio_oe /
uio_out / uo_out at the pad (24 flops, ~400 µm², +1 cycle on every pin:
the compiler's timing model and pin_s readback shift by one, so it is an
ISA-timing change), or only `oe` of od-capable ports (8 flops).

### 7. weakness — barrel_area.sh's "longest path" leaves out latch endpoints

hw/barrel_area.sh:37 reports `-to [all_registers -edge_triggered]`. The
clock-gate enable latches (dllrq D) and the gating checks are not in the
figure quoted in docs (8.68 / 9.05 ns). Measured on package C (typ, ideal
clocks): worst dllrq D arrival 7.03 ns against the falling edge (8.33 ns,
1.30 ns before even needing to borrow; borrow to 16.67 allowed), from a
tport config latch (dlhrq_1017) through 55 cells; gating checks on the
and2 inputs met (setup 8.13 ns, hold 0.15 ns ideal). So no violation, but
the published number is not the chip's worst path. Fix: add the two
latch-endpoint `report_checks` (tools/chipcheck has the commands in this
review's log) to barrel_area.sh.

### 8. note — the latches are intended, structurally clean and STA-analysable

`default`: 4330 latches = 3858 data latches (sg13cmos5l_dlhrq_1: RF
2048 + contexts / host tables + tport config and pending command) + 472
clock-gate enable latches (dllrq_1); 97 flops on gated clocks. `C`: 1759 =
1583 + 176. Checked (cdc.py, loops.py): every latch EN and gated-flop CLK
is `and2(clk, dllrq.Q)` with the dllrq open while clk is low (3955 / 1609
gates: all ok); no purely combinational loop; the two latch loops per chip
each pass both a dllrq (open clk low) and a dlhrq (open gclk high), so
never transparent at once; every latch and flop has the single reset
synchroniser flop on its async reset (5133 / 2241 sinks). OpenSTA infers
the gating checks and does time borrowing on the latches. Data latch D is
a flop (bank data, wd_q) with T/2 setup to the falling edge, the protocol
of storage.ml. Duty cycle matters only for that T/2: at 60 MHz a 30/70
clock still leaves > 4 ns for clk->q + wire.

### 9. note — pad inputs, SPI, reset: clean

- Every ui_in / uio_in bit reaches exactly one flop D (no logic first), and
  that flop reaches exactly one flop D: 16 plain 2-flop synchronisers
  (pin_s and host_spi's), both packages. No pad input reaches an output,
  a latch, a clock or a reset through logic. No multi-bit CDC: each pad is
  synchronised once and all multi-bit values (SPI bytes, nibbles) are
  assembled in the clk domain.
- SCLK is not a clock: sampled, edge-detected (host_spi.ml). `miso_oe`
  (raw cs_n) is not used by bchip. Contract: SCLK phases >= 2 clk samples
  (<= 15 MHz), MOSI changes on falls.
- rst_n: async assert (clears uio_oe at once, no clock needed), sync
  release through 2 flops, one reset net for every flop and latch; all reset
  values 0; dllrq gates reset to 0, so no gated clock pulses while reset is
  released.
- TT: tt_um interface exact; ena ignored (allowed); uo[7] = MISO always
  driven; uio_oe = 0 in reset.

### 10. note: X / random-init replay shows the silicon build = the sim build

GCE run (tools/chipcheck/gce.sh, c3-standard-8, 1.35 h, $0.20,
E2E_MAX_CYCLES=60000): every e2e test's pad stimulus, replayed into
three builds per chip instance.

| package | tests | chip runs | cycles | pad traces identical (sim / si-X / si-rand) | differ |
|---|---|---|---|---|---|
| default | 39 | 131 | 5.31 M | 112 | 19, MISO only, X vs value |
| C | 16 | 63 | 2.47 M | 52 | 11, the same |

The differences are always on uo[7] (MISO) and nowhere else: 168
X-cycles across all runs, and uio_out, uio_oe and uo[6:0] never show X.
In each case the sim build shows the same X as the silicon X-init run, and
only the random-SRAM run has a value. Traced (uart, chip 2, cycles
11736-11738): this is host_spi's preview of the next window address after
the frame's last byte. After the pop, the head is a ring word that was
never written (B_ADDR 19), and the preview reaches MISO while cs_n is
already going high, so the master never samples it. The cause is
uninitialised SRAM, not a fault in the build. On silicon it is a random
MISO level outside the sampled bits. So the silicon build (latches, clock
gates, macros) and the sim build behave the same, cycle for cycle, at the
pads, on 7.8 M cycles.

Inside, after reset, X from the never-read SRAM output registers reaches
only pipeline / staging flops: in default, `ctx_*_d` and decode regs (84
regs at the end of push_pull); in C, none. It never reaches an
architectural latch or a pad. Icarus resolves X selects of `case` muxes
optimistically, so the random-SRAM run, with identical pads, is the
stronger of the two checks. Nothing reads uninitialised SRAM in a way that
matters: the slot table resets invalid, so nothing fetches before the host
loads, and the image zeroes every page. One related host rule: a window
byte read past the last pop shows stale or random data. The host already
checks count first.

Cyclesim differs from this replay only by finding 1's reset offset (the
replay is compared build against build in Icarus, not against Cyclesim).

## Not defects (checked)

- Verilator lint: COMBDLY (Hardcaml's `<=` in `always @*`), UNOPTFLAT (the
  latch loops of §8), CMPCONST / UNSIGNED (constant range compares), the
  macro blackboxes' undriven DOUT. Nothing real.
- yosys `check`: no multiple drivers, no undriven nets; its "logic loops"
  are the latch loops of §8.
- SRAM hookup: DLY tied 1 (the model's required level), BIST pins tied off,
  MEN 1, BM all ones; 1P prog: fetch and host write never in one cycle.
- Shared-clock merge (agree flop): hazard-free for one changing input; it
  relies on the documented rule that a group's nets share one idle level.

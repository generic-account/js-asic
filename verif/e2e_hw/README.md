# Chip-level formal: the barrel chip running a jsc image, at its pins

Layer "composition" of the proof chain (docs/verification.md): the real
`Bchip.create` (simulation build) running the image that
`jsc -target barrel-a` emits for a board (compile/barrel.ml,
barrel_image.ml), set up by the same host sequence the e2e harness uses
(e2e/rtl.ml: load, boot program, params, pushes, first starts, go), against
a monitor written from the protocol standard and an adversarial line.

```
make formal-chip                     # every scenario + its mutant, FORMAL_CHIP_TO s per engine run
verif/e2e_hw/run.sh SCEN OUT [TO] [ENGINES]   # one scenario (gen, AIG, engines in parallel)
_build/default/verif/e2e_hw/gen.exe -list     # the scenarios and their depths
_build/default/verif/e2e_hw/gen.exe SCEN DIR [-mutant] [-sim N] [-seed K]   # build one miter + random-sim smoke test
_build/default/verif/e2e_hw/repro.exe BOARD INST TR [P=V|push:F=V ...] -- pin:cycle:level ...
                                     # replay a counterexample's pins: interpreter vs RTL (the e2e verdict)
```

Burst: `burst sweep verif/e2e_hw/grid.toml --backend gce --workers 4 --parallel 2` (variant C).

## How a miter is built (gen.ml, env.ml, scen.ml)

- **Image**: `Barrel.compile_program` + `Barrel_image.of_program` of the
  board (dsl/examples/boards.ml), exactly what e2e runs.
- **Setup, folded**: gen runs e2e/rtl.ml's setup on the chip in Cyclesim
  and records every input (`Rtl.record`). The miter replays it through
  inputs b_rst_n, b_ui, b_uio (b_end ends the setup), in Cyclesim again,
  and every register's value at the end of the replay becomes its Verilog
  initial value (registers are renamed fr_<uid> so the two agree;
  regs.txt maps them back). The setup takes 6.5-8.5k cycles (SPI host
  frames); the solver starts at the board's cycle 0. `yosys sim -w` was
  ~3 cycles/s on this design, hence the Cyclesim fold.
- **Symbolic data**: registers the scenario names (the message words
  pushed in the setup) get no initial value: every proof covers every
  value, not the pushed one.
- **Memories**: the program SRAM is a ROM of the image (its load writes
  are ignored; none may happen after the setup: `prog_not_written`).
  The data SRAM keeps as exact registers only the words the threads read
  in gen's random simulations, plus the symbolic words; any other read
  returns a free value and is asserted never to happen
  (`mem_a_reads_tracked`), so the threads always see exact memory. Read
  before write, as Bchip's Ram model.
- **Unused ports cut**: every chip port no thread of the image binds is
  replaced by free outputs (an over-approximation; no op of the program
  selects them). 7.4k -> 4.5k latches, 81k -> 56k ANDs (uart_tx).
- **Host**: idle after the setup (cs_n high). Messages to send are in
  the ring before cycle 0; received words are checked where the chip
  writes them into its host ring (data SRAM port A).
- **Properties**: asserts `a_*`, assumes `u_*`, covers `k_*` as outputs
  of `e2e`; harness.sv makes free inputs `anyseq`. aig.ys is SBY's
  model generation for abc; prove.sh runs abc `bmc3` to the scenario's
  depth (frames counted from cycle 0, the end of the setup) or
  `scorr; pdr` (unbounded). A FAIL is named from design.ywa.
- **Mutant** (teeth): `gen -mutant` flips one bit of every expected value
  (byte, word, MISO bit); its bmc3 must FAIL.
- **Smoke**: gen simulates the miter (replay, then random free inputs
  re-drawn while an assumption fails) for the depth with 4 seeds; every
  assertion must hold.

## Monitors and adversaries (from the standard, not the port)

- **UART 8E1** (`uart_mon.ml`; dsl/examples/uart.ml, frames.ml Uart,
  line_uart.ml): the monitor decodes the line cycle-exact from each start
  fall: start bit 0, 8 data bits LSB first, even parity, stop 1, edges
  only at bit boundaries, line only falls while idle. The adversary sends
  up to n characters at any time (back to back included) with a free
  byte, free parity bit and free stop bit (so parity and framing errors
  too); every bit p-1, p or p+1 cycles with cumulative drift within
  +-dmax of the ideal grid; optional 1-cycle glitches inside a bit
  (offset 2..len-3, outside the read window p/2 +- (dmax+2), not after
  the stop bit's window, not on the idle line); each change reaches the
  pad 0 or 1 cycle late (free: synchroniser resolution). Expected word:
  0 @ byte, 0x101 bad parity, 0x102 bad stop (framing first).
- **SPI mode 0 controller** (`spi_mon.ml`; spi.ml, frames.ml Spi.target):
  CS falls after >= csgap high; first SCK rise >= csetup after it; each
  SCK level >= hmin; CS rises with SCK low at any bit; MOSI free except
  setup before and hold after each rise; each pad 0/1 cycle late,
  independently.

## Results (issue variant C: BARREL_VARIANT=C at build and run)

RESULTS_TABLE

## Assumptions (what a PASS does not cover)

- **Setup concrete**: one host sequence (the e2e harness's), one image per
  board; only the scenario's message words are symbolic. Board cycle 0 is
  the end of that setup; the bounds count cycles from it.
- **Other threads**: only the threads the scenario starts run; the others
  stay unstarted (the e2e setup's state). Their ports are cut (free).
- **Memory**: exact only for the data words the threads read in gen's
  simulations (plus the symbolic words); every other read is asserted
  absent (`mem_a_reads_tracked`), so a PASS includes that no other word is
  read. The program SRAM is the image as ROM.
- **Host**: idle after the setup, except uart_tx (one SPI write frame at
  a free time, symbolic bytes, the e2e host's frame shape and 4-cycle
  bit time). Received words are checked as the chip writes them to its
  ring, not as the host reads them.
- **uart_rx**: at least `brk` idle cycles after a 0 stop bit before the
  next start (32 in the main scenarios; finding 1). A word must appear in
  the ring at most lmax = 96 cycles after its stop bit starts (the RTL
  takes up to ~85). Glitches are 1 cycle, outside the read window.
- **spi_target**: CS fall to first SCK rise >= 20 cycles, SCK levels >= 6,
  MOSI setup/hold 2, CS high >= 40; MISO release checked 40 cycles after
  CS rises (12 in the _r12 scenario); read data checked for the first
  transfer only; the order of read_data pops is not checked.
- **Bounds**: bmc3 to the scenario depth, so n = 2 messages each; a
  PROVED from pdr covers any number of cycles but still only the
  scenario's adversary (n messages; after them the line idles).

## Findings

1. **uart receiver misses a start bit after a framing error** (both
   variants). A stop bit read as 0, then the line idle for 8-19 cycles,
   then a character: the RTL decodes the wrong word (the interpreter is
   right on the same image). The root cause (the RTL, or the compiled
   program's timing that the interpreter does not model) is not isolated,
   so nothing is fixed here:
   ```
   # variant C, from the brk8 miter's smoke (seed 4): want 102, got 101
   BARREL_VARIANT=C repro.exe uart receiver receive_bytes baud_divisor=16 -- \
     0:8:0 0:25:1 0:88:0 0:120:1 0:136:0 0:153:1 0:168:0 0:185:1 0:193:0 \
     0:257:1 0:274:0 0:306:1 0:353:0 0:369:1 0:700:1
   # variant A: 0x00 with a 0 stop, 12 idle, 0x55: want 55, got 101
   BARREL_VARIANT=A repro.exe uart receiver receive_bytes baud_divisor=16 -- \
     $(python3 mkw.py 0x00,ok,0 g12 0x55,ok,1 g100)   # (variant C: PASS)
   ```
   (`mkw.py`: 8E1 waveform, p = 16, first start at cycle 10.) With 32
   idle cycles (or a valid stop bit) every scenario holds.
2. **spi target timing** (docs/flow.md, known): the chip needs >= ~16
   cycles from CS fall to the first SCK rise (the interpreter 6), and it
   releases MISO ~11 cycles after CS rises later than the interpreter
   (the trailing release, item a). e2e's spi_write fails in this tree
   (`want 1234, got 12d1`).

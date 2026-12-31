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

Burst: `burst sweep verif/e2e_hw/grid.toml --backend gce --machine c2d-standard-8 --workers 7 --parallel 1 --max-hours 4`
(burst_task.sh; a task is cut at 2 h, read the bmc3.out frames then).
Everything builds and runs with issue variant C (the only one on dsl-v4).

## How a miter is built (gen.ml, env.ml, scen.ml)

- **Image** (r5 W10b): the core's, as corec and e2e (`E2E_CORE=1`) build
  it: each instance's core version (dsl/core/boards/registry.ml) compiled
  by `Core_barrel.compile_program`, then `Barrel_image.of_program ~bank`;
  every instance of the scenario's board must have one. Package R5
  (`CHIP_PKG=R5`: the pin mux, 1P data SRAM; the scenario's pins map to
  the ports the image allocates, `Scen.port_at`; the data model is
  Bchip's 1P memory's formal hook). `E2E_HW_OLD=1`: the old jsc image
  (`Barrel.compile_program` alone), the rows of the results table below.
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
- **Host**: idle after the setup (cs_n high), but in uart_tx: there one
  host SPI write frame (the e2e host's waveform, 2 cycles a level)
  carries the symbolic bytes into the transmitter's ring at a free time
  (pushed before cycle 0, a word is popped before cycle 0 too: the
  thread runs ahead in its first start). Received words are checked
  where the chip writes them into its host ring (data SRAM port A).
- **Properties**: asserts `a_*`, assumes `u_*`, covers `k_*` as outputs
  of `e2e`; harness.sv makes free inputs `anyseq`. aig.ys is SBY's
  model generation for abc; prove.sh runs abc `dc2; scorr; bmc3` to the
  scenario's depth (frames counted from cycle 0, the end of the setup),
  `scorr; pdr` or `ind` (unbounded), or rIC3 (`kbmc`, `ric3`,
  `ric3inn`). A FAIL is named from design.ywa.
- **Mutant** (teeth): `gen -mutant` flips one bit of every expected value
  (byte and data bit, word, MISO bit); its bmc3 must FAIL.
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
  CS falls after >= csgap high (high long at cycle 0: the host idled); first SCK rise >= csetup after it; each
  SCK level >= hmin; CS rises with SCK low at any bit; MOSI free except
  setup before and hold after each rise; each pad 0/1 cycle late,
  independently.

## Results (issue variant C)

GCE spot VMs (c2d-standard-8 / n2-standard-8 / c3), abc 1.01 from the
oss-cad-suite of 2026-12-14; one scenario per VM, each engine capped
(`FORMAL_CHIP_TO`; here 3000-7200 s). "frames" count cycles from board
cycle 0 (the end of the folded setup). No engine proved any scenario
unbounded (pdr, `scorr; pdr`, rIC3 ic3: timeout or out of memory at 9 GB),
so every result is a bound (one of them, uart_rx_p16_n1_d0, to its full depth).

| scenario | image / board | adversary | result | engine | time | mutant (one expected bit flipped) |
|---|---|---|---|---|---|---|
| uart_tx_p16_n2 | uart: transmitter.send_bytes, baud_divisor 16 | host SPI write frame (2 symbolic bytes) at a free time | BOUNDED 251 (no complete character: the frame ends at 231; the first character's start bit and first data bits, each checked as read) | bmc3 after scorr | 7062 s (cap) | FAIL tx_bit_exact, frame 205, 1554 s |
| uart_rx_p16_n2_d2 | uart: receiver.receive_bytes, 16 | 8E1, free byte/parity/stop, drift +-2, late pads, 32 idle after a bad stop | BOUNDED 192 (the first word, when the RTL writes it by cycle 192) | bmc3 | 3000 s (cap) | FAIL rx_word_exact, frame 185, 662 s |
| uart_rx_p16_n2_d2_g | same | + 1-cycle glitches outside the read window | BOUNDED 196 (as above) | bmc3 | 3000 s (cap) | FAIL rx_word_exact, frame 185, 701 s |
| uart_rx_p16_n2_d0_brk8 | same | drift 0, only 8 idle after a bad stop | before the fix: BOUNDED 240 (smoke seed 4 hit finding 1 at cycle 449). After it (r4-chip2): BOUNDED 346 (the second word is written at ~386: not reached); smoke all seeds hold, seed 4 to 600 cycles covers both words | bmc3 | 7150 s (task cut at 2 h) | FAIL rx_word_exact, frame 187, 346 s |
| **uart_rx_p16_n1_d0** (r4-chip2) | same | one character, drift 0, free byte/parity/stop, late pads | **PASS to the full depth, frames 0..295** (the character, its word in the ring, and no phantom word to the end); pdr: no proof (frame 181 at 7170 s) | bmc3 | 2043 s | FAIL rx_word_exact, frame 187, 132 s |
| uart_rx_p16_n1_d2 (r4-chip2) | same | one character, drift +-2 | BOUNDED 274 of 300 (the word is written by ~206: covered) | bmc3 | 7124 s (task cut at 2 h) | FAIL rx_word_exact, frame 187, 274 s |
| spi_target_rd_h6_c20_s2_h2_g40_r40 | spi_pair: target 1 alone, 8 symbolic read words | mode-0 controller, reads only, SCK levels >= 6, CS->SCK >= 20, late pads | BOUNDED 140 (the command byte and the first read bits of the first transfer) | bmc3 after scorr | 6928 s (cap) | FAIL spi_miso_read_bit, frame 134, 4853 s |
| spi_target_rd_h6_c20_s2_h2_g40_r12 | same | same, MISO released 12 after CS rises | BOUNDED 139 (no transfer ends in the bound: finding 2's late release not reached) | bmc3 after scorr | 7112 s (cap) | FAIL spi_miso_read_bit, frame 134, 4814 s |
| spi_target_h6_c20_s2_h2_g40_r40 | same | reads and writes | BOUNDED 140 (no write byte completes: >= ~212) | bmc3 after scorr | 6925 s (cap) | FAIL spi_miso_read_bit, frame 134, 5782 s |

Smoke (gen, random simulation over the whole depth, 4 seeds + 1): every
assertion holds in every scenario but uart_rx brk8 (seed 4: finding 1);
every mutant fails in simulation. Sizes after `dc2; scorr`: uart_tx 2972
latches / 25k ANDs; uart_rx 1.1-1.3k / 9-11k; spi 1541 / 13.7k (the
miters before: 3.5k / 50k).

Engines tried and dropped for these sizes: rIC3 `-e bmc --bmc-kissat`
(117-131 frames in 5000 s, slower than bmc3), rIC3 ic3 (out of memory),
abc pdr (timeout in every scenario).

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
- **Bounds**: the scenarios are written for n = 2 messages (depth =
  `gen -list`), but the solvers reach only 140-251 frames: each result
  says what its bound covers (at most the first message). A PROVED would
  still cover only the scenario's adversary (n messages, then idle).

## Findings

1. **uart receiver missed a start bit after a framing error** (fixed in
   the compiler, r4-chip2). A stop bit read as 0, then the line idle for
   8-19 cycles, then a character: the RTL decoded the wrong word (the
   interpreter is right on the same image). Root cause: the lowering of a
   character receive's `~else_` (compile/barrel_lower.ml `else_label`)
   aborted the port (PABORT) and the machine's goto then wrote a new
   repeating RX item: ~6 instructions, ~48 cycles at 1 slot after the
   stop bit's read, while uart.ml's contract lets the next start bit
   fall 8 cycles after it. The port, the cond logic and the interpreter
   are right; the ok path keeps the armed item (it re-arms on the stop
   bit's read in the port) and was never late. Fix: a character receive
   armed by its machine (r3-a) keeps its item on the `~else_` path too
   (no PABORT, no new item: the receiver is 28 words, was 31). The
   compiler's timing check does not see it: an `~else_` block is a cut
   (`last_line <- None`), so the junction after it is not checked (an
   open gap, for an else block that does not keep its item).
   Regression: dsl/interp/test `uart_after_framing` (e2e: FAIL before,
   `want 5a, got cb`; PASS after). Repros, both PASS now:
   ```
   repro.exe uart receiver receive_bytes baud_divisor=16 -- \
     0:8:0 0:25:1 0:88:0 0:120:1 0:136:0 0:153:1 0:168:0 0:185:1 0:193:0 \
     0:257:1 0:274:0 0:306:1 0:353:0 0:369:1 0:700:1   # was: want 102, got 101
   repro.exe uart receiver receive_bytes baud_divisor=16 -- \
     $(python3 verif/e2e_hw/mkw.py 0x00,ok,0 g12 0x55,ok,1 g100)
   ```
   (`verif/e2e_hw/mkw.py`: 8E1 waveform, p = 16, first start at cycle 10.)
2. **spi target timing** (docs/flow.md, known): the chip needs >= ~16
   cycles from CS fall to the first SCK rise (the interpreter 6), and it
   releases MISO ~11 cycles after CS rises later than the interpreter
   (the trailing release, item a). e2e's spi_write fails in this tree
   (`want 1234, got 12d1`). Seen in the variant-A smoke runs (the _r12
   and write scenarios failed there); under variant C the random smoke
   never completes a write or a release window and the bounds (139/140)
   end before one, so neither is confirmed or refuted for C.

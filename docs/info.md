<!---
This file is used to generate your project datasheet. The sections marked
"generated" are rewritten from the code by hw/bin/gen.ml (make gen; make tt
PKG=X): edit the code, not them. Images: each < 512 kB, all < 1 MB.
-->

## How it works

js-asic is a protocol emulator. You describe a wire protocol (UART, SPI,
I2C, 1-Wire, CAN, DMX, WS2812, ...) in a small OCaml DSL. The compiler
(`jsc`) turns it into programs for this chip. The host loads them over SPI,
and the chip then plays the protocol on its pins in real time.

The chip is a **barrel processor**. Several hardware threads share one
4-stage pipeline. A slot table of 8 entries says which thread issues in
each cycle, so each thread gets a fixed share of the cycles and its timing
is known at compile time. The ISA (ISA A, `hw/src/bisa.ml`) has 32-bit
words: ALU, loads/stores to a data SRAM, CRC, timers and waits, FIFO channel
ops, and **port ops**. A port is a small timed shift engine (`hw/src/tport.ml`).
It shifts bits out or samples them in at a programmed bit period, a clock
edge or a timestamp, so one instruction can move a whole frame while the
thread does other work. A condition unit (`hw/src/cond.ml`) watches pins and
ports and wakes threads on events. Eight FIFO channels (rings in the data
SRAM) carry data between the threads and the host.

<!-- generated:package -->
This chip is package **default**: 8 threads, 20 ports (port p on pin p), ~on 4, cond stamps 4 filters 4, data SRAM 2P.
<!-- /generated -->

In a pin mux package, any port can sit on any of the 20 protocol pins:
`uio[0..7]` (in/out), `uo[0..6]` (out) and `ui[0..4]` (in). The image says
which port goes on which pin, so the pins in the table below are generic.
The pins a protocol uses are the ones its board description names.

Program memory is an IHP SRAM macro (1024 x 32). Data memory is a second
macro (1024 x 16). In the 1P packages, the host shares the single data
port with the threads, using cycles no thread needs.

Source: Hardcaml in `hw/src` (`bchip.ml` is the top). `src/` is generated
(`make gen`). The architecture and verification are described in
`docs/barrel-rtl.md`, `docs/flow.md` and `docs/verification.md`.

### Pins

<!-- generated:pins -->
| pin | use |
| --- | --- |
| `ui[0]` | port 15 (in) |
| `ui[1]` | port 16 (in) |
| `ui[2]` | port 17 (in) |
| `ui[3]` | port 18 (in) |
| `ui[4]` | port 19 (in) |
| `ui[5]` | SPI SCLK |
| `ui[6]` | SPI MOSI |
| `ui[7]` | SPI CS_N |
| `uo[0]` | port 8 (out) |
| `uo[1]` | port 9 (out) |
| `uo[2]` | port 10 (out) |
| `uo[3]` | port 11 (out) |
| `uo[4]` | port 12 (out) |
| `uo[5]` | port 13 (out) |
| `uo[6]` | port 14 (out) |
| `uo[7]` | SPI MISO |
| `uio[0]` | port 0 (in/out, qspi lead) |
| `uio[1]` | port 1 (in/out) |
| `uio[2]` | port 2 (in/out) |
| `uio[3]` | port 3 (in/out) |
| `uio[4]` | port 4 (in/out) |
| `uio[5]` | port 5 (in/out) |
| `uio[6]` | port 6 (in/out) |
| `uio[7]` | port 7 (in/out) |
<!-- /generated -->

After reset, no `uio` pin is driven and every `uo` protocol pin is low.

### Host protocol

The host is an SPI controller on `ui[5]` SCLK, `ui[6]` MOSI, `ui[7]` CS_N and
`uo[7]` MISO. It uses mode 0 (MOSI changes while SCLK is low, MISO is
sampled on the rising edge), MSB first, SCLK at most clk/4 (15 MHz at
60 MHz). The protocol is defined in `hw/src/bhost.ml`, and the SPI slave in
`hw/src/host_spi.ml`.

A frame is CS_N low, then `cmd, addr_hi, addr_lo`, then data, then CS_N
high. `cmd` 0x00 writes the bytes that follow to `addr`, `addr+1`, and so on.
`cmd` 0x80 reads: send one dummy byte, then one byte per address. Set bit 6
of `cmd` to keep the address fixed. Keep CS_N high for at least 2 clocks
between frames.

Gap between bytes:
<!-- generated:gap -->
none: back to back
<!-- /generated -->

The chip ID:
<!-- generated:id -->
`00 0C 06 04 04` (package 0, host protocol 12, ISA 6, port 4, condition unit 4)
<!-- /generated -->

Register map:

<!-- generated:regs -->
| address | bytes | what |
| --- | --- | --- |
| 0x0000 + 4a | 4, little endian | program word a (the 4th byte commits) |
| 0x2000 + 2w | 2, little endian | data word w (params, results, vars, tables; the high byte writes) |
| 0x3000 | 4 | the staged slot table: entry = 8 + thread, two a byte, low nibble first |
| 0x3004 | 1 | write 1: the staged table applies at the next slot-0 cycle (go) |
| 0x3010 + 4t | 2 | write: thread t runs from PC; read: status (bit 0 running, 1 done, 2 failed) and FAIL code |
| 0x3012 + 4t | 1 | write 0: stop thread t |
| 0x3040 + t | 1 | thread t's data page (LD/ST base 16 x page) |
| 0x3050 + 4k | 4 | CRC table entry k |
| 0x3100 + 8c | 3 / 2 | channel c's ring: base (2), k (1: 2^k words; base a multiple of it) (write); count at +4 (read) |
| 0x3210 + k | 1 | clock net k's source port |
| 0x3220 + p | 1 | pin p's driver |
| 0x3280 + 8k + 2f | 2 | condition entry k, field f (src, lut, ctl, thr) |
| 0x32C0 | 2 | write 0xFFFF: clear every condition's fired bit and count (go) |
| 0x32E0 | 5 | the chip ID (read only) |
| 0x4000 + 0x100 c | 2 a word | channel c's data window: push (write, the high byte pushes) or pop (read, the odd byte pops) |
<!-- /generated -->

To load and run an image (a `.img` file from `jsc -target barrel-a -emit DIR`;
the format is in `hw/src/bhost.ml`, section 1), follow `Bhost.bringup`:

1. Read the chip ID. Stop if it is not the image's `id` record.
2. Load it: the program words, the data words, the channel rings, the CRC
   table, the thread pages, the condition entries, the clock nets, the pin
   drivers and (in a mux package) the pin mux.
3. Boot: if the image has a `boot` PC, run thread 0 alone from it (start
   it, set the slot table to all thread 0, go). Poll its status until it
   reads done, then apply an empty table, then start and stop thread 0.
   This sets every port's idle level.
4. Write the parameters, push any FIFO data, and start each thread at its
   transaction's entry PC.
5. First starts: for each started thread with a `first` record, run its
   pre-run alone (if it has one), then restart it at `ready_pc`.
6. Go: write 0xFFFF to 0x32C0, write the image's slot table to 0x3000, and
   write 1 to 0x3004. Every thread starts in the same cycle.

After go, the host talks to the running threads. It writes and reads
parameters and results in the data SRAM, pushes to and pops from the FIFO
channels (check the count first), and starts, stops and polls threads.
Loading a new image is the same sequence. Stop the threads first, or pulse
`rst_n`.

## How to test

`test/test.py` (cocotb, RTL and gate level) runs this sequence on a demo
board. Its script `test/tt.txt` is generated from the same code
(`e2e/tt/tt_script.ml`). The demo board is:

| device | pins | what the test checks |
| --- | --- | --- |
| UART transmitter (8E1) | `uo[0]` TX | the host pushes 4 bytes; they appear on TX at 32 cycles a bit |
| UART receiver (8E1) | `ui[0]` RX | 3 bytes sent on RX reach the host's FIFO |
| SPI target (mode 0) | `ui[1]` SCK, `ui[2]` MOSI, `ui[3]` CS_N, `uio[0]` MISO | a register write reaches the host; a read returns bytes the host pushed; MISO is released after CS_N rises |

Run it with `make tt PKG=<package>`, or with `cd test && make` (RTL) and
`make GATES=yes` (gate level, using `test/gate_level_netlist.v`). The
test needs `PDK_ROOT` set, for the IHP SRAM and cell models.

On the demo board, a Raspberry Pi Pico (or the TT commander) acts as the
host on `ui[5..7]` and `uo[7]`. Load an image as above, then connect the
protocol pins to the device under test. For the demo UART, wire a USB-UART
adapter's RX to `uo[0]` and TX to `ui[0]` at 60 MHz / 32 = 1.875 Mbaud,
8E1, or pick another `baud_divisor`.

## External hardware

The protocol pins connect to whatever device you are emulating or talking
to. Use PMODs, a breadboard or the TT demo board's headers. The pins are
TT demo board's IO voltage (see its documentation).

- Open-drain buses (I2C, 1-Wire, SMBus) need external pull-ups, e.g. 4.7 kΩ
  to 3.3 V, on the `uio` pins they use. The chip only pulls them low.
- Differential or higher-voltage buses (CAN, RS-485, LIN, DMX) need a
  transceiver chip between the pin and the bus.
- The host SPI needs a microcontroller or the TT demo board's RP2040.

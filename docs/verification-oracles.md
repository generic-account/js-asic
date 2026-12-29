# Independent protocol oracles

Our protocols (dsl/examples, dsl/fanout) are checked against code that
other people wrote, not against our own interpreter:

- **sigrok decoders** (libsigrokdecode, pure Python) decode what our chips
  put on the wire; the result is compared with what the host asked for.
- **cocotbext models** (uart, spi, i2c) and **scapy** drive our receivers
  in a cocotb + Icarus cosimulation (the reverse direction); the host must
  pop exactly what the model sent.

Both run on two targets: **interp**, the reference interpreter, and
**rtl**, the barrel chip's RTL (hw/src/bchip.ml in Cyclesim, loaded over
its SPI host with each program's image, as the e2e does), so the chip
itself is checked against the standards and not only against the
interpreter.

Messages and timing are random within what each standard allows: baud
error, stop bits and parity/framing faults (UART), clock jitter (SPI,
Ethernet), clock stretching (I2C), +-100 ppm clock error (Ethernet), fault
injection in the peer models (Modbus, MDIO, 1-Wire, ...). Beyond that,
`sweep.py` pushes each receiver past the standard's tolerance to find
where it breaks, and `test_mutants.py` breaks passing waveforms to show
the checks notice.

Everything lives in `verif/oracle/`; the fixes it led to are listed under
"Bugs found".

## Running

    make oracles                     # build, shim self-test, checks on both targets, mutants, sweeps
    make oracles ORACLE_TARGETS=interp ORACLE_ARGS="--n 10 --only uart,spi --kind gen"

`run.py` options: `--target interp,rtl`, `--n N` cases per randomised
check (default: each check's own; on the RTL a fifth, `--rtl-div`),
`--seed`, `--only` (protocol substrings), `--kind board,gen,reverse`,
`--jobs`, `--out` (default verif/oracle/out), `--no-capture` (reuse the
board-test traces), `--merge` (keep the rows of checks not run). It
writes `out/results.json` and `out/results.md`, prints the table, and
exits 1 if any mismatch is unclassified, or (interpreter) a check could
not run. `report.py OUT..` prints this document's tables from the
outputs. `ORACLE_DUNE_BUILD=dir` takes the executables from another dune
build dir (`dune build --build-dir`), to try a change while a run goes on.

Needs: the verifvenv (`~/build-cache/verifvenv`: cocotb 2.1,
cocotbext-uart/-spi/-i2c, scapy), the sigrok decoders
(`~/build-cache/libsigrokdecode/decoders`), Icarus from
`~/.local/opt/oss-cad-suite`, the js-asic opam switch. Time: the
interpreter's full run is ~1 h of one core per check family (the cocotb
reverse checks are the slow ones, ~100 us a cycle); the RTL's is far
slower (Cyclesim of the whole chip, ~10-20k cycles/s).

## How it works

**Build** (dune). `verif/oracle/bin` (oracle_main.exe, interpreter) and
`verif/oracle/bin_rtl` (the same sources, RTL) copy the protocols of
dsl/examples and dsl/fanout, the board tests of dsl/interp/test (the
same files, unchanged: they `open Dut`, and each bin's `dut.ml` binds
`Interp` and `Vcd` to its tap; `T_basic.tests` is the list), and
`ocaml/*.ml`; each is compiled with `-open` of its tap, whose `Interp`
replaces the interpreter's:

- `tap/interp.ml`: the interpreter, with every host operation (params,
  starts, pushes, pops, reads) and each chip's per-pin wire logged.
- `rtltap/interp.ml`: each chip is e2e's pair (e2e/interp.ml: the
  interpreter and its RTL chip), but **closed loop**: the chip's drive on
  the bench's nets is the RTL's (its pins after each clock edge), so the
  peers, themselves RTL chips or a test's outside drivers, answer what
  the RTL does, and the decoders read the RTL's waveform. (e2e is open
  loop: there the interpreter drives the bench and the RTL's pins are
  only compared.) The host calls go to both; the test's flow follows the
  interpreter's answers, and the trace's pops, reads and final statuses
  are the RTL's own (its SPI host's). The RTL host's pushes arrive some
  hundred cycles after the interpreter's (SPI at 15 MHz), so after the
  test each bench runs on until the RTL hosts are idle and the nets quiet.
  A chip whose image does not build stays the interpreter's; the trace
  says which (`"rtl"` per chip, note `rtl_missing`), and a case with no
  chip on the RTL is "not run".

**Traces** (`ocaml/tap.ml`, `otrace.py`). After each board test or
randomised case, each bench is written as JSON
(`js-asic-oracle-trace/1`): every net's initial level and edges in 60 MHz
cycles, the host's operations (start/stop/write/read/push/pop with cycle
and value), the run status and notes the scenario adds. Chips the test
steps outside a bench appear as one more bench with `"lone": true`. The
adapter is deliberately small (one writer, one loader) so it can be
switched to the shared trace format when that lands.

**`oracle_main.exe`**: `capture DIR [TEST..]` runs the board tests and
writes their traces; `gen DIR SCEN N SEED` runs a randomised scenario
(`ocaml/scen_*.ml`, self-registering; `scens.ml`, generated, links them);
`serve PROGRAM` is a line protocol that steps a chip N cycles at a time
for the cosimulation and the sweeps (`final INST FIFO`: everything the
chip's own receiver delivered, on the RTL its RTL's; `status_now`,
`final_read`: the RTL's status and register over its host; `onrtl`);
`gencase DIR SCEN K SEED`: case K of `gen` alone, for `traces.sh`
(the OCaml half of a run, one process a case, e.g. on a burst worker;
then `run.py --no-gen --no-capture`); `list`.

**The srd shim** (`srd_shim.py`) runs unmodified sigrok decoders without
libsigrokdecode: it installs itself as the `sigrokdecode` module and
implements `wait()` with libsigrokdecode's semantics (from instance.c
`find_match`). A dict ANDs its terms and a list ORs its conditions.
Matching starts at the current sample, and an edge cannot match there. A
`skip` counts only the samples where the terms before it match. Unused
optional channels read 0xff, and EOFError is raised at the end. To be
fast, it evaluates only candidate samples (around changes and skip
targets). A literal transcription (`wait_reference`) is the fallback for
skip-with-terms. Stacked decoders (modbus, dmx512 and lin on uart,
usb_packet on usb_signalling, onewire_network on onewire_link) get the
lower decoder's OUTPUT_PYTHON. `test_shim.py` checks the fast wait
against the reference on 300 random condition lists and five real
decoders on random traces.

**Checks** (`checks/*.py`): each registers a protocol, an oracle, a kind
(board test, gen = randomised scenario, reverse = cosimulation), and
`known` patterns that classify mismatches by cause: *our bug*, *oracle
limitation*, *DSL semantics* (the DSL can't express what the standard
needs), *test model* (a bug in a test's peer model, not in the protocol).
Anything else is *unclassified* and fails the run. `known_rtl` adds
patterns on the RTL target only (cause *RTL known*: a failure the
compiler or the e2e already reports, e.g. its checker's "slots > 8").
On the RTL, what no pattern explains is *RTL known* if the chip flags
itself (a late port: `rtl_faults`), *open* if the run raised, else *RTL
divergence*: the chip disagrees with the standard on a check the
interpreter passes, a finding for the compiler. *open* also marks
interpreter mismatches not traced to a cause yet.

**Cosimulation** (`cosim.py`, `cosim/`). A Verilog top that is only named
wires, run by cocotb under Icarus; `Bridge` steps `oracle.exe serve` once
per 60 MHz cycle, passing the model's drive in and the chip's wire levels
out (in / out / open-drain pins). About 100 µs a cycle, so reverse cases
are short. `cosim/bin/vvp` wraps the suite's vvp with the suite's loader
and a preloaded system libexpat (the suite's own breaks libpython 3.12).

**Mutants** (`test_mutants.py`): takes passing traces (gen and board
checks) and breaks the waveform inside the traffic, then reruns the
check: it must now fail. `drop` removes one pulse (an edge and the next)
of the busiest net; `flip` inverts one bit time. On a clocked bus (the
busiest net a clock) both act where the data line changes with the clock
running, and `flip` inverts the data line for one clock period: the
clock may idle between transfers (SD, MDIO), where a change means
nothing. Elsewhere `flip` inverts the busiest net for its bit time (the
median edge gap) from one of its changes; on a carrier (IR) it holds the
line idle for an envelope bit instead, since an inverted carrier is
still a carrier. The gate: a gen check
must catch at least half its mutants. Board tests are reported only:
their busiest net may be one the check does not decode.

**Tolerance sweeps** (`sweep.py`): for receivers, waveforms built in
Python from the standards (not from our DSL), in picoseconds, sampled at
60 MHz as the chip's input sees them, driven through `serve` a run of
equal cycles at a time (no cocotb, so fast enough on the RTL). Per
impairment, values in increasing difficulty; N random cases each; the
limit is the last value where all pass. On the RTL the receiver's words
are its own host's pops.

## GPL boundary

libsigrokdecode and its decoders are GPL-3.0. They are used only as an
external test tool. They are read at run time from
`~/build-cache/libsigrokdecode/decoders` (put on `sys.path` by the shim)
and are never copied into this repository, linked into anything we build,
or shipped. The shim is our own code: it reimplements the decoder API
from libsigrokdecode's documented semantics, and it contains no decoder
code. cocotb, cocotbext-* and scapy (BSD/MIT/GPL-2.0 for scapy) are also
used only as test-time tools from the venv. Nothing in the chip, the DSL
or the compiler depends on any of them.

## Results

Run of 2026-12-29 on r4-oracles, from these outputs: the interpreter's
board and gen checks (gen traces from `traces.sh` on a burst worker), the
reverse checks, the RTL's board and gen checks (traces on two burst
workers, a fifth of each check's cases), the RTL reverse checks (3 cases
each), the sweeps, and the interpreter's mutants. Regenerate the tables
with `report.py OUT..`.

In summary:

- **The interpreter.** Every check passes or has a classified cause, and
  every reverse check passes. These are the reverse checks:

  | check | pass |
  |---|---|
  | ethernet | 20/20 |
  | SpiMaster | 40/40 |
  | SpiMaster, jittered clock | 40/40 |
  | I2cMemory | 30/30 |
  | I2cMaster | 30/30 |
  | UartSink | 20/20 |
  | UartSource | 40/40 |

  These are the failing rows and their causes:

  | protocol | failing check | cause |
  |---|---|---|
  | can_fd | all | DSL semantics: the CRC field |
  | mdio | absent PHY; fault cases | DSL semantics, oracle limitation |
  | can | 6 of 60 gen cases | oracle limitation: sigrok misframes after a remote frame with DLC > 0 |
  | i2s, uart | one board test each | test model |
  | wiegand | one board test | oracle limitation |
  | ps2 | 4 of 30 gen cases | open: an outside inhibit |
  | ws2812 | 13 of 100 gen cases | our bug: bug 6, open |

- **The RTL.** See Limitations for where it runs and how it fares.
- **Sweeps.** The interpreter meets the standard on these: UART rate (4 %)
  and jitter (±24 %); 10BASE-T clock error (10000 ppm against 200 ppm);
  DMX512 rate (5 %), MAB (8 µs) and BREAK (88 µs); SPI period (6 cycles
  against the declared 10). It falls short on two:
  - 10BASE-T jitter: ±8 ns on the interpreter and ±10 ns on the RTL,
    against the standard's ±13.5 ns;
  - I2C spike suppression: none, against 50 ns.

  The RTL's SPI target needs 30 cycles (bug 8). Its I2C is the known bug 9.
  Its DMX512 receiver does not build.
- **Mutants.** Every gen check catches at least half its mutants, but one
  pair is reported and not gated: spi_targets' flips. In about half its
  transfers the flipped MOSI bits are ones the target ignores. Board tests
  are weaker where the mutated net is one the check does not decode.

### Checks

| protocol | target | kind | oracle | direction | cases | pass | fail | not run | mismatch causes |
|---|---|---|---|---|---|---|---|---|---|
| can | interp | board | sigrok can | board tests: bus vs hosts | 3 | 3 | 0 | 0 | - |
| can | interp | gen | sigrok can | our TX/RX -> decoder | 60 | 54 | 6 | 0 | oracle limitation 14 |
| can | rtl | board | sigrok can | board tests: bus vs hosts | 3 | 0 | 0 | 3 | - |
| can | rtl | gen | sigrok can | our TX/RX -> decoder | 12 | 0 | 0 | 12 | - |
| can_fd | interp | board | sigrok can (FD) | board tests: bus vs hosts | 2 | 0 | 2 | 0 | DSL semantics 3 |
| can_fd | interp | gen | sigrok can (FD) | our TX/RX -> decoder | 30 | 0 | 30 | 0 | DSL semantics 66 |
| can_fd | rtl | board | sigrok can (FD) | board tests: bus vs hosts | 2 | 0 | 2 | 0 | RTL divergence 5, RTL known 10 |
| can_fd | rtl | gen | sigrok can (FD) | our TX/RX -> decoder | 6 | 0 | 6 | 0 | RTL divergence 20, RTL known 23 |
| cec | interp | board | sigrok cec | board test: wire vs host | 1 | 1 | 0 | 0 | - |
| cec | interp | gen | sigrok cec | our TX/RX (2 chips) -> decoder | 12 | 12 | 0 | 0 | - |
| cec | rtl | board | sigrok cec | board test: wire vs host | 1 | 0 | 1 | 0 | open 1 |
| cec | rtl | gen | sigrok cec | our TX/RX (2 chips) -> decoder | 2 | 0 | 2 | 0 | RTL divergence 3 |
| dali | interp | board | sigrok dali | board test: wire vs host | 2 | 2 | 0 | 0 | - |
| dali | interp | gen | sigrok dali | our TX/RX + gear model -> decoder | 20 | 20 | 0 | 0 | - |
| dali | rtl | board | sigrok dali | board test: wire vs host | 2 | 0 | 0 | 2 | - |
| dali | rtl | gen | sigrok dali | our TX/RX + gear model -> decoder | 4 | 0 | 0 | 4 | - |
| dmx512 | interp | board | sigrok dmx512 | board test: loopback, wire vs hosts | 1 | 1 | 0 | 0 | - |
| dmx512 | interp | gen | sigrok dmx512 | our TX -> decoder and our RX | 40 | 40 | 0 | 0 | - |
| dmx512 | rtl | board | sigrok dmx512 | board test: loopback, wire vs hosts | 1 | 0 | 0 | 1 | - |
| dmx512 | rtl | gen | sigrok dmx512 | our TX -> decoder and our RX | 8 | 0 | 0 | 8 | - |
| ethernet | interp | board | Manchester decode (802.3 7.3.1.1) + zlib CRC-32 + scapy Ether | board test: A's td vs hosts | 1 | 1 | 0 | 0 | - |
| ethernet | interp | gen | Manchester decode (802.3 7.3.1.1) + zlib CRC-32 + scapy Ether | our TX -> decoder, our RX | 30 | 30 | 0 | 0 | - |
| ethernet | interp | reverse | scapy Ether frames, Manchester-encoded in test | model TX -> our RX | 20 | 20 | 0 | 0 | - |
| ethernet | rtl | board | Manchester decode (802.3 7.3.1.1) + zlib CRC-32 + scapy Ether | board test: A's td vs hosts | 1 | 0 | 0 | 1 | - |
| ethernet | rtl | gen | Manchester decode (802.3 7.3.1.1) + zlib CRC-32 + scapy Ether | our TX -> decoder, our RX | 6 | 0 | 0 | 6 | - |
| ethernet | rtl | reverse | scapy Ether frames, Manchester-encoded in test | model TX -> our RX | 3 | 3 | 0 | 0 | - |
| i2c | interp | board | sigrok i2c | board tests: bus vs host | 2 | 2 | 0 | 0 | - |
| i2c | interp | gen | sigrok i2c | our controller+target -> decoder | 150 | 150 | 0 | 0 | - |
| i2c | interp | reverse | cocotbext-i2c I2cMaster | model controller -> our target | 30 | 30 | 0 | 0 | - |
| i2c | interp | reverse | cocotbext-i2c I2cMemory | our controller -> model target | 30 | 30 | 0 | 0 | - |
| i2c | rtl | board | sigrok i2c | board tests: bus vs host | 2 | 0 | 2 | 0 | RTL known 3 |
| i2c | rtl | gen | sigrok i2c | our controller+target -> decoder | 30 | 0 | 30 | 0 | RTL known 88 |
| i2c | rtl | reverse | cocotbext-i2c I2cMaster | model controller -> our target | 1 | 0 | 0 | 1 | - |
| i2c | rtl | reverse | cocotbext-i2c I2cMemory | our controller -> model target | 3 | 0 | 3 | 0 | RTL known 3 |
| i2s | interp | board | sigrok i2s | board tests: wire vs host | 2 | 1 | 1 | 0 | test model 2 |
| i2s | interp | gen | sigrok i2s | codec model <-> our RX/TX | 60 | 60 | 0 | 0 | - |
| i2s | interp | gen | sigrok i2s | our clocks, TX looped to RX | 60 | 60 | 0 | 0 | - |
| i2s | rtl | board | sigrok i2s | board tests: wire vs host | 2 | 0 | 1 | 1 | RTL divergence 14, test model 2 |
| i2s | rtl | gen | sigrok i2s | codec model <-> our RX/TX | 12 | 0 | 12 | 0 | RTL divergence 192 |
| i2s | rtl | gen | sigrok i2s | our clocks, TX looped to RX | 12 | 0 | 0 | 12 | - |
| ir_nec | interp | board | sigrok ir_nec (carrier detect on) | board test: error agreement | 1 | 1 | 0 | 0 | - |
| ir_nec | interp | board | sigrok ir_nec (carrier detect on) | board test: wire vs host | 1 | 1 | 0 | 0 | - |
| ir_nec | interp | gen | sigrok ir_nec (carrier detect on) | our TX -> demod model -> our RX; decoder on the LED pin | 20 | 20 | 0 | 0 | - |
| ir_nec | rtl | board | sigrok ir_nec (carrier detect on) | board test: error agreement | 1 | 0 | 1 | 0 | RTL divergence 1 |
| ir_nec | rtl | board | sigrok ir_nec (carrier detect on) | board test: wire vs host | 1 | 0 | 1 | 0 | RTL divergence 2 |
| ir_nec | rtl | gen | sigrok ir_nec (carrier detect on) | our TX -> demod model -> our RX; decoder on the LED pin | 4 | 0 | 4 | 0 | RTL divergence 6 |
| jtag | interp | board | sigrok jtag | board tests: wire vs host | 2 | 2 | 0 | 0 | - |
| jtag | interp | gen | sigrok jtag | our host <-> TAP model, decoded | 150 | 150 | 0 | 0 | - |
| jtag | rtl | board | sigrok jtag | board tests: wire vs host | 2 | 0 | 2 | 0 | RTL divergence 8 |
| jtag | rtl | gen | sigrok jtag | our host <-> TAP model, decoded | 30 | 0 | 30 | 0 | RTL divergence 210 |
| lin | interp | board | sigrok lin (on uart) | board test: bus + both hosts | 1 | 1 | 0 | 0 | - |
| lin | interp | gen | sigrok lin (on uart) | our commander/responder -> decoder | 40 | 40 | 0 | 0 | - |
| lin | rtl | board | sigrok lin (on uart) | board test: bus + both hosts | 1 | 0 | 0 | 1 | - |
| lin | rtl | gen | sigrok lin (on uart) | our commander/responder -> decoder | 8 | 0 | 0 | 8 | - |
| mdio | interp | board | sigrok mdio | board tests: wire vs host | 1 | 0 | 1 | 0 | DSL semantics 2 |
| mdio | interp | gen | sigrok mdio | our controller <-> PHY model, decoded | 150 | 150 | 0 | 0 | - |
| mdio | interp | gen | sigrok mdio | our controller <-> PHY model, decoded (faults) | 100 | 37 | 63 | 0 | DSL semantics 53, oracle limitation 116, test model 1 |
| mdio | rtl | board | sigrok mdio | board tests: wire vs host | 1 | 0 | 0 | 1 | - |
| mdio | rtl | gen | sigrok mdio | our controller <-> PHY model, decoded | 30 | 0 | 0 | 30 | - |
| mdio | rtl | gen | sigrok mdio | our controller <-> PHY model, decoded (faults) | 20 | 0 | 0 | 20 | - |
| modbus | interp | board | sigrok uart + modbus | board tests: our request on tx | 3 | 3 | 0 | 0 | - |
| modbus | interp | gen | sigrok uart + modbus | our master <-> slave model (faults), decoded | 60 | 60 | 0 | 0 | - |
| modbus | rtl | board | sigrok uart + modbus | board tests: our request on tx | 3 | 0 | 3 | 0 | RTL divergence 13 |
| modbus | rtl | gen | sigrok uart + modbus | our master <-> slave model (faults), decoded | 12 | 0 | 12 | 0 | RTL divergence 17 |
| onewire | interp | board | sigrok onewire_link+onewire_network | board tests: bus vs host | 4 | 4 | 0 | 0 | - |
| onewire | interp | gen | sigrok onewire_link+onewire_network | our master + device models -> decoder | 100 | 100 | 0 | 0 | - |
| onewire | interp | gen | sigrok onewire_link+onewire_network | our master + device models -> decoder | 40 | 40 | 0 | 0 | - |
| onewire | rtl | board | sigrok onewire_link+onewire_network | board tests: bus vs host | 4 | 2 | 2 | 0 | RTL divergence 4 |
| onewire | rtl | gen | sigrok onewire_link+onewire_network | our master + device models -> decoder | 8 | 0 | 8 | 0 | RTL divergence 24 |
| onewire | rtl | gen | sigrok onewire_link+onewire_network | our master + device models -> decoder | 20 | 14 | 6 | 0 | RTL divergence 11 |
| ps2 | interp | board | sigrok ps2 | board tests: bus vs host | 3 | 3 | 0 | 0 | - |
| ps2 | interp | gen | sigrok ps2 | our keyboard + PC model -> decoder | 30 | 26 | 4 | 0 | open 6 |
| ps2 | rtl | board | sigrok ps2 | board tests: bus vs host | 3 | 1 | 2 | 0 | RTL divergence 1, open 1 |
| ps2 | rtl | gen | sigrok ps2 | our keyboard + PC model -> decoder | 6 | 1 | 5 | 0 | RTL divergence 2, open 7 |
| qspi | interp | board | sigrok spi (1-bit phases; a decoder a lane for quad data) | board tests: wire vs host | 2 | 2 | 0 | 0 | - |
| qspi | interp | gen | sigrok spi (1-bit phases; a decoder a lane for quad data) | our ctl <-> flash model | 150 | 150 | 0 | 0 | - |
| qspi | rtl | board | sigrok spi (1-bit phases; a decoder a lane for quad data) | board tests: wire vs host | 2 | 1 | 1 | 0 | open 1 |
| qspi | rtl | gen | sigrok spi (1-bit phases; a decoder a lane for quad data) | our ctl <-> flash model | 30 | 0 | 30 | 0 | RTL divergence 261 |
| sd | interp | board | sigrok sdcard_sd (CMD line) | board tests: wire vs host | 2 | 2 | 0 | 0 | - |
| sd | interp | gen | sigrok sdcard_sd (CMD line) | our host <-> card model | 40 | 40 | 0 | 0 | - |
| sd | rtl | board | sigrok sdcard_sd (CMD line) | board tests: wire vs host | 2 | 0 | 0 | 2 | - |
| sd | rtl | gen | sigrok sdcard_sd (CMD line) | our host <-> card model | 8 | 0 | 0 | 8 | - |
| spi | interp | board | sigrok spi | board tests: wire vs host | 5 | 5 | 0 | 0 | - |
| spi | interp | gen | sigrok spi | mode 1 target -> ctl | 60 | 60 | 0 | 0 | - |
| spi | interp | gen | sigrok spi | model ctl -> our 2 targets | 150 | 150 | 0 | 0 | - |
| spi | interp | gen | sigrok spi | our ctl <-> our target | 100 | 100 | 0 | 0 | - |
| spi | interp | gen | sigrok spi (one decoder a lane) | 2-lane TX -> RX | 60 | 60 | 0 | 0 | - |
| spi | interp | reverse | cocotbext-spi SpiMaster | model ctl -> our target | 40 | 40 | 0 | 0 | - |
| spi | interp | reverse | cocotbext-spi SpiMaster + jittered clock | model ctl -> our target | 40 | 40 | 0 | 0 | - |
| spi | rtl | board | sigrok spi | board tests: wire vs host | 5 | 1 | 3 | 1 | RTL known 6 |
| spi | rtl | gen | sigrok spi | mode 1 target -> ctl | 12 | 12 | 0 | 0 | - |
| spi | rtl | gen | sigrok spi | model ctl -> our 2 targets | 30 | 9 | 21 | 0 | RTL known 141 |
| spi | rtl | gen | sigrok spi | our ctl <-> our target | 20 | 0 | 20 | 0 | RTL known 27 |
| spi | rtl | gen | sigrok spi (one decoder a lane) | 2-lane TX -> RX | 12 | 0 | 0 | 12 | - |
| spi | rtl | reverse | cocotbext-spi SpiMaster | model ctl -> our target | 3 | 3 | 0 | 0 | - |
| spi | rtl | reverse | cocotbext-spi SpiMaster + jittered clock | model ctl -> our target | 3 | 3 | 0 | 0 | - |
| swd | interp | board | sigrok swd | board tests: wire vs host | 1 | 1 | 0 | 0 | - |
| swd | interp | gen | sigrok swd | our host <-> target model, decoded | 150 | 150 | 0 | 0 | - |
| swd | rtl | board | sigrok swd | board tests: wire vs host | 1 | 0 | 0 | 1 | - |
| swd | rtl | gen | sigrok swd | our host <-> target model, decoded | 30 | 0 | 0 | 30 | - |
| uart | interp | board | sigrok uart | board tests: wire vs host | 3 | 2 | 1 | 0 | test model 1 |
| uart | interp | gen | sigrok uart | our TX -> decoder | 200 | 200 | 0 | 0 | - |
| uart | interp | reverse | cocotbext-uart UartSink | our TX -> model RX | 20 | 20 | 0 | 0 | - |
| uart | interp | reverse | cocotbext-uart UartSource | model TX -> our RX | 40 | 40 | 0 | 0 | - |
| uart | rtl | board | sigrok uart | board tests: wire vs host | 3 | 2 | 1 | 0 | test model 1 |
| uart | rtl | gen | sigrok uart | our TX -> decoder | 40 | 40 | 0 | 0 | - |
| uart | rtl | reverse | cocotbext-uart UartSink | our TX -> model RX | 3 | 3 | 0 | 0 | - |
| uart | rtl | reverse | cocotbext-uart UartSource | model TX -> our RX | 3 | 3 | 0 | 0 | - |
| usb_ls | interp | board | sigrok usb_signalling + usb_packet | board test: bus vs hosts | 1 | 1 | 0 | 0 | - |
| usb_ls | interp | gen | sigrok usb_signalling + usb_packet | host model <-> our device, decoded | 40 | 40 | 0 | 0 | - |
| usb_ls | rtl | board | sigrok usb_signalling + usb_packet | board test: bus vs hosts | 1 | 0 | 0 | 1 | - |
| usb_ls | rtl | gen | sigrok usb_signalling + usb_packet | host model <-> our device, decoded | 8 | 0 | 0 | 8 | - |
| wiegand | interp | board | sigrok wiegand | reader model -> our RX; decoder on the same wires | 2 | 1 | 1 | 0 | oracle limitation 1 |
| wiegand | interp | gen | sigrok wiegand | reader model -> our RX; decoder on the same wires | 20 | 20 | 0 | 0 | - |
| wiegand | rtl | board | sigrok wiegand | reader model -> our RX; decoder on the same wires | 2 | 0 | 2 | 0 | RTL divergence 2 |
| wiegand | rtl | gen | sigrok wiegand | reader model -> our RX; decoder on the same wires | 4 | 0 | 4 | 0 | RTL divergence 4 |
| ws2812 | interp | board | sigrok rgb_led_ws281x | board test: wire vs host | 1 | 1 | 0 | 0 | - |
| ws2812 | interp | gen | sigrok rgb_led_ws281x | our TX -> decoder | 100 | 87 | 13 | 0 | our bug 13 |
| ws2812 | rtl | board | sigrok rgb_led_ws281x | board test: wire vs host | 1 | 1 | 0 | 0 | - |
| ws2812 | rtl | gen | sigrok rgb_led_ws281x | our TX -> decoder | 20 | 16 | 4 | 0 | our bug 4 |

### Tolerance sweeps

| protocol | target | impairment | values: pass/cases | limit (all pass) | the standard | meets |
|---|---|---|---|---|---|---|
| uart | interp | rate (%) | 0: 6/6, 1: 6/6, 2: 6/6, 3: 6/6, 3.5: 6/6, 4: 6/6, 4.5: 4/6, 5: 0/6, 6: 0/6 | 4 | no standard; a 16x-sampling 8E1 receiver takes about +-3.75 % (half a bit over 10.5 bits, less sampling) | yes |
| ethernet | interp | jitter (ns) | 0: 6/6, 2: 6/6, 4: 6/6, 6: 6/6, 8: 6/6, 10: 4/6, 12: 3/6, 14: 0/6, 16: 0/6 | 8 | 802.3 Clause 14 (10BASE-T): the receiver takes +-13.5 ns of edge jitter (as we read 14.3.1.3) | **no** |
| ethernet | interp | ppm (ppm) | 0: 6/6, 100: 6/6, 500: 6/6, 1000: 6/6, 3000: 6/6, 10000: 6/6 | 10000 | 802.3 14.3.1.2.1 / 7.3.1.2: +-0.01 % (100 ppm) per end, so 200 ppm between them | yes |
| dmx512 | interp | rate (%) | 0: 6/6, 1: 6/6, 2: 6/6, 3: 6/6, 4: 6/6, 5: 6/6 | 5 | E1.11 Table 6: a slot bit 4 us -0/+... transmitted 3.92..4.08 us (+-2 %) | yes |
| dmx512 | interp | break (us (smaller is harder)) | 176: 6/6, 100: 6/6, 88: 6/6, 80: 0/6 | 88 | E1.11 Table 6: receivers take BREAK >= 88 us | yes |
| spi | interp | period (cycles of SCK (smaller is harder)) | 40: 6/6, 20: 6/6, 14: 6/6, 12: 6/6, 10: 6/6, 8: 6/6, 6: 6/6 | 6 | the target's declared ~min_period (spi.ml: 10 cycles) | yes |
| i2c | interp | spike (ns) | 0: 6/6, 20: 0/6, 33: 0/6, 50: 0/6, 70: 0/6, 100: 0/6 | 0 | UM10204 Table 10: Fast-mode inputs suppress spikes up to 50 ns (t_SP); Standard-mode: none required | **no** |
| dmx512 | interp | mab (us (smaller is harder)) | 12: 6/6, 10: 6/6, 9: 6/6, 8.5: 6/6, 8.1: 6/6, 8: 6/6, 6: 0/6 | 8 | E1.11 Table 6: receivers take MAB >= 8 us | yes |
| uart | interp | jitter (% of a bit) | 0: 6/6, 10: 6/6, 20: 6/6, 24: 6/6, 30: 2/6, 40: 1/6 | 24 | no standard; a mid-bit sampler timed from the start edge takes up to +-25 % (two edges each off), less a sample | yes |
| dmx512 | rtl | break (us (smaller is harder)) | not on the RTL: image: receiver: not compiled (barrel: stable for 60000000 cycles: 59 held entries chained (at most 4095 x 256 cycles ea | None | E1.11 Table 6: receivers take BREAK >= 88 us | - |
| dmx512 | rtl | mab (us (smaller is harder)) | not on the RTL: image: receiver: not compiled (barrel: stable for 60000000 cycles: 59 held entries chained (at most 4095 x 256 cycles ea | None | E1.11 Table 6: receivers take MAB >= 8 us | - |
| dmx512 | rtl | rate (%) | not on the RTL: image: receiver: not compiled (barrel: stable for 60000000 cycles: 59 held entries chained (at most 4095 x 256 cycles ea | None | E1.11 Table 6: a slot bit 4 us -0/+... transmitted 3.92..4.08 us (+-2 %) | - |
| ethernet | rtl | jitter (ns) | 0: 4/4, 2: 4/4, 4: 4/4, 6: 4/4, 8: 4/4, 10: 4/4, 12: 3/4, 14: 0/4, 16: 0/4 | 10 | 802.3 Clause 14 (10BASE-T): the receiver takes +-13.5 ns of edge jitter (as we read 14.3.1.3) | **no** |
| ethernet | rtl | ppm (ppm) | 0: 4/4, 100: 4/4, 500: 4/4, 1000: 4/4, 3000: 4/4, 10000: 4/4 | 10000 | 802.3 14.3.1.2.1 / 7.3.1.2: +-0.01 % (100 ppm) per end, so 200 ppm between them | yes |
| i2c | rtl | spike (ns) | 0: 0/4, 20: 0/4, 33: 0/4, 50: 0/4, 70: 0/4, 100: 0/4 | None | UM10204 Table 10: Fast-mode inputs suppress spikes up to 50 ns (t_SP); Standard-mode: none required | **no** |
| uart | rtl | jitter (% of a bit) | 0: 4/4, 10: 4/4, 20: 4/4, 24: 4/4, 30: 2/4, 40: 0/4 | 24 | no standard; a mid-bit sampler timed from the start edge takes up to +-25 % (two edges each off), less a sample | yes |
| uart | rtl | rate (%) | 0: 4/4, 1: 4/4, 2: 4/4, 3: 4/4, 3.5: 4/4, 4: 4/4, 4.5: 0/4, 5: 2/4, 6: 0/4 | 4 | no standard; a 16x-sampling 8E1 receiver takes about +-3.75 % (half a bit over 10.5 bits, less sampling) | yes |
| spi | rtl | period (cycles of SCK (smaller is harder)) | 40: 2/2, 36: 2/2, 30: 2/2, 24: 0/2, 20: 0/2, 12: 0/2, 10: 0/2 | 30 | the target's declared ~min_period (spi.ml: 10 cycles) | **no** |

### Mutants (interpreter)

| protocol | target | check | mutation | mutants | caught |
|---|---|---|---|---|---|
| can | interp | board can,can_arbitration,probe_and_can | drop | 6 | 4 |
| can | interp | board can,can_arbitration,probe_and_can | flip | 6 | 4 |
| can | interp | gen can_classic | drop | 6 | 6 |
| can | interp | gen can_classic | flip | 6 | 6 |
| dmx512 | interp | board dmx512 | drop | 6 | 6 |
| dmx512 | interp | board dmx512 | flip | 6 | 6 |
| dmx512 | interp | gen dmx512 | drop | 6 | 6 |
| dmx512 | interp | gen dmx512 | flip | 6 | 6 |
| ethernet | interp | board ethernet | drop | 6 | 6 |
| ethernet | interp | board ethernet | flip | 6 | 6 |
| ethernet | interp | gen ethernet | drop | 6 | 6 |
| ethernet | interp | gen ethernet | flip | 6 | 6 |
| i2c | interp | board i2c,i2c_pair | drop | 6 | 6 |
| i2c | interp | board i2c,i2c_pair | flip | 6 | 6 |
| i2c | interp | gen i2c_read | drop | 6 | 6 |
| i2c | interp | gen i2c_read | flip | 6 | 6 |
| jtag | interp | board jtag,jtag_stuck | drop | 6 | 6 |
| jtag | interp | board jtag,jtag_stuck | flip | 6 | 6 |
| jtag | interp | gen jtag | drop | 6 | 6 |
| jtag | interp | gen jtag | flip | 6 | 5 |
| lin | interp | board lin | drop | 6 | 5 |
| lin | interp | board lin | flip | 6 | 6 |
| lin | interp | gen lin | drop | 6 | 5 |
| lin | interp | gen lin | flip | 6 | 6 |
| mdio | interp | gen mdio | drop | 6 | 6 |
| mdio | interp | gen mdio | flip | 6 | 5 |
| mdio | interp | gen mdio_faults | drop | 6 | 3 |
| mdio | interp | gen mdio_faults | flip | 6 | 5 |
| modbus | interp | board modbus,modbus_errors,modbus_start_bits | drop | 6 | 0 |
| modbus | interp | board modbus,modbus_errors,modbus_start_bits | flip | 6 | 0 |
| modbus | interp | gen modbus | drop | 6 | 6 |
| modbus | interp | gen modbus | flip | 6 | 5 |
| onewire | interp | board onewire,onewire_match,onewire_pullup,onewire_search | drop | 4 | 3 |
| onewire | interp | board onewire,onewire_match,onewire_pullup,onewire_search | flip | 4 | 3 |
| onewire | interp | gen onewire_cmd | drop | 6 | 6 |
| onewire | interp | gen onewire_cmd | flip | 6 | 6 |
| onewire | interp | gen onewire_search | drop | 6 | 6 |
| onewire | interp | gen onewire_search | flip | 6 | 4 |
| ps2 | interp | board ps2,ps2_bad_parity,ps2_inhibit | drop | 6 | 5 |
| ps2 | interp | board ps2,ps2_bad_parity,ps2_inhibit | flip | 6 | 2 |
| ps2 | interp | gen ps2_rand | drop | 6 | 6 |
| ps2 | interp | gen ps2_rand | flip | 6 | 5 |
| cec | interp | board cec | drop | 6 | 6 |
| cec | interp | board cec | flip | 6 | 6 |
| cec | interp | gen cec | drop | 6 | 6 |
| cec | interp | gen cec | flip | 6 | 6 |
| dali | interp | board dali,dali_collision | drop | 6 | 4 |
| dali | interp | board dali,dali_collision | flip | 6 | 3 |
| dali | interp | gen dali | drop | 6 | 5 |
| dali | interp | gen dali | flip | 6 | 6 |
| ir_nec | interp | board ir_nec | drop | 6 | 3 |
| ir_nec | interp | board ir_nec | flip | 6 | 4 |
| ir_nec | interp | gen ir_nec | drop | 6 | 5 |
| ir_nec | interp | gen ir_nec | flip | 6 | 3 |
| ir_nec | interp | board ir_nec_bad_inverse | drop | 6 | 1 |
| ir_nec | interp | board ir_nec_bad_inverse | flip | 6 | 2 |
| ws2812 | interp | board ws2812 | drop | 6 | 6 |
| ws2812 | interp | board ws2812 | flip | 6 | 3 |
| ws2812 | interp | gen ws2812 | drop | 6 | 6 |
| ws2812 | interp | gen ws2812 | flip | 6 | 3 |
| wiegand | interp | board wiegand_good,wiegand_errors | drop | 3 | 3 |
| wiegand | interp | board wiegand_good,wiegand_errors | flip | 3 | 1 |
| wiegand | interp | gen wiegand | drop | 6 | 6 |
| wiegand | interp | gen wiegand | flip | 6 | 3 |
| spi | interp | board spi_write,spi_read,spi_pair,spi_mode1,lanes | drop | 5 | 5 |
| spi | interp | board spi_write,spi_read,spi_pair,spi_mode1,lanes | flip | 5 | 5 |
| spi | interp | gen spi_targets | drop | 6 | 4 |
| spi | interp | gen spi_targets | flip | 6 | 2 |
| spi | interp | gen spi_controller | drop | 6 | 6 |
| spi | interp | gen spi_controller | flip | 6 | 6 |
| spi | interp | gen spi_mode1 | drop | 6 | 6 |
| spi | interp | gen spi_mode1 | flip | 6 | 6 |
| spi | interp | gen spi_lanes | drop | 6 | 6 |
| spi | interp | gen spi_lanes | flip | 6 | 6 |
| qspi | interp | board qspi,qspi_errors | drop | 6 | 5 |
| qspi | interp | board qspi,qspi_errors | flip | 6 | 4 |
| qspi | interp | gen qspi | drop | 6 | 6 |
| qspi | interp | gen qspi | flip | 6 | 6 |
| sd | interp | board sd,sd_errors | drop | 6 | 3 |
| sd | interp | board sd,sd_errors | flip | 6 | 4 |
| sd | interp | gen sd | drop | 6 | 5 |
| sd | interp | gen sd | flip | 6 | 3 |
| i2s | interp | board i2s_slave,i2s_master | drop | 3 | 3 |
| i2s | interp | board i2s_slave,i2s_master | flip | 3 | 3 |
| i2s | interp | gen i2s_slave | drop | 6 | 6 |
| i2s | interp | gen i2s_slave | flip | 6 | 6 |
| i2s | interp | gen i2s_master | drop | 6 | 6 |
| i2s | interp | gen i2s_master | flip | 6 | 6 |
| swd | interp | board probe_and_can | drop | 6 | 6 |
| swd | interp | board probe_and_can | flip | 6 | 6 |
| swd | interp | gen swd | drop | 6 | 5 |
| swd | interp | gen swd | flip | 6 | 5 |
| uart | interp | gen uart_tx | drop | 6 | 6 |
| uart | interp | gen uart_tx | flip | 6 | 6 |
| uart | interp | board uart,uart_duplex,uart_proxy | drop | 4 | 4 |
| uart | interp | board uart,uart_duplex,uart_proxy | flip | 4 | 4 |
| usb_ls | interp | board usb_ls | drop | 6 | 4 |
| usb_ls | interp | board usb_ls | flip | 6 | 3 |
| usb_ls | interp | gen usb_ls | drop | 6 | 4 |
| usb_ls | interp | gen usb_ls | flip | 6 | 4 |

## Bugs found

| # | where | found by | bug | status |
|---|---|---|---|---|
| 1 | `dsl/interp/interp.ml` (Manchester receive) | eth jitter sweep, reverse ethernet | The interpreter took the first edge at least `3p/4` cycles after the last mid-bit edge. At p = 6 that floors to 4 cycles (66.7 ns of 100 ns), so ±2 ns of edge jitter could make a bit-boundary edge read as a mid-bit edge. The RTL's port already used 5 (it takes the first edge *more than* `a = 3p/4` cycles after), so the interpreter and the chip disagreed. | fixed: `manchester_gap` = `(3p+3)/4` for receive lines with no explicit sample point. The jitter limit goes from < ±2 ns to ±8 ns; reverse ethernet at ±5 ns goes from failing to 20/20. The compiler is unchanged (comment block in `barrel_lower.ml`). Setting the port's `a` to 5 made the RTL fail from ±4 ns, so that was measured and reverted. |
| 2 | `dsl/fanout/dmx512.ml` (receiver) | dmx512 MAB sweep | The receiver's `Mab` state waited for the line to go low with `~timeout:(us 8)` and counted a MAB of exactly 8 µs (the E1.11 minimum) as `Short_mab`: the edge lands on the timeout cycle. | fixed: timeout 7.95 µs, so 8 µs passes and anything under about 7.95 µs is still rejected. |
| 3 | `e2e/rtl.ml` (test harness) | RTL ethernet sweep | The packed-pop path (two bytes per SPI pop) kept the pending high byte in a table keyed by FIFO name only, and decided about it when the pop was *requested*, not when it was *served*. When pops were requested faster than the SPI host served them, every other byte was lost. Two chips with the same instance name also shared the table entries. | fixed in delimited `r4-oracles` blocks: per-chip keys, and the decision is made when the pop reaches the front of the host queue. |
| 4 | `verif/oracle/ocaml/scen_eth.ml` (test model) | ethernet gen #22 | The generator could queue a 1514-byte frame after other frames, but `tx_bytes` holds only 1514 bytes. | fixed: the long frame goes alone. |
| 5 | `verif/oracle/checks/canbus.py` (classification) | can gen | After a remote frame with DLC > 0, sigrok's CAN decoder expects data bytes and misframes everything after it. The cascade showed as our bug. | fixed: later mismatches are tagged and classified as an oracle limitation. |
| 6 | `dsl/fanout/ws2812.ml` / the DSL's `fail` (open) | ws2812 gen (old job's finding, reproduced) | On an underrun (the host late with the next pixel), the strip fails at the last bit's read point, so a last bit of 1 is cut to about 500 ns high, between T0H and T1H. The decoder reads it as a 0: the last LED's colour is off by its last bit. The RTL does the same (4 of 20 RTL cases). | open, for the owner: an underrun should finish the bit in flight before resting the pin (DSL semantics, proto.mli Pins/End). |
| 7 | the dali scenario (test model) | dali gen #6, #7 | The scenario ran 2.9M cycles a command, but at priority 4 a command with an answer takes about 3.04M (20.3 ms settle, the frame, the gear's 7 ms, the answer, the 1.7 ms stop condition), so the run ended before the controller reported. | fixed: 3.4M cycles a command; 20/20. |
| 8 | the RTL `spi_target` (compiler, open) | RTL spi sweep, RTL spi board tests | Below an SCK period of about 30 cycles the RTL target loses data bits, while the interpreter takes 6 (its declared minimum is 10). The board tests run at 12, and on the RTL `spi_write` reads 0x12d1 for 0x1234. The compiler's checker already reports the instance as `slots > 8 (between transfers)`, so this is *RTL known*: the image is loaded even though the checker says it is late. | for the compiler: the timing check refuses it, but the image still builds and runs. |
| 9 | the RTL `i2c_node` (compiler, known) | RTL i2c checks and sweep | On the RTL the controller reports FAIL with no bus activity, and the target delivers nothing even with no spikes. This is the known refuted proof (Makefile `TV_XFAIL`, docs/verification.md Bugs B). | known; classified *RTL known*. |

## Limitations

Open items, for the owner unless noted:

- **I2C has no spike filter.** UM10204 asks Fast-mode inputs to suppress spikes up to 50 ns (t_SP). Our I2C target fails on a single 20 ns spike. The DSL has no glitch-filter feature. Options: a 3-sample majority filter in the receive port (an ISA/port change), or a DSL `~filter` attribute that the compiler lowers to a counter.
- **Ethernet ±13.5 ns.** 10BASE-T Clause 14 allows ±13.5 ns of jitter at the receiver. At 60 MHz with one sample per cycle, the receiver can tell a mid-bit edge from a boundary edge only to within about one cycle (16.7 ns) of relative jitter between two edges. We measured ±8 ns on the interpreter and ±10 ns on the RTL. The RTL had 4 cases and compared only the first 20 bytes, so it had fewer chances to fail. Meeting the standard needs a faster sample clock or DDR sampling of the receive pin.
- **UART jitter.** The receiver samples at the middle of the bit, so the theoretical limit is ±25 % of a bit. We measured ±24 % on the interpreter (30 % fails), so it is at the limit.
- **RTL ethernet end to end** is limited by the test host, not the chip: the SPI host pops about one byte every 160 cycles, and the line delivers one every 48, so the 16-byte FIFO overflows after about 24 bytes. RTL ethernet checks compare the first 20 bytes only.
- **ps2 gen cases with an outside inhibit** (the host holds the clock low mid-frame) mismatch sigrok in 4 of 30 cases. They are classified `open`: not traced to us or to the oracle yet.
- **Manchester at p = 4k.** The port threshold is `3k + 1` cycles and the interpreter's is `3k`. Both lie between the mid-bit and the boundary, so they decode the same clean lines; on jittered lines the chip is one cycle more tolerant. Harmless, but it is a semantic difference between the reference and the compiled chip.
- **Weak mutant coverage on some board tests.** Board tests catch fewer than half their mutants in these cases: modbus (0 of 6 for each mutation: its busiest net is the bus side the board test drives, which the check does not decode), ir_nec_bad_inverse (the test sends a deliberately bad frame, which a mutant often leaves bad in the same way), ps2 flips, and wiegand flips. Gen checks are gated; board tests are reported only.
- **can_fd, mdio (absent PHY)** fail against sigrok because of DSL semantics (25-bit CRC field handling; an absent PHY's turnaround), and **wiegand** because of the decoder. These are classified in the tables, not bugs.
- **No oracle** for biss, dshot, hdlc and sent: libsigrokdecode has no decoder for them and there is no cocotbext model. Those protocols are checked against themselves only (board tests and the held-out sets).
- **The RTL against the standards.** Where a board's image builds, the RTL passes:
  - uart: board, gen 40/40, and the reverse UartSink and UartSource;
  - spi: mode 1 (12/12), spi_targets at slow clocks (9/30), and the reverse SpiMaster, plain and jittered;
  - ethernet RX: reverse 3/3 (first 20 bytes), and the jitter sweep to ±10 ns;
  - ws2812: except bug 6;
  - onewire: in part.

  Many boards do not run on the RTL ("not run": the image does not build or does not fit; docs/flow.md section 4): can, dali, dmx512, lin, mdio, sd, swd, usb_ls, spi_lanes, i2s_master and the ethernet board. Where the RTL runs but disagrees with the standard on a check the interpreter passes, the cause is *RTL divergence*: can_fd (also DSL semantics), cec, i2s_slave, ir_nec, jtag, modbus, onewire, ps2 and qspi. These are not traced one by one here, and not checked test by test against the e2e. The e2e (the RTL against the interpreter) fails widely too: docs/flow.md gives 34 pass / 58 fail / 36 skip for round 3. qspi's board test raises in the RTL tap (`Failure "nth"`, 0 chips; classified *open*).

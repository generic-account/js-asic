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
dsl/examples and dsl/fanout, the board tests of dsl/interp/test
(`prep_tests.sh`: `open Protointerp` dropped, test_interp.ml's main made
the list `Test_basic.tests`), and `ocaml/*.ml`; each is compiled with
`-open` of its tap, whose `Interp` replaces the interpreter's:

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
chip's own receiver delivered, on the RTL its RTL's; `onrtl`); `list`.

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
patterns on the RTL target only (cause *RTL known*: a failure the e2e
already shows, docs/flow.md section 4).

**Cosimulation** (`cosim.py`, `cosim/`). A Verilog top that is only named
wires, run by cocotb under Icarus; `Bridge` steps `oracle.exe serve` once
per 60 MHz cycle, passing the model's drive in and the chip's wire levels
out (in / out / open-drain pins). About 100 µs a cycle, so reverse cases
are short. `cosim/bin/vvp` wraps the suite's vvp with the suite's loader
and a preloaded system libexpat (the suite's own breaks libpython 3.12).

**Mutants** (`test_mutants.py`): takes passing traces (gen and board
checks) and, on the busiest net, either removes one pulse (`drop`: an
edge and the next) or inverts the level for one bit time (`flip`: the
net's median edge gap) at a random point in the traffic, then reruns the
check: it must now fail. This shows the checks can fail.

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

RESULTS_TABLE

## Bugs found

BUGS

## Limitations

LIMITS

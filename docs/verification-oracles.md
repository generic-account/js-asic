# Independent protocol oracles

Our protocols (dsl/examples, dsl/fanout) are checked against code that
other people wrote, not against our own interpreter:

- **sigrok decoders** (libsigrokdecode, pure Python) decode what our chips
  put on the wire; the result is compared with what the host asked for.
- **cocotbext models** (uart, spi, i2c) and **scapy** drive our receivers
  in a cocotb + Icarus cosimulation (the reverse direction); the host must
  pop exactly what the model sent.

Messages and timing are random within what each standard allows: baud
error, stop bits and parity/framing faults (UART), clock jitter (SPI,
Ethernet), clock stretching (I2C), ±100 ppm clock error (Ethernet), fault
injection in the peer models (Modbus, MDIO, 1-Wire, ...).

Everything lives in `verif/oracle/`; nothing in dsl/, compile/ or hw/ is
changed.

## Running

    make oracle                      # build, shim self-test, all checks
    make oracle ORACLE_ARGS="--n 10 --only uart,spi --kind gen"

`run.py` options: `--n N` cases per randomised check (default: each
check's own), `--seed`, `--only` (protocol substrings), `--kind
board,gen,reverse`, `--jobs`, `--out` (default verif/oracle/out),
`--no-capture` (reuse the board-test traces), `--merge` (keep the rows of
checks not run, so families can be run one at a time). It writes
`out/results.json` and `out/results.md`, prints the table, and exits 1 if
any mismatch is unclassified or any check was skipped.

Needs: the verifvenv (`~/build-cache/verifvenv`: cocotb 2.1,
cocotbext-uart/-spi/-i2c, scapy), the sigrok decoders
(`~/build-cache/libsigrokdecode/decoders`), Icarus from
`~/.local/opt/oss-cad-suite`, the js-asic opam switch.

## How it works

**Build** (`build.sh`). dune can't run in the job sandbox, so the OCaml
side is built by hand with ocamlfind into `verif/oracle/_build`: the ppx
driver, the DSL packed as `Protodsl`, the interpreter packed as
`Protointerp` with `Interp` replaced by `ocaml/interp_tap.ml` (an
`include` of the real one that logs host operations and per-pin wire
edges), copies of the examples, fanout boards and board tests, and
`ocaml/*.ml`. Environment: `ORACLE_BUILD` (another build dir),
`ORACLE_SCENS` (only some scenarios), `ORACLE_INTERP_DIR` (a patched copy
of the interpreter, to try a fix against the oracles without touching
dsl/; used for the Ethernet finding below).

**Traces** (`ocaml/tap.ml`, `otrace.py`). After each board test or
randomised case, each bench is written as JSON
(`js-asic-oracle-trace/1`): every net's initial level and edges in 60 MHz
cycles, the host's operations (start/stop/write/read/push/pop with cycle
and value), the run status and notes the scenario adds. Chips the test
steps outside a bench appear as one more bench with `"lone": true`. The
adapter is deliberately small (one writer, one loader) so it can be
switched to the shared trace format when that lands.

**`oracle.exe`**: `capture DIR [TEST..]` runs the 69 board tests and
writes their traces; `gen DIR SCEN N SEED` runs a randomised scenario
(`ocaml/scen_*.ml`, self-registering); `serve PROGRAM` is a line protocol
that steps a chip one cycle at a time for the cosimulation; `list`.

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
Anything else is *unclassified* and fails the run.

**Cosimulation** (`cosim.py`, `cosim/`). A Verilog top that is only named
wires, run by cocotb under Icarus; `Bridge` steps `oracle.exe serve` once
per 60 MHz cycle, passing the model's drive in and the chip's wire levels
out (in / out / open-drain pins). About 100 µs a cycle, so reverse cases
are short. `cosim/bin/vvp` wraps the suite's vvp with the suite's loader
and a preloaded system libexpat (the suite's own breaks libpython 3.12).

**Mutants** (`test_mutants.py`): removes one pulse from the busiest net of
passing gen traces and counts how often the check notices. This shows the
checks can actually fail.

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

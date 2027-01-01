# Removing the old DSL (r5 W10c)

The owner's goal: the old DSL (dsl/src `Proto`/`Ir`, dsl/interp, the
old programs, the old compiler's front end and lowering, the old TV and
spec runners on the old IR, the old fuzzer) and the chip packages other
than R5 go, after everything they provide is on the core. Nothing is
dropped silently: each item below is **exists** (the core counterpart is
there and runs), **port** (ported by this work: where it now lives),
**to port** (a gap, with what it needs), **owner** (needs the owner's
decision; an A/B where a core semantics change is involved) or **delete**
(nothing to carry over, with why).

Status column at this commit; the history of each line is in git.

**Status (W10c, 2027-01-01).** The old DSL, jsc, TV,
xcheck, the DSL fuzzer and the packages other than R5 are deleted
(section 1, 6); every item below is ported, exists, deleted with its reason, or dropped by the
owner's decision. Gates at R5 (burst 797ed81d, the merge with W11
17e6b34): dune build + runtest rc=0; corec 127 images ok, 0 errors;
certify the prior-PROVED set: 13 PROVED; make prove 69/71, the 2
REFUTED can_tx, can_tx_ext (refuted before W10c too; the arbitration
field's stuff bits, (b) with the owner, section 3); e2e 312 PASS, 20
FAIL, 9 SKIP against W5g's 292 / 17 / 9: no PASS->FAIL; the 3 new FAILs
are new cells (pt2262_fast x2, gen:pulses.esc_driver_bidir: 4b), the
SKIPs knx x5 (channels, 4b) and, as before, dshot quad / quad_bidir and i2s master / slave; make tt-gen
PKG=R5 no diff and tt-test PASS locally before the W11 merge (not rerun
after it). With the owner: CAN (b); knx at R5; the
Nrzi first bit (section 4); the behaviour-selecting variables
(docs/flow.md section 7). Open: the oracles' rerun at R5 (interp and RTL) is still running
locally; its results are not in this document yet.

Oracle gen kind on the core (interp target, first full run, before the
harness fixes of 8d3935b): all pass for ethernet 30, spi_ctl 100,
mode1 60, lanes 60, qspi 150, sd 40, i2s slave 60, i2c 150, mdio
150, modbus 60, onewire 100 and 40; ps2 26/30 (not classified yet; the run was stopped after ps2 at the pause); partial before the fixes: can 4/60 (the
level fix), dmx512 24/40 (flow), spi_targets 0/150 (cs), i2s master
45/60 and lin 18/35 (the programs' param ranges), uart 74/200 (the
run-out), jtag 113/150 (fixed: 150/150); as on the old DSL: can_fd
0/30, mdio's second check 37/100. Board kind: as the old table except
the known can_fd / mdio (DSL semantics) and test-model rows.
Monitors vs sigrok (frames_vs.py): uart_tx 300/300, uart_rx 300/300,
dmx_tx 200/200, spi_target 200/200 agree.

## 1. Libraries and executables that link the old DSL

`protodsl` = dsl/src (Proto, Ir, Ir_eval, Limits, Barrel_model,
Cond_net; Trace re-exports jstrace); `protointerp` = dsl/interp
(Interp, Vcd); `jscompile`'s old front end = compile/barrel.ml's
compile_instance/compile_program, barrel_lower.ml (9.2k lines: Ir ->
ISA A), barrel_cert, barrel_time, barrel_caps, barrel_outline,
barrel_check (its ISA executor), target.ml, irshow.ml.

| item | what links the old DSL | core replacement | status |
|---|---|---|---|
| dsl/src, dsl/ppx (protodsl, ppx_proto) | the language | dsl/core (Core, Lib) | delete after the links below are cut |
| dsl/interp (protointerp) | the old interpreter | Core_interp | delete after the links are cut |
| dsl/examples, dsl/fanout, dsl/boards (protoboards), dsl/examples/check | the old programs, their boards, the checker executable | dsl/core/boards (every protocol: registry.ml), Board.make | exists (W10a); delete |
| dsl/heldout (mdb, sdi12, dht22, pt2262, knx + barrel_check, test_heldout) | the first held-out set on the old DSL, its benches | dsl/core/boards/heldout (mdb, sdi12, dht22, pt2262, knx_tp1: W9) and their gen: benches | programs exist; benches: see 4 |
| dsl/neg | the old DSL's build-time refusals and their messages | the core's refusals are corec's (compile/core/test, Core.Wiring, Lib.require) | delete: a property of the old language's front end, not of a protocol |
| dsl/interp/test, test_ext | the old benches | e2e/scenarios (124 recorded, W10a), gen: benches; test_ext / held-out: see 4 | see 4 |
| dsl/core/test/bench, bench_ext (dut_core: Dual) | the old benches run on Core_interp with the old interpreter beside it | the kept scenarios and gen: benches (e2e) | delete after 4 |
| compile/bin (jsc) | the old compiler | compile/core/bin (corec) | delete |
| compile/barrel_lower, barrel_cert, barrel_time, barrel_caps, barrel_outline, target, irshow | the old lowering, its certificate, timing, caps, outliner | core_lower, core_cert, core_time | delete; `Barrel_lower.result`/`code` (core_lower's output type) and `Barrel.inst`'s old fields move to core-side types (6) |
| compile/barrel.ml | `inst` (shared), compile_instance / compile_program / checker hooks (old) | the image's member record | keep `inst` (core fields only), delete the rest |
| compile/barrel_image.ml | the image builder over `Ir.reg`/`Ir.channel`/`Ir.copy`, `of_program`, `emit_all` | the same builder on core-side types (member from Board.inst) | port (6): keep the builder, give it core types |
| compile/barrel_check.ml (ISA executor), barrel_trace | fuzz_isa's reference, test_trace | Bisa_step (the one ISA semantics) | keep if no Ir (only Barrel_code); else move to Bisa_step |
| compile/test test_barrel | the old back end over every old board | corec over every board (compile/core/test, make certify) | delete (out of runtest since ISA1) |
| compile/test test_single | dsl/'s copies of chip figures (Barrel_model, Proto.Barrel, Cond_net) pinned to hw/src | none needed: the copies go with dsl/src | delete with protodsl (its purpose was the copies) |
| compile/test test_bisa_sem | no old link | - | keep |
| xcheck, xcheck/ext | the old checker vs the old compiler's timing | core_time's schedule check + cc's Window obligations | delete |
| verif/tv (tv_main, isa_exec, isa_sem, cert) | TV of jsc certificates | cc (verif/cert) | exists (W6/W6c: cc PROVED set); delete |
| verif/lib/irsem.ml | the old IR's symbolic semantics (TV, Frame_kit) | Core_interp.Make over Smt_comb (cc, Core_frames) | delete (smt, smt_comb, report stay) |
| verif/spec frame_kit, frames.ml's subjects, verif/protocols (spi_ctrl proof board) | 3a on the old IR | Core_frames (W10b) over frames.ml's monitors | see 3 |
| verif/spec line_uart.ml | `Ir.read_point Nrz p` (the old sample point) | Line_core's sample point (core/rx16: s = p/2) | port: the point as a local definition (p/2, the bridge proves it) |
| verif/e2e_hw (gen, repro, scen) | the old boards (Boards.uart, spi_pair) as Ir.program, the core image via Registry.lookup | Registry.multi "uart", "spi_pair" (core boards) | port (6) |
| verif/oracle (bin, bin_rtl, tap, rtltap, ocaml/scen_*) | the old board tests and the old interpreter (tap), E2e.Interp (rtltap) | a core harness: Core_interp / Chip | see 2 |
| tools/fuzz/dsl (fuzz_dsl, repro, lib) | random old programs through jsc, Interp and the RTL | FZ1 (a core fuzzer, later) | see 5 |
| tools/rev (check.sh, rev.sh's jsc image step), tools/obuild.sh, verif/handbuild.py, tools/dunelibs.py | the old checker per board, jsc -emit, the hand build of jsc/tv/spec | corec per board, e2e_run | port: rev without the check/jsc steps |
| docs/studies/dsl-core-src (dslcore, report, opclass) | the core study's prototype (on protodsl/jscompile) | dsl/core | delete (superseded; the study's .md stays) |
| docs/studies/heldout-{1..4}-src | the held-out studies' old-DSL sources (not built) | dsl/core/boards/heldout | delete (the studies' results stay in their .md; sources in git) |
| e2e/interp.ml (E2e.Interp), e2e/vcd.ml | the old adapter: an Ir.program's chips, the old benches' API (oracle rtltap, fuzz, e2e_hw repro) | Chip / Play / Gen (W10a) | delete after 2, 5, 6 |
| e2e/rules: time_cycles, iter_lines, bit_times, tolerances, clocks, rules (on Ir.program) | the old tolerance functions | board_tolerances, board_clocks, board_rules (core) | delete |
| e2e/rtl.ml | `Interp.out` / `Vcd` (types) | Core_interp.out | port: the type from Core_interp |
| dsl/core/core_interp.ml | R = Protointerp.Interp for `out`, `status`, `index`, `resolve`, `jitter_of_string`; `placement` / `copy_run` / `create` / `covers` on Ir.program | its own definitions; create_board | port (6) |
| dsl/core/boards/registry.ml | `legacy_names`, `legacy_key`, `lookup`, `pairs`, `core_only` (old process names) | keys by core names (W10a) | delete with the old benches |
| compile/core/core_barrel.ml | `port_of_phys`, `place`, `compile`, `missing`, `matches`, `bank`, `compile_program` on Ir | place_core, compile_board | port (6) |
| dsl/core/test/test_core_interp.ml | Ir.program boards for some cases | Board.make | port |
| hw/src/bhost.ml, dsl/core/boards/jtag.ml | comments naming Ir / Proto | - | port (comments) |

## 2. The oracles (verif/oracle)

Kept as they are: sigrok's decoders (run from ~/build-cache, not in the
repo), the srd shim, cocotbext models (cosim/*.py, the venv), the Python
checks' decoding. Only the harness changes: the traces come from the
core programs.

| item | old | core | status |
|---|---|---|---|
| board tests (`capture`, kind board) | dsl/interp/test's benches on the tap interpreter | the kept scenarios (e2e/scenarios, the same benches recorded) replayed on Core_interp and on the RTL chip (Play), every chip pin a net | port |
| randomised cases (`gen`, scen_*.ml) | old-DSL benches per protocol | the same generators on core programs (Core_interp boards) | port |
| `serve` (cosim, sweeps) | a chip of old processes stepped | a core board stepped (Core_interp; RTL: Chip) | port |
| RTL target (bin_rtl, rtltap) | E2e.Interp closed loop | Chip (RTL closed loop against Core_interp) | port |
| the e2e grid at R5 | - | `oracle:<check>` cells | port |

## 3. Layer 3a monitors (Core_frames)

W10b ported uart tx/rx, spi_target, i2c target, qspi x2, dmx tx (PROVED
with teeth). Left (W10b's decision A: frames via the coder in the token
producer, the monitors unchanged):

| old subject | core program | status |
|---|---|---|
| spi_ctrl/spi_controller (verif/protocols/spi_ctrl) | `spi_ctrl ()` in core_frames.ml (one byte, MSB first) | PROVED with teeth |
| i2c_pair/i2c_node read_register (controller) | I2c.node "controller" | PROVED with teeth (54 paths; Clock_in segs deferred to the SCL fall) |
| probe_and_can can_node rx, rx ext, arbitration | Can.can_node | PROVED with teeth (concrete bus runs, Core_frames.Wire: 57 / 71 runs) |
| probe_and_can can_node tx, tx ext DLC 9 | Can.can_node | **REFUTED** on the arbitration field's stuff bits only (the owner's decisions below: (a) B and (c) A done; (b) open) |
| onewire command, search_first | Onewire.master | PROVED with teeth (83 / 130 paths; Seg slot decode; pullup <= 4000) |
| dmx512/receiver | Dmx512.receiver | PROVED with teeth (2063 paths; the first Cut in Idle starts the BREAK) |

Full run: 28/30 PROVED with teeth (`core_frames_main.exe`).

**Owner A/B: can_tx / can_tx_ext refuted** (dsl/core/boards/can.ml). The
monitor (Frames.Can.tx, ISO 11898-1) rejects three behaviours of the
core CAN transmitter:

- (a) a dominant bit we send in SOF or arbitration that reads recessive
  gives no bit error: an `Arb` word does not monitor (Core.check is
  `No|`Mon|`Arb, exclusive; Port_spec's mis allows mon and arb together).
  A: make check a set (core semantics change); B: compare in the program.
- (b) a recessive stuff bit in the arbitration field that reads dominant
  is neither a loss nor an error (tport takes a loss only at cells that
  take a bit). Same A/B as (a).
- (c) a dominant bit in our EOF is not detected: Tx_crc leaves at the EOF
  word's start ("fault confinement simplified"). A: sample the EOF;
  B: keep the simplification and narrow the monitor's claim.

Witnesses then: `core_frames_main.exe -failing can_tx` (v = 2,4,8,10,12,
13,22,30,32,100-112; can_tx_ext v = 2,22,30,60,68,262-274), `-wire can_tx
V` prints the run.

**The owner's decisions (2027-01-01) and what they did:**
- (a) B, done: each arbitration word we win (and the SOF) is compared
  with what we sent, in can.ml; a mismatch is a bit error (err_tx).
- (c) A, done: our EOF is monitored to its end (a wait on the port's
  flag for 7 bits after the EOF starts), the frame counted as sent only
  after it.
- (b): B (compare in the program) does not reach it. A stuff bit is the
  coder's: the program's words are de-stuffed and the port's `Arb takes
  only the cells that take a bit, so a stuff bit in the arbitration
  field read opposite is seen by nothing the program can read. Left:
  can_tx v = 12, 13 (flip 5: the recessive stuff bit after SOF + 4
  dominant ID bits read dominant), 22 (flip 10: the dominant stuff bit
  read recessive); can_tx_ext v = 68 (flip 33). **Needs the owner again:**
  A (the core change: an `Arb word's stuff cells monitored, a mismatch a
  bit error; tport and Core_interp) or narrowing the monitor's claim to
  data bits of the arbitration field.
- Everything else of CAN stays PROVED with teeth (can_rx, can_rx_ext,
  can_arb), and the e2e scenarios can, can_arbitration, probe_and_can
  PASS at R5.

## 4. Programs and scenarios with no core version

| item | old | status |
|---|---|---|
| push_pull (pp_a / pp_b: two push-pull drivers on one uio pin) | t_fanout_*: push_pull | dropped (the owner's A, 2027-01-01): the core keeps one driver a pin (Core.Wiring) |
| dshot_bidir (esc_driver_bidir) | dshot_bidir.scn | ported: pulses.esc_driver_bidir; the scenario closed-loop (closed esc + peer: Peers.esc_bidir, the bench's ESC model; good / CRC flipped / no GCR code); e2e PASS at R5 (3 chips). Kept: ESC 2 only (quad_bidir, 4 ESCs: channels 8 > 6 at R5); the white-box read of not_gcr dropped (the telemetry carries it); a stop at 29000 (the RTL's Stamp after the reply lags the reference's by its decode, about 200 cycles a frame, a Stamp's window: the 4th frame fell past the RTL's end). Finding: from idle, a Nrzi read word's first bit (at its resync edge) reads 0 in the interpreter (against the idle level) and 1 in the RTL (against the level at the edge); the program does not check it |
| until_odd (eth_reader) | until_odd.scn | ported: misc_paths.eth_reader (eth10's receiver's form at 20 cycles a bit: a hunting byte, a repeating one, ended by the carrier lost); e2e PASS at R5, the host values the old bench's (5 bytes, count 5). The old CRC (eok) never reached the host: not ported |
| dsl/interp/test_ext: ps2_preload, ps2_pre, release_at_edge (the 3 with core programs) | old benches | exists: kept scenarios (W10a: e2e/scenarios) |
| dsl/interp/test_ext: the other 36 (below) | old benches of old-DSL constructs (docs/studies/lang-ext.md), each on a program written for the construct | dropped with the old DSL (the owner's A, 2027-01-01); see 4a |
| dsl/heldout benches (16: mdb x4, sdi12, dht22 x4, pt2262 x2, knx x5) | old benches with models | port: 14 kept scenarios, 2 not kept (with why); see 4b |

### 4a. The lang-ext benches with no core program

Each tests one construct of the old language against a partner, on a
program written for that test (dsl/interp/test_ext; Dual: "no core
version" for every chip). The core has none of these constructs as
such: it has the ports, coders and conditions they lowered to, tested
by its own tests (compile/core/test, dsl/core/test) and, in use, by the
protocols that needed the construct. Run on the old interpreter at
this commit: all ok (W10c, `test_ext.exe` per test).

| tests | construct | the core's use of it (kept scenario / gen bench) |
|---|---|---|
| bmc_loopback | biphase mark line | heldout spdif, dcc (gen) |
| symbols_tol, symbols_violation, knx_like | symbol tables with tolerances | ir_nec, knx_tp1, pt2262 (gen; scenarios ir_nec*) |
| chars_widths | 9-bit / E1 characters | mdb (9-bit), uart_after_framing |
| pulses_released, raw_cells | open-drain symbols, raw cells | onewire*, dht22; table_nrzi, table_three |
| strobe_read, strobe_read_rtl | clocked ~read (strobe) | hx711, hd44780 (gen) |
| park, park_period, park_period40 | clocked line park | (none: the core's clocked lines idle by the coder's idle level) |
| ddr | ~sample:Both | (none on the chip: one edge a port) |
| field_order, field_order_rtl | field ~order | fuzz_bits_msb, fuzz_chars_msb |
| rs485_de, rs485_de_lead | line ~de | modbus*, dmx512 (the de pin a Seg) |
| sums, pec, pec_slow, peek_first, retry, groups | accumulators, PEC, peek, stream ~keep / commit, host tables | smbus (PEC), mdb, iolink, knx_tp1 (gen) |
| shared, shared_slow | shared vars between processes | (none: the core's processes share no state: Core.Wiring) |
| hold_from, hold_from100, wait_from, wait_from100, answer, window_rx, on_edge, slots, min_gap, min_gap_q | F1 timing (~from, ~at, receive ~on_edge, slots, min_gap) | the core's At / Within windows (Core.Window), every timed protocol |
| lint | the old DSL's lint (no chip) | delete: a property of the old front end |

The owner's call (A/B): A, drop them with the old DSL (the constructs
go with it; the protocols above carry their core form), or B, write a
core program per construct row with its partner as a gen bench (a
semantics change only where the row says "none"). **Decided A
(2027-01-01): dropped.**

### 4b. The held-out benches

Recorded from the old benches (dsl/heldout, test_heldout: the old
interpreter with the bench's models, one process a test, `E2E_RECORD`),
the inst keys the core programs' (dsl/core/boards/heldout: mdb.*,
dht22.*, knx_tp1.knx_device, pt2262.*), caps in e2e/caps.ml (their
recorded ends). e2e at R5 (burst b5be732f, the gate at 600c4a8+):

| bench | scenario | e2e at R5 |
|---|---|---|
| mdb_ack, mdb_poll, mdb_ret, mdb_silent | kept | PASS (2 chips each) |
| dht22_limits, dht22_loop, dht22_no_sensor, dht22_out_of_range | kept | PASS |
| knx_collision, knx_group_write, knx_no_ack, knx_no_group, knx_source_arbitration | kept | SKIP: the image's channels 10 > 6 at R5 (knx_device's tx_len, tx_oct, tx_status, rx_bytes, ...): a known gap, with the owner (the coordinator's recommendation: drop knx from R5) |
| pt2262_fast | kept | FAIL, 2 chips: pt2262_enc a port underrun (uo2) at cycle 2306033 of 2401000 (the RTL's thread late for an item, near the end); pt2262_soft's decoder.unit_cycles 0x176d against the reference's 0x1770 (3 cycles short of 6000, a measured interval). Chip side, not yet diagnosed; shown as FAIL in the grid |
| pt2262 | not kept | 44.4M cycles, about 7 h of RTL (over the 2 h burst task cap); pt2262_fast is the same encoder / decoder pair at a faster unit |
| sdi12 | not kept | 56.5M cycles (recorded: 116 calls, 428 steps), about 3 h of RTL, over the 2 h task cap; the recording is not in the repo. Its programs (sdi12.recorder, sdi12.sensor) stay in corec's HELDOUT set |

New cell also failing: gen:pulses.esc_driver_bidir (the generated bench
of the program ported at section 4: host pop telemetry #2 wants 1000,
gets nothing). Bench side: the generated bench's peer does not answer a
bidirectional DShot frame (the plain gen fails at W11's end too; the
closed-loop scenario dshot_bidir PASSes). Shown as FAIL.

## 5. The old fuzzer (tools/fuzz/dsl)

Deleted with the old DSL (it generates old-DSL programs: Ast, Build
into Proto; nothing of it applies to the core). What it covered, for
FZ1 (the core fuzzer) to cover again (docs/reviews/fuzz.md has its
findings D1-D10, each fixed in the old compiler, with a regression in
t_fuzz.ml):

| area | what the generator made (lib/gen.ml, lib/ast.ml) | the core's cover today |
|---|---|---|
| shapes | single (one process of random steps) and pair (a sender's random frame K+1 times, a receiver mirroring it on the loopback uo0 -> ui0 and pushing what it read) | none random: the kept scenarios (fixed benches) |
| steps | assignments (one or a concatenation of destinations), push, pop, hold, drive (lo / hi / released), branch, wait (with a timeout and its steps), send, receive, receive ~hunt, fail, forward gotos and counted back edges in machines, ~on entries | the e2e grid's programs; tools/fuzz/isa (random ISA programs vs Bisa_step, below the core) |
| expressions | & \| ^ + -, compares, not, slices, concatenations, mux2 / mux, constant and log shifts, ures; conditions is / rises / falls / has_data / stable, negated edges (D8) | Core.Op over the same; cc proves the ISA's ops |
| frame items | field (with ~bits: D5), reserved / expect constants, ibranch, crc (cw, poly, init, ok; D3, D6), chars (parity, stop bits; D4, D7), stuffed (after n; D9), skip, stream, monitored (read back) | the core's coders and Lib (Linecoder rows); the boards that use each |
| lines | NRZ / NRZI / Manchester, LSB or MSB first, a period, a clock pin with its edge; an open-drain line on uio0 read back | Linecoder tables, the boards |
| bench | uo0..uo2 looped to ui0..ui2, uio0 on a pull-up, run to every instance's end (<= 40000 cycles) + 400, then read results and drain channels | E2e.Play's benches |
| comparison | the old interpreter (E2e.Interp) vs the RTL chip running jsc's image: pins and host calls (dsl/src/trace.ml), shrunk on a mismatch | e2e: Core_interp vs the RTL (Chip) per scenario |
| checker vs compiler | -dry: the checker (Proto, barrel_model) and the compiler agree on what fits (D10) | corec's refusals (one compiler, nothing to disagree with) |

What goes uncovered until FZ1: random core programs (the core has
random ISA programs and fixed core benches, not random core programs),
so a lowering bug in a shape no board uses is found only by a new board.

## 6. Packages

| item | status |
|---|---|
| hw/pkg: default, A, A8, B, B8, C (R5 stays) | delete: R5 the only package (Pkg.current = r5) |
| src/config_{A,A8,B,B8,C}.json, Makefile PKG= targets, CI's formal-pkg, test_single's per-package runs, formal grids | delete with them |

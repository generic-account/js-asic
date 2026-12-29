# Verification: the layered chain

Written at dsl-v4 c12e72e (2026-12-29). For each layer: what is proved
or tested, at what depth, under which assumptions, the evidence (a file
and a command), and the bugs it found. Section 4 collects every bug into
one table. Section 3 lists where two layers do not yet meet.

Words, used strictly:
- **proved**: a formal tool closed the property for all inputs in its
  scope. "Unbounded" means induction closed; "bounded n" means every
  trace up to n steps or messages.
- **tested**: tests, differential runs or random cases passed. A test
  shows the cases it ran.
- **measured**: a tool number, not a correctness result.
- **unmerged**: the evidence is on a branch that dsl-v4 does not contain
  at c12e72e. Such results must be merged and re-run before they are
  claimed.

Numbers that will change before tape-out are `{{TBD: ...}}`. No
verification audit (docs/reviews/rev-verif.md) exists at this commit;
{{TBD: have one check every row below against its evidence}}.

## 1. The claim, and what composes

The goal: a protocol P running on the chip does what P's standard says,
for all inputs and for adversarial lines within stated tolerances.

The chain is split so that each link is a separate check with its own
tool, and the links share their interfaces (docs/verification.md §4):

```
 protocol standard
   ▲ (3a) frame monitors, from the standard ............ proved, bounded
   │ (3b) line lemmas: bit slots <-> waveforms ......... proved (UART only)
 DSL program ──(0) language rules at build time ........ tested
   │ (1) reference interpreter + board tests ........... tested
   │ (2) translation validation per program ............ proved, unbounded (order and content)
 ISA A program
   │ (T) timing: checker >= compiler (xcheck) .......... half proved, half tested
   │ (4) RTL refines ISA, per instruction .............. proved, unbounded
 RTL blocks ──(5) SBY block proofs ..................... proved (tport on a reduced instance)
   │ (6) gates = RTL (eqy) ............................. proved (logic, stand-in netlist)
 chip netlist
   (7) chip miter: image on the RTL vs a monitor ....... bounded 139-251 cycles (unmerged)
   (8) e2e: RTL vs interpreter, every board test ...... tested, partial pass
   (9) independent oracles: sigrok, cocotbext, scapy .. tested
  (10) held-out sets, (11) fuzzing, (12) reviews ....... found bugs; not proofs
```

If every link held for P, every behaviour of the chip on a line within
the adversary's tolerances would satisfy P's monitor
(docs/verification.md §4). Today the chain does **not** close, for
three reasons stated in section 3: timing (T) is not proved, the two
semantics of the IR (the interpreter and Irsem) are not proved to agree,
and the port model the ISA side uses is linked to the RTL by review, not
proof. The write-up must say "deadlines derived from the protocol and
checked at build time, with the checker bounded against the compiler",
never "proven deadlines" (claims.md C14).

## 2. The layers

### Layer 0: the DSL and its semantics

- **What:** the language (dsl/src/proto.mli), its IR (dsl/src/ir.ml,
  `Ir.version` 2) and the expression semantics, one functor
  `Ir_eval.Make (C : Comb.S)` (dsl/src/ir_eval.ml) that both the
  interpreter (`Make(Bits)`) and the symbolic Irsem (`Make(Smt_comb)`)
  instantiate (docs/single-source.md A4). The sample-point rule is one
  function, `Ir.read_point` (A11).
- **Checked:** mistakes the OCaml types miss raise when a board is
  declared (`dune build`); dsl/neg/neg.ml lists each rejected case and its
  message (`dune test dsl/neg`).
- **Assumptions** the DSL leaves open and Irsem fixes (docs/verification.md
  "Assumptions"): an item's `~else_` runs at the item's end (only
  arbitration acts at the bit); one run of steps sees a pin once; a
  stream underrun sends 0s; `~on` cuts happen at timed events only.
- **Not proved:** the frame and line semantics exist twice, cycle-exact
  in dsl/interp/interp.ml and order-level in verif/lib/irsem.ml, linked
  by nothing formal (single-source.md A5, open).
- **Bugs found:** table rows S4 (interp's mux on a wide selector).

### Layer 1: the interpreter as reference, and board tests

- **What:** dsl/interp is a cycle-accurate IR simulator with pins, FIFOs,
  a host model and VCD. It is the reference for every later layer: e2e,
  the oracles' RTL target and the fuzzer compare against it.
- **Tested:** every board in dsl/boards/all_boards.ml (29) has board
  tests in dsl/interp/test/t_*.ml against a partner model, with cycles
  worked out by hand and checks from the standard. Loopback round trips
  for UART, SPI, I2C, CAN (arbitration), 1-Wire. {{TBD: test and check
  count at the submission commit: `dune test dsl/interp/test`}}.
- **Depth:** the cases written; no symbolic coverage.
- **Assumption:** a partner model written by us is right. Layer 9 checks
  this against code others wrote.
- **Bugs found:** rows P1-P4 (protocol programs), and through layer 9 the
  interpreter's own Manchester threshold (O1).

### Layer T: timing, the checker bounded against the compiler

- **What:** the checker (dsl/src/barrel_model.ml) costs IR ops at the
  issue rule's worst separation and derives deadlines from the line; the
  compiler (compile/barrel_time.ml) applies the rule op by op to the real
  code. Both take the rule from one function,
  `Barrel_model.separation` (shared), and the port constants from one
  table (single-source.md A7, pinned by compile/test/test_single.ml).
- **Proved (exhaustively, not sampled):** worst separation ≥ any
  separation, over the rule's whole finite domain (every flag combination
  of both ops and every pair of register masks it compares: 67M cases,
  compile/test/test_single.ml; single-source.md §C).
- **Tested:** xcheck (xcheck/xcheck.ml) requires checker ≥ compiler on
  every resource (slots per transfer and per instance, words, ports,
  watches, flags, `~on` entries) for all 49 instances. That is a test over
  49 inputs: a new board can break it. {{TBD: xcheck result at the
  submission commit under the taped-out package}}.
- **Not proved:** that the checker's deadlines imply no port flag at run
  time, and that the compiler's timing model matches the RTL's cycles.
  The guards make a broken promise visible: a late item sets the port's
  sticky `late` flag, which e2e treats as a fault (tport.ml §2-3,
  barrel_model.ml:125-145).
- **Known holes** (each a place the checker can accept a late program):
  timing that depends on run lengths (minimal-changes.md §1); W replay
  (council-1 H7) {{TBD: whether replay is now charged}}; the image's ready
  cycle is an estimate, not a bound, on loops (single-source.md finding
  11); the checker words estimate is 1.4-2.2x the compiled count
  (heldout-3 gap 6; the checker now uses the compiled count when the
  compiler is linked).
- **Bugs found:** H2-11, H3-2, H3-6, S6, S7, S11, F9, F10, O8.

### Layer 2: translation validation, per program (verif/tv)

- **What is proved:** every ISA trace of the compiled program, over named
  inputs, equals an Irsem trace of the DSL program over the same inputs:
  the same steps (drives, waits and their outcomes, holds, hunts, pops,
  pushes), the same number of bit slots per line with the same output
  enable and driven value in each, and the same end (results and live
  vars equal on done; the error code on fail; the state address and its
  live vars on a state entry).
- **Method:** `jsc -target barrel-a -cert DIR` writes a certificate
  (compile/barrel_cert.ml) that the checker trusts none of: a wrong home
  or address makes a proof fail, never pass. `tv` (verif/tv/tv.ml) cuts
  both programs at entries, states and handlers, explores every path
  symbolically on both sides (isa_exec.ml, Irsem), pairs paths by
  decisions, and asks the SMT solver for an input that breaks an
  obligation. Invariants at the cuts come from two Houdini fixpoints, so
  each cut is inductive.
- **Depth:** unbounded (every iteration) where the cut invariants close;
  loops over a run-time count are unrolled to `JS_TV_MAX_PATHS` and the
  paths past it are reported as bounded, unchecked.
- **Scope:** order and content. Timing is not compared (when a slot
  happens, when a hold ends, a condition's threshold).
- **Assumptions** (docs/verification.md "ISA port model"): the port
  semantics are isa_exec.ml's reading of bisa.ml §1-3, assumed to equal
  the RTL's (no under/over/late: the timing layer's job); the condition
  unit's entries mean the IR condition they are named for (checked
  against the IR's prescan, not against the RTL); a stream lowered to
  OUTC waits for its word instead of sending 0s (bug T-C); a POP? after a
  wide word's first entry answers as the first did (bug T-D).
- **Evidence:** `make prove` (uart, spi_pair, i2c_pair, plus spi_ctrl):
  every instance PROVED at the last recorded run (docs/verification.md
  "Results"), TV_XFAIL empty since a63921a (2026-12-28). {{TBD: re-run at
  the submission commit}}. The
  isa_sem self-test is gone: the data semantics are one functor,
  hw/src/bisa_sem.ml, shared with the compiler's ISA interpreter and the
  RTL proof (single-source.md A1).
- **Coverage over all boards** (`verif/tvall.sh`, round 3, 48
  certificates): 16 PROVED, 3 REFUTED (i2c bug B, since fixed; jtag
  bounded), 23 STUB (paths using constructs TV does not model: pulse
  lines, `wait ~elapsed`, streams with `~until`, run-time widths), 6
  timeouts (path explosion: can_fd, hdlc, can_node, sd, usb_ls). A STUB
  still checks its other paths. {{TBD: re-survey at the submission
  commit}}.
- **Bugs found:** T1-T5, T-A, T-B, T-C, T-D; through the single-source
  audit S1, S2.

### Layer 3a: each DSL program implements its standard (verif/spec/frames.ml)

- **What is proved:** for each subject, every Irsem path of the program
  satisfies a monitor written from the standard (not from the DSL
  program; monitors use only Frame_kit and Smt). The adversary owns every
  bit read from the line, every host word and its presence, every wait's
  timeout, and every `~on` cut at a timed point.
- **Teeth:** each monitor runs once with a deliberate error (odd parity,
  swapped codes, LSB first, ACK high), and that run must be refuted.
- **Subjects at dsl-v4:** uart transmitter and receiver, spi_target,
  spi_controller, i2c_node read_register. Bounded: 2 messages by default
  (`JS_FRAMES_DEPTH`; UART rx at depth 8 covers all 2^88 waveforms by
  class). The step from "n messages" to "every message" is argued by
  inspection (the path ends at the machine's start state with every var
  written before it is read), not mechanically.
- **Unmerged:** branch r4-tv-spec (9c73dd1) adds 12 subjects: I2C
  target, CAN receiver/transmitter/arbitration (against every single-bit
  flip of fixed frames, not all frames), 1-Wire, QSPI, DMX512.
- **Evidence:** `make prove` (spec frames), docs/verification.md (3a).
- **Bugs found:** T4 (i2c register byte), and the refuted advisory claim
  X1 (the UART receiver accepts a false start).

### Layer 3b: line lemmas (verif/spec/line_*.ml)

- **What is proved:** at cycle level against an adversarial waveform,
  each bit slot's sample is the bit the standard's receiver would read,
  and our transmitted waveform is what a 16550-style receiver decodes.
  Tolerances are proved at their limit and refuted just past it
  ("teeth"): UART rx ±2.8% (x16) and ±4.1% (x64), tx ±2.9%; with a maj3
  pad filter and 1-cycle glitches anywhere, ±1.7%; maj5 and glitches ≤ 2,
  ±0.5%.
- **Scope:** UART only. No other line has lemmas.
- **Evidence:** `make prove` (`spec lines`, about 21 min), docs/verification.md
  "Line lemmas".
- **Findings:** X2 (without a pad filter one glitch flips a bit or makes
  a false start).

### Layer 4: the RTL refines the ISA, per instruction

- **What is proved:** for a symbolic thread T and every input free, T's
  instruction in X does what `Bisa_step` (hw/src/bisa_step.ml) says: its
  address is the ghost next pc (or the right `~on` vector); data SRAM
  writes and channel/cond requests in X; port and cond commands, the
  taken result, a W replay, and T's flags, T, LR, `~on` entries, run state
  and error in W; T's registers in X+2. Decode is `Bisa.decode_a`'s, with
  unread fields don't-care, so a decoder that reads them is caught.
- **Method and depth:** hw/src/barrel_isa_props.ml on the chip's own
  barrel plus probes, SBY k-induction depth 6, smtbmc bitwuzla, one task
  per class: **86 classes PROVED, unbounded**; each class's cover task
  reaches its X+2 check from reset (non-vacuous). 4600 s of task time on
  GCE (r4-hwformal on dsl-v4 2a9b746).
- **Assumptions:** the host starts or stops T only with nothing of T in
  the pipeline; T's words are encodable (`Bisa_step.encodable`); bchan
  answers only a request; an `~on` fire is checked for soundness, not
  promptness. The ports, channels, condition unit and scheduler are free
  inputs here: their correctness is layer 5's.
- **Interface to layer 2:** the data semantics are one functor
  (bisa_sem.ml, by construction); the port/channel side is two readings
  of bisa.ml §1-3 (Bisa_step and isa_exec.ml), linked by review.
- **Evidence:** `make formal-isa` (verif/hw/isa.sh; on GCE:
  verif/hw/isa_grid.toml), docs/verification.md "Layer 1".
  {{TBD: re-run at the frozen RTL and the taped-out package; the run
  above is the default package before rev-tport's Bisa 5}}.
- **Bugs found:** L1-E to L1-I (five decoder bugs).

### Layer 5: block proofs (formal/*.sby)

| proof | what | method | scope |
|---|---|---|---|
| barrel.sby | the scheduler: stage valid/thread registers carry exactly what was issued and accepted; the forwarding mux against a word-level model; the slot table applies atomically at slot 0; only in-package threads issue | prove, depth 20 | full |
| tport.sby | the port against a ghost model written from tport.ml's spec: exact event times, no lost or duplicated bit, flags exactly, pin and oe, clock out, the line-code table | prove (k-induction) | **reduced instance**: 4-bit words, 3-bit timer, 2 nets, no lanes, flops in place of the silicon latches; lanes, stuffing, psel and hs1 by simulation only (single-source.md A6) |
| bchan.sby | FIFO ring pointers | prove, depth 4 | full |
| cond.sby | condition unit against its ghost | prove | reduced: prescaler tick 2, 4-bit age, 6-bit run (single-source.md A10) |
| data1p.sby | 1P data SRAM arbiter: thread requests always win; no host-write overwrite; read hit while steady (props 7/8, rev-tport 7) | prove, depth 24 | the service bound is a depth-24 property, not an unbounded guarantee |
| host_spi.sby | the host SPI target | prove | full |

- **Per package:** `make formal-pkg PKG=B` (and C) proves the props at the
  package's parameters, with one tport prop per port class (lead, uio,
  uo): 16 of 16 pass for B and for C (docs/studies/packages.md §3, at
  r4-param). {{TBD: re-run after Tport 3 / Bisa 5 (a20ccac) and the
  frozen set}}.
- **Evidence:** `make gen && make formal`; `make formal-pkg PKG=<p>`.
- **Bugs found:** the ghost models found the rev-tport bugs only once a
  reviewer stated them (R-T1 to R-T6): the ghost had copied bug 1's
  rotation and bug 4's comparison from the RTL. They are now written from
  tport.ml's section text (a20ccac). This is a lesson about ghosts, stated
  as such.

### Layer 6: gates = RTL (make eqy, verif/eqy)

- **What is proved:** the synthesised netlist is logically equivalent to
  the Hardcaml Verilog, per block (sched, bchan, the four tport classes,
  barrel with cond, bchip_noports) and for the chip top: every flop
  matched (by name, then by simulation hints, each a proof obligation),
  every partition proved (top: 62/62 partitions, 24,454 obligations,
  3,712/3,652 flops). Pad synchronisers: every pad bit reaches logic only
  through two flops on clk, on both sides.
- **Teeth:** a one-gate mutant (and2 → or2 in tport_ui) is caught.
- **Not covered:** timing, metastability, latch transparency and SRAM
  behaviour (cut at their pins, the same cells on both sides), the FSM
  re-encoding step (its check has no teeth yet: the built-in mutant also
  passed), and the flow after synthesis (CTS, resizing, hold buffers):
  only a stand-in netlist was checked through `NETLIST=`.
- **Base:** dsl-v4 13bd8af, the default package, before layer 4's decoder
  fixes and before variant-C-only. {{TBD: `make eqy NETLIST=<the
  final LibreLane netlist>` on the frozen RTL and the taped-out package}}.
- **Evidence:** `make eqy` (`MUTANT=1` for the teeth), verif/eqy/README.md.
- **Bugs found:** none in the RTL or the netlist.

### Layer 6b: silicon build = simulation build (tools/chipcheck)

- **Tested:** every e2e test's pad stimulus replayed in Icarus into three
  builds (the Cyclesim build, the silicon build with X init, the silicon
  build with random SRAM contents) with the PDK's cell and SRAM models:
  identical pad traces cycle by cycle on 7.8M cycles (default and C),
  except MISO outside the sampled bits (uninitialised SRAM preview).
  CDC, reset and latch structure checked (docs/reviews/chip.md §8-10).
- **Bugs found:** R-C1 (Cyclesim never applies reset), R-C2, R-C4 to R-C7.

### Layer 7: the chip at its pins (chip-level miters; unmerged)

- **What:** branch r4-chip (verif/e2e_hw, `make formal-chip`) builds a
  miter of the real `Bchip` running the jsc image of a board, set up by
  the e2e host sequence, against a monitor written from the standard and
  an adversarial line (drift, glitches, late pads).
- **Depth:** **bounded only**: 139-251 cycles from the board's cycle 0
  (at most the first message). No engine proved any scenario unbounded
  (pdr, rIC3 ic3: timeout or out of memory). Every mutant (one expected
  bit flipped) fails.
- **Scenarios:** uart_tx, uart_rx (with drift, glitches), spi_target reads
  and writes.
- **Bugs found:** M1 (UART receiver after a framing error), M2 (SPI
  target timing), both by the miters' random-simulation smoke runs, not by
  the solver.
- {{TBD: merge r4-chip; extend the bounds or report them as bounds}}.

### Layer 8: end to end, RTL vs interpreter (make rev)

- **What:** every board test of dsl/interp/test runs against the RTL chip
  (Cyclesim), loaded over its SPI pins with the compiled image, with the
  interpreter as the reference world (open loop). The comparator
  (dsl/src/trace.ml) checks pins within max(2, bit/8) cycles inside a
  frame, host values in order, and fails any port fault.
- **Result:** 41 of 128 test cases pass under issue rule C at 7f96095
  (2026-12-29); the default package 32/64/32 and B 32/60/36 at r4-param
  (packages.md). {{TBD: `make rev` → _build/rev/summary.md at the
  submission commit, on the taped-out package}}.
- **Not a proof:** the cases the benches run.
- **Bugs found:** most compiler bugs of rounds 2-4 (docs/flow.md §4 lists
  them by item); in this table: T-A (confirmed), H3-1 to H3-9 (through the
  held-out benches), PK1.

### Layer 9: independent oracles (verif/oracle, make oracles)

- **What:** sigrok decoders (run unmodified through our shim), cocotbext
  bus models and scapy check our waveforms and receivers; code we did
  not write. Two targets: the interpreter, and the RTL chip in closed
  loop. Random messages and timing within each standard, receiver
  tolerance sweeps past the standard, and waveform mutants that the
  checks must catch (gen checks gated at ≥ half).
- **Result (2026-12-29, r4-oracles):** on the interpreter every check
  passes or has a classified cause; every reverse check passes. On the
  RTL, UART passes everything, SPI and Ethernet RX in part; many boards
  do not run on the RTL. Two standards are not met: 10BASE-T jitter
  (±8 ns interpreter, ±10 ns RTL, against ±13.5 ns) and I2C spike
  suppression (none, against 50 ns). No oracle exists for biss, dshot,
  hdlc, sent.
- **Evidence:** `make oracles`, docs/verification-oracles.md.
- **Bugs found:** O1-O9.

### Layer 10: held-out sets (docs/studies/heldout-*.md)

- **Method:** a set is chosen to probe features the design does not
  model, sealed outside the repository with its SHA-256 recorded, then
  probed by a fresh agent that writes each protocol from its standard and
  may not change the language, compiler, checker, interpreter or
  hardware. Fixes after a probe are reported as fixed-after-seeing, and
  the next claim uses a fresh set (heldout-method.md).
- **Caveats:** the orchestrator chose the lists (mild contamination,
  accepted by the owner, 2026-12-24); sets 1 and 2 have no recorded
  hash; some set-3 timings were written from memory (heldout-3.md "Spec
  caveats").
- **Results:** overview.md §4. Set 4 is sealed and unprobed.
- **Bugs found:** H2-11, H3-1 to H3-9.

### Layer 11: fuzzing (unmerged)

- **What:** branch fuzz-dsl (tools/fuzz/dsl, f43fb79) generates random
  DSL programs (lines, frames, CRC, chars, NRZI, stuffing, waits, holds),
  runs each through the checker, the compiler and image, and the
  interpreter against the RTL on a loopback bench, and shrinks a
  mismatch to a minimal program. `repro.exe` replays each finding.
- **Bugs found:** F1-F15.
- {{TBD: merge fuzz-dsl, re-run `repro.exe` on the submission commit
  (8fe2e35, "LSB-first CRC in the reflected domain", landed 27 minutes
  after the fuzzer's last commit and may fix F4-F6), state the run's
  program count}}.

### Layer 12: adversarial reviews

Reviews by agents told to take a hostile or opposed stance, reading the
code, not the docs' summary of it:

| review | date | stance | file |
|---|---|---|---|
| council round 1 | 2026-12-24 | minimalist, programmability maximalist, verification/timing hawk | docs/studies/council-1.md |
| single-source audit | 2026-12-28 | every duplicated definition | docs/single-source.md |
| rev-arch | 2026-12-29 | hostile judge, architecture | docs/reviews/rev-arch.md |
| rev-lower | 2026-12-29 | static review of the lowering's timing switches | docs/reviews/rev-lower.md |
| rev-tport | 2026-12-29 | static RTL and proof review of the port | docs/reviews/rev-tport.md |
| rev-chip | 2026-12-29 | the chip top as silicon | docs/reviews/chip.md |
| tape-out readiness | 2026-12-29 | TT and competition requirements | docs/reviews/tapeout.md |

The rev-lower and rev-tport fixes each came with a regression test or a
simulation that shows the finding (2808249, a20ccac); the council and
rev-arch findings were design-level and were fixed as listed. Bugs found: C-H1 to C-H9,
S1-S13, R-A1 to R-A6, R-L1 to R-L7, R-T1 to R-T7, R-C1 to R-C7.

## 3. Where the layers do not meet yet

| gap | between | today | what would close it |
|---|---|---|---|
| G1 timing | ISA program ↔ RTL cycles | checker ≥ compiler (issue cost proved, op counts tested on 49 instances); compiler model vs RTL tested by e2e | a proof of barrel_time's acceptance bound against the port ghost's timing machine (single-source.md A6), and a per-node cost table asserted in the lowering (§C) |
| G2 two IR semantics | interpreter (e2e's reference) ↔ Irsem (TV's and spec's) | shared expression semantics (Ir_eval); frame/line semantics written twice | a proved refinement: Irsem's paths ⊒ interp's traces with timing erased (single-source.md A5) |
| G3 port model | TV's isa_exec ↔ Bisa_step ↔ tport RTL | data semantics one functor; port/channel side by review; TV assumes no under/over/late | prove TV's order model is an abstraction of the tport ghost when no flag is set (A6) |
| G4 condition unit in TV | cert entries ↔ cond.ml | entries checked against the IR's prescan, meaning assumed | compare each entry's mode, check Cond_net's latency claims against Cond §2 (A10) |
| G5 port proof scale | tport.sby ↔ shipped port | reduced instance; latches as flops | a parametric ghost at chip parameters |
| G6 gates | eqy ↔ the GDS | synthesis stand-in, older RTL | eqy on the final LibreLane netlist; TT's gate-level test of the barrel top (tapeout.md T2) |
| G7 chip miter depth | layer 7 ↔ "every message" | bounded, first message at most | unbounded engines, or a compositional argument from layers 2-5 |
| G8 spec induction | n messages ↔ every message | by inspection | assert the stop point's live vars against TV's cut invariant |

## 4. Bugs found, by layer

One row per finding. "Found" is the date of the commit that recorded it.
Status is at c12e72e unless stated. The ID prefixes: P protocol program,
D compiler differential, T translation validation, X spec layer, L1 ISA
refinement, S single-source audit, C council, H2/H3 held-out sets, PK
packages, O oracles, R-A/R-L/R-T/R-C reviews, M chip miter, F fuzzer.

| ID | found | layer / method | where | finding | status | evidence |
|---|---|---|---|---|---|---|
| P1 | 12-23 | 1 board tests | dsl/fanout/modbus.ml | Modbus RTU start bits and frame end (stable timer) | fixed | b85556d |
| P2 | 12-23 | 1 board tests | dshot bidir | first bit of the bidirectional reply | fixed | b85556d |
| P3 | 12-23 | 1 board tests | ps2 | ACK wait | fixed | b85556d |
| P4 | 12-23 | 1 board tests | lin | slot timing | fixed | b85556d |
| D1 | 12-24 | compiler differential (lowered vs final ISA on barrel_check) | compiler | CRC register pairs | fixed | ba64c59 |
| D2 | 12-24 | compiler differential | compiler | jtag scan period after a branch | fixed | ba64c59 |
| T1 | 12-24 | 2 TV | barrel_lower | send `field ~into` read-back (spi_ctrl) | fixed, PROVED | 5113056, 113d9b0 |
| T2 | 12-24 | 2 TV | barrel_lower | stream pairing of a one-word stream (spi_target, i2c) | fixed (Barrel_model.unpaired_channels), PROVED | 5113056 |
| T3 | 12-24 | 2 TV | barrel_lower | monitored region turned OFF before its bits are read | fixed (drain_checked) | 5113056, compile/test |
| T4 | 12-24 | 2 TV, 3a | dsl/examples/i2c.ml | register byte `monitored` where it must be `arbitration` | fixed | 5113056 |
| T5 | 12-24 | 2 TV | ISA spec | PCFG field 7 (drain) undefined | gone (rev 2 drains by IN) | docs/verification.md |
| T-A | 12-25 | 2 TV, confirmed by layer 8 (e2e) | barrel_lower | a receive loop re-runs PCFG while a repeating RX word is current: the thread blocks at the 2nd character (uart, uart_proxy, biss) | fixed | d5f2fac |
| T-B | 12-25 | 2 TV | barrel_lower | lost-arbitration handler re-sends the frame: 15 slots where the frame has 8 (i2c_node) | fixed (arb_split), PROVED | a63921a (12-28) |
| T-C | 12-25 | 2 TV (assumed away) | barrel_lower | a stream lowered to OUTC waits for its word where the DSL says an underrun sends 0s | open | docs/verification.md bug C |
| T-D | 12-25 | 2 TV (assumption) | barrel_lower | race: POP? of a word over 16 bits can go out of step by one entry (i2s audio_tx) | open | docs/verification.md bug D |
| X1 | 12-24 | 3a advisory claim, refuted | DSL `chars` | the UART receiver accepts a false start (start bit not re-checked at mid-bit) | open: DSL feature question | `frames advisory` |
| X2 | 12-25 | 3b line lemmas | pad filter | with no pad filter, a 1-cycle glitch flips a read bit or makes a false start | characterised; filters are 0 on B/C (freeze.md F10) | uart/g1, g2 |
| C-H1 | 12-24 | 12 council | compiler vs RTL | compiler emits ops the RTL lacks (watch slots, TSMP, hunt, 32-bit FIFOs) | fixed: one ISA, bdecode decodes ISA A | docs/flow.md §2, §4 |
| C-H2 | 12-24 | 12 council | RTL | no watched conditions in the RTL | fixed: condition unit | hw/src/cond.ml |
| C-H3 | 12-24 | 12 council | barrel/tport | a late or out-of-range @T silently gives a wrong delay | fixed: AT guard, sticky late (Bisa 5: exact for 5 ≤ T−w ≤ 4098) | barrel-rtl.md, a20ccac |
| C-H4 | 12-24 | 12 council | barrel | T values over 2^15 alias | fixed: sticky "T reached", t_max in the checker | barrel-rtl.md, barrel_model.ml |
| C-H5 | 12-24 | 12 council | tport | lines slower than the 12-bit timer | fixed: tick select x1/x16/x256 | tport.ml, barrel_model.ml |
| C-H6 | 12-24 | 12 council | checker | issue rate assumes evenly spaced slots | fixed in the checker: a thread is counted at its evenly spaced part | barrel_model.ml:74 |
| C-H7 | 12-24 | 12 council | checker | W replay not modelled | {{TBD: status}} | council-1.md |
| C-H8 | 12-24 | 12 council | proofs | proofs do not cover what ships | partly: layer 4 now; tport still reduced | this file §2 |
| C-H9 | 12-24 | 12 council | bdecode | unassigned opcodes run as NOP | fixed: FAIL #255 | barrel-rtl.md |
| H2-11 | 12-24 | 10 held-out set 2 | checker | receive-then-work loops not modelled: 2 unsound passes (quadrature, PDM mono) | possibly addressed by the junction check (barrel-checker.md) {{TBD: confirm}}; not re-probed | heldout-2.md, barrel-checker.md |
| H3-1 | 12-28 | 10 set 3, e2e | compiler | SNES: the RTL reads each bit one bit early (steps after a send started before its last read) | fixed (r4-h3fix): 2/2 pass | heldout-3.md "Fixes" |
| H3-2 | 12-28 | 10 set 3, e2e | compiler | S.BUS2, EnDat at 1 MHz: ui0 overruns the checker passed | open (port lookahead, freeze.md F8) | heldout-3.md |
| H3-3 | 12-28 | 10 set 3, e2e | compiler | Tamagawa: a param branch inside chars+crc goes wrong from the 2nd transaction | open | heldout-3.md |
| H3-4 | 12-28 | 10 set 3, e2e | compiler | UART RTS: `has_room ~words:4` is never false | open (FIFO threshold, freeze.md F5) | heldout-3.md |
| H3-5 | 12-28 | 10 set 3, e2e | compiler | MIDI: realtime byte interleaving | fixed (r4-h3fix) | heldout-3.md |
| H3-6 | 12-28 | 10 set 3 | checker | words estimate 1.4-2.2x the compiled count refuses programs | fixed: compiled count when the compiler is linked | heldout-3.md |
| H3-7 | 12-28 | 10 set 3, e2e | compiler/e2e | USB PD: CC never driven; TDM: first word from a later slot | open | heldout-3.md |
| H3-8 | 12-28 | 10 set 3 | checker | `chip ~copies` passes both checkers, then the image drops it | open | heldout-3.md gap 4 |
| H3-9 | 12-28 | 10 set 3 | toolchain | jsc crashes on a v2 (lang-ext) program instead of refusing it | {{TBD: status}} | heldout-3.md gap 8 |
| L1-E | 12-28 | 4 ISA refinement | bdecode | INC with aux bit 1 took the count from rs's register | fixed, regression | 5e28d68 |
| L1-F | 12-28 | 4 | bdecode | IN with aux bit 0 and nr dropped rs from the RAW mask: a late CRC/LD result was read stale | fixed, regression | 5876fb2 |
| L1-G | 12-28 | 4 | bdecode | CIN ran IN's alignment on the condition entry's word | fixed, regression | 5876fb2 |
| L1-H | 12-28 | 4 | bdecode | INS I form: rd missing from the RAW mask (merged into a stale rd) | fixed, regression | 5876fb2 |
| L1-I | 12-28 | 4 | bdecode | SEL I form always selected on Z | fixed, regression | 5876fb2 |
| S1 | 12-28 | 12 single-source audit | verif/tv/isa_exec.ml | wide CRC halves swapped in TV | fixed (bisa_sem.ml) | single-source.md 1 |
| S2 | 12-28 | 12 | barrel_check, TV | ADDC and SUBC did not chain Z (both copies agreed; their random self-test proved nothing) | fixed (bisa_sem.ml) | single-source.md 2 |
| S3 | 12-28 | 12 | bisa.ml | decode_a gave aux = 0 for I-form SEL/SET/EXT/INS/BREV; the RTL takes imm16 | fixed (`Bisa.takes_aux`) | single-source.md 3 |
| S4 | 12-28 | 12 | dsl/interp | interpreter's mux picked the last case for any selector wider than 30 bits | fixed (Ir_eval) | single-source.md 4 |
| S5 | 12-28 | 12 | verif/handbuild.py | `make prove-hand` never ran the line lemmas | fixed | f49284d |
| S6 | 12-28 | 12 | proto.ml | the checker's chip had 24 ports; the chip has 20 | fixed, pinned by test_single | d8c5989 |
| S7 | 12-28 | 12 | proto.ml (merge) | S6 again, for a package with no pin mux | fixed: `pkg.ports` | single-source.md 7 |
| S8 | 12-28 | 12 | test_barrel, e2e | host SPI gap in two copies, sclk held differently | fixed: `Host_spi_model` | single-source.md 8 |
| S9 | 12-28 | 12 | proto, barrel, image | slot-entry rule (7 vs 8) in three places | fixed: `Pkg.slot_entries` | single-source.md 9 |
| S10 | 12-28 | 12 | verif/oracle | a fourth, sed-made copy of the board tests | deleted | single-source.md 10 |
| S11 | 12-28 | 12 | barrel_image | ready cycle walked issue rule A while the chip runs C; a cut walk hid a late first item (stx) | fixed for C; open: a loop-aware bound | single-source.md 11 |
| S12 | 12-29 | 12 (= R-A3, R-A4) | barrel_image, combos | code shared by process name: a second placement would run the first one's pins; combo table counted one copy | fixed (`Barrel.code_key`); open: combos repeating one instance on the same pins | 2ada42a, single-source.md 12 |
| S13 | 12-29 | 12 (= R-A5) | bisa.ml | undefined opcodes: decode_a raised, the RTL runs FAIL #255 | fixed | 783f8cf |
| PK1 | 12-28 | 8 e2e on packages | barrel_image | stuffing/stx: first bit 123 cycles late; the ready cycle does not bound the bit-stuffing work before the first OUT | open (see S11) | packages.md §1 |
| O1 | 12-28 | 9 oracles (eth jitter sweep, reverse ethernet) | dsl/interp | Manchester receive took the first edge ≥ 3p/4 rounded down; the RTL used 3p/4 + 1: reference and chip disagreed | fixed (`manchester_gap`); jitter limit < ±2 ns → ±8 ns | ce0b591 |
| O2 | 12-28 | 9 (DMX MAB sweep) | dsl/fanout/dmx512.ml | a MAB of exactly 8 µs (the minimum) counted as short | fixed | ce0b591 |
| O3 | 12-28 | 9 (RTL ethernet sweep) | e2e/rtl.ml | packed pops lost every other byte when requested faster than served | fixed | ce0b591 |
| O4 | 12-28 | 9 | oracle test model | ethernet generator queued a 1514-byte frame behind others | fixed | verification-oracles.md 4 |
| O5 | 12-28 | 9 | oracle classification | sigrok CAN misframes after a remote frame with DLC > 0 | classified as oracle limitation | verification-oracles.md 5 |
| O6 | 12-28 | 9 (ws2812 gen, interp and RTL) | DSL `fail` semantics | on an underrun the last bit is cut to ~500 ns: the last LED's colour is off | open, owner | verification-oracles.md 6 |
| O7 | 12-28 | 9 | oracle test model | dali scenario ended before the controller reported | fixed | verification-oracles.md 7 |
| O8 | 12-28 | 9 (RTL spi sweep) | compiler/image | below an SCK period of ~30 cycles the RTL spi_target loses bits; the checker reports slots > 8 but the image still builds and runs | open | verification-oracles.md 8 |
| O9 | 12-28 | 9 | compiler | RTL i2c_node FAILs with no bus activity (T-B) | {{TBD: re-run after a63921a}} | verification-oracles.md 9 |
| R-A1 | 12-29 | 12 rev-arch | Makefile, generators | every generator defaulted to issue rule A, images were built for C; nothing recorded the variant | fixed: variant C only | 226b18d |
| R-A2 | 12-29 | 12 rev-arch | bchip/bhost | no silicon ID: an image for another package would load and run wrong | fixed: chip ID register, checked by the host (Bhost 9) | 429ff96 |
| R-A3 | 12-29 | 12 rev-arch | barrel_image | = S12 | fixed | 2808249 |
| R-A4 | 12-29 | 12 rev-arch | compile/barrel.ml combos | "8 uart tx" is 8 threads on one pin: combo fit overstates capacity | open | rev-arch.md D4 |
| R-A5 | 12-29 | 12 rev-arch | bisa.ml | = S13 | fixed | 783f8cf |
| R-A6 | 12-29 | 12 rev-arch | docs | stale doc claims (default A, opcode list, DRV level, Bisa version) | fixed in barrel-rtl.md | docs/barrel-rtl.md |
| R-L1 | 12-29 | 12 rev-lower | barrel_lower | ELAPSED_ANCHOR: two elapsed waits on one var overwrite the anchor | fixed, regression | 2808249 |
| R-L2 | 12-29 | 12 rev-lower | barrel_lower | elapsed not written on a timeout path / jumping handler | fixed | 2808249 |
| R-L3 | 12-29 | 12 rev-lower | barrel_lower | ARMED/SELF_ARM: an armed RX item on a line we clock clocks bytes forever | fixed | 2808249 |
| R-L4 | 12-29 | 12 rev-lower | barrel_lower | WIDE_ELAPSED: 24-bit saturation skipped | fixed | 2808249 |
| R-L5 | 12-29 | 12 rev-lower | barrel_lower | TABLE: a pulse line's NRZI coding lost; tick from the wrong phases (14464 for 5000) | fixed | 2808249 |
| R-L6 | 12-29 | 12 rev-lower | barrel_image | first-start reorder moved a last writer ahead of a kept one | fixed (no live instance) | 2808249 |
| R-L7 | 12-29 | 12 rev-lower | barrel_image | SPARE: OUTC not counted as a frame in both gates | fixed (dormant) | 2808249 |
| R-T1 | 12-29 | 12 rev-tport | tport.ml, tport_props | repeating TX word rotates the whole register into the result | fixed by contract: legal at n = 16 only, no keep/arb (Tport 3); image builder rejects others | a20ccac |
| R-T2 | 12-29 | 12 rev-tport | tport.ml | lanes + open drain: IO1-3 drive high | fixed: lanes never drive under od; lowering rejects it | a20ccac |
| R-T3 | 12-29 | 12 rev-tport | tport.ml | a queued start-on-edge RX word starts without its edge | fixed | a20ccac |
| R-T4 | 12-29 | 12 rev-tport | tport.ml | phantom timestamp after a mode write | fixed | a20ccac |
| R-T5 | 12-29 | 12 rev-tport | tport/barrel | AT with T = w+4 passes the guard but lands late | fixed: Bisa 5 (exact from T − w = 5; 4 marked late) | a20ccac |
| R-T6 | 12-29 | 12 rev-tport | tport contract | clocked RX: a sample coinciding with hold expiry is skipped | documented contract; DSL keeps it | a20ccac |
| R-T7 | 12-29 | 12 rev-tport | data1p | host write replaces a pending one; read miss returns old q (outside the contract; props did not check) | props 7/8 added, depth 24 | a20ccac, formal/data1p.sby |
| R-C1 | 12-29 | 6b rev-chip | e2e/hw tests | Cyclesim never applies bchip's reset: no test runs with reset applied; the slot counter runs 3 cycles ahead of silicon | open (benign while every reset value is 0) | chip.md 1 |
| R-C2 | 12-29 | 6b rev-chip | bchip (2P) | same-address collisions on the 2P data SRAM are undefined on silicon | n/a to B/C (1P); must for any 2P package | chip.md 2 |
| R-C4 | 12-29 | 6b rev-chip | bchip | uo pads drive 0 from reset until the boot runs (a break on idle-high lines) | deferred: pin rule (freeze.md R4) | chip.md 4 |
| R-C5 | 12-29 | 6b rev-chip | host_spi | torn host reads of live registers | planned, tier 1 (freeze.md R5) | chip.md 5 |
| R-C6 | 12-29 | 6b rev-chip | tport/bchip | static hazard on an open-drain oe: a sub-ns low pulse possible | planned, tier 1 (freeze.md R6') | chip.md 6 |
| R-C7 | 12-29 | 6b rev-chip | hw/barrel_area.sh | the quoted longest path leaves out latch endpoints | open (no violation found) | chip.md 7 |
| M1 | 12-29 | 7 chip miter smoke (unmerged) | RTL or compiled timing | UART receiver decodes the wrong word after a framing error with 8-19 idle cycles; interpreter right | open, root cause not isolated | r4-chip verif/e2e_hw/README.md |
| M2 | 12-29 | 7 (unmerged) | compiler | SPI target needs ≥ ~16 cycles CS→SCK (interpreter 6) and releases MISO ~11 cycles late | open, known | r4-chip README |
| F1 | 12-29 | 11 fuzzer (unmerged) | compiler | hold after a send timed from the send's queueing, not its end | fixed (r4-h3e1) | 8bfabfd |
| F2 | 12-29 | 11 | compiler | hold between two sends: pin not released, second frame early | {{TBD: re-run}} | fuzz-dsl repro.ml |
| F3 | 12-29 | 11 | compiler | a 1-bit first item alone: the receiver's port overruns | {{TBD}} | repro.ml |
| F4-F6 | 12-29 | 11 | compiler | CRC on an LSB-first line: sent bit-reversed, non-palindromic init wrong, a correct CRC refused | {{TBD: may be fixed by 8fe2e35}} | repro.ml |
| F7 | 12-29 | 11 | compiler | CRC over a constant item computes the CRC of nothing | {{TBD}} | repro.ml |
| F8 | 12-29 | 11 | compiler | parity over a constant item: parity of nothing | {{TBD}} | repro.ml |
| F9 | 12-29 | 11 | checker vs compiler | a wait on channel-or-pin: the checker accepts, the compiler refuses | {{TBD}} | repro.ml |
| F10 | 12-29 | 11 | checker vs image | stuffed after parity: the checker accepts, the image refuses (slots > 8) | {{TBD}} | repro.ml |
| F11-F12 | 12-29 | 11 | compiler | a negated edge condition (`~: rises`) waits on the edge's sticky flag | {{TBD}} | repro.ml |
| F13 | 12-29 | 11 | compiler | chars on an MSB-first line sent LSB first | {{TBD}} | repro.ml |
| F14 | 12-29 | 11 | compiler | chars on an NRZI line sent as plain NRZ; NRZI after a 1-bit field starts from a stale level | {{TBD}} | repro.ml |
| F15 | 12-29 | 11 | compiler | `field ~bits:5` on an MSB-first line sends the low bits | {{TBD}} | repro.ml |

Counts: 104 rows, 107 findings (F4-F6 and F11-F12 are 3 and 2), 105
distinct (S12 = R-A3, S13 = R-A5). By the layer or method that found
them: translation validation and the spec layer 11, ISA refinement 5,
board tests and the compiler differential 6, held-out sets 10, e2e on
packages 1, oracles 9, chip-miter simulation 2 (unmerged), fuzzer 15
(unmerged), council 9, single-source audit 13, the rev-* reviews 26.
{{TBD: recount at the submission commit, with the merged branches}}.

What the table says about the method: the layers catch different
things. TV found compiler bugs in order and content; the ISA refinement
found decoder bugs the compiler never exercised; the single-source audit
found that a differential self-test between two hand copies proved
nothing (S2); the oracles found the reference itself wrong (O1); and the
reviews found the bugs a ghost model had copied from the RTL (R-T1,
R-T4). Timing bugs were found only by e2e, the oracles, the chip miter's
simulations and the fuzzer, never by a proof: that is gap G1.

## 5. Reproducing

| layer | command | output |
|---|---|---|
| 0, 1 | `dune test` | per test |
| T | `dune test compile/test` (test_single), xcheck | |
| 2, 3a, 3b | `make prove` (`make prove-hand` without dune) | tv / spec reports |
| 2 (all boards) | `JS_TV_MAX_PATHS=2000 verif/tvall.sh CERTS 300 6` | per instance |
| 4 | `make formal-isa` (GCE: verif/hw/isa_grid.toml) | _build/formal-isa/results.md |
| 5 | `make gen && make formal`; `make formal-pkg PKG=<p>` | sby logs |
| 6 | `make eqy [MUTANT=1] [NETLIST=...]` | _eqy/results.txt |
| 6b | tools/chipcheck/check.sh, xsim.sh, gce.sh | docs/reviews/chip.md |
| 7 | `make formal-chip` (branch r4-chip) | verif/e2e_hw results |
| 8 | `make rev` | _build/rev/summary.md |
| 9 | `make oracles` | verif/oracle/out/results.md |
| 11 | `repro.exe` (branch fuzz-dsl) | per case |

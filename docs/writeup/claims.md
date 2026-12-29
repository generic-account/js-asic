# Claims and evidence

Statuses below are from before round 4 in many rows (e.g. V4 "0/29",
V7 "planned": layer 1 is now proved). verification-chain.md has the
current per-layer statement at c12e72e; re-status this table from it at
the submission commit.

Every claim draft.md makes. Status:
- **proven**: an SBY proof passes;
- **tested**: tests or a differential check pass;
- **measured**: a tool number (synthesis, STA, compiler count), not a
  correctness result;
- **planned**: not built;
- **open**: a claim we would like to make that the evidence contradicts or
  does not yet support;
- **deleted in r4**: history: the row compares issue variants A and B, deleted
  in r4 (variant C only, docs/single-source.md). It stands as measured
  then; for C, re-run the evidence.

The commit is the one where the evidence landed. Re-run each one at the
submission commit.

## Architecture

| # | claim | evidence | status |
|---|---|---|---|
| A1 | 8 threads share one 4-stage F/D/X/W pipeline through an 8-entry slot table | hw/src/barrel.ml; test_barrel.ml "two programs over SPI, then the slot table", "a thread owning all 8 slots" (6c7d4d0) | tested |
| A2 | The slot table applies atomically at the next slot-0 cycle | formal/barrel.sby (barrel_props.ml) | proven |
| A3 | Rule A: no two ops of a thread in flight | barrel.sby | proven |
| A4 | B/C: the stage valid/thread registers carry exactly what was issued and accepted; C's forwarding mux matches a word-level model | barrel.sby (7644d2b) | deleted in r4 (was: proven) |
| A5 | Every issue follows the separation rule shared by the RTL, compiler and checker, for any table | test_barrel.ml "issue timing follows the slot rule for any table", "random programs: the same results on A, B, C; every issue as the rule", exact-gap tests (7644d2b); dsl/src/barrel_model.ml | tested |
| A6 | A thread's timing never depends on other threads | follows from A2-A5 plus "a blocked op keeps its slot" (barrel.ml); no proof states it as a non-interference property | tested (per-thread proof planned) |
| A7 | The port meets its contract: exact event times, no lost or duplicated bits, the flags exactly, pins and oe | formal/tport.sby, k-induction against a reference model (4ad2ea8), **at d=4, w=3, lanes off, sim storage** | proven (reduced parameters); shipped parameters open |
| A8 | A late thread never corrupts bits; it sets a sticky flag | tport.ml §3, tport.sby | proven (same caveat) |
| A9 | @T puts the next item's first level on the pin at exactly T | test_barrel.ml "UART transmit at T, loopback receive (chars), cycle-exact" (8362581) | tested; no range or idle guard (council-1 H3) |
| A10 | Manchester at 3 cycles a half-bit on 2 slots (10BASE-T) | test_barrel.ml Manchester test | tested |
| A11 | An item refused in W replays with no lost item | test_barrel.ml "an item refused in W replays" | tested |
| A12 | clocked_by receive (SPI target mode 0) from pins | test_barrel.ml | tested |
| A13 | FIFO channels: ring pointers correct | formal/bchan.sby (6c7d4d0) | proven |
| A14 | Host SPI target and pin sharing correct | formal/host_spi.sby, pin_share.sby | proven |
| A15 | A chip-wide condition unit provides the DSL's watched conditions | none; RTL has only "pin low" (bdecode.ml); council-1 | **planned** (needed by i2c target, CAN idle, eth10, USB SE0) |
| A16 | Timing guards, prescaler, faulting opcodes | council-1, owner decision | planned |
| A17 | 4 chip-wide nets, a 2-flop synchroniser on every pad, the same readback timing on every pin | bchip.ml (8362581) | tested (chip tests) |
| A18 | The barrel replaces ~357k µm² per extra process with ~39k per extra thread | barrel-study.md §5 (toy-RTL estimate); area-gap measurements | measured (estimate ±30%) |

## DSL, compiler, checker

| # | claim | evidence | status |
|---|---|---|---|
| C1 | 28 boards / 49 instances / 35 distinct programs build under the barrel target | `make rev` check step; jsc | tested [TBD count at submission] |
| C2 | Pin deadlines are derived from the line description with no annotations | dsl/src/barrel_model.ml, docs/studies/barrel-checker.md "Rules" | tested (implemented and exercised); **not proven sound** |
| C3 | The checker computes the fewest slots per process and the chip fit | barrel-checker.md; dsl/neg/neg.ml `barrel:` cases | tested |
| C4 | "Decision too fast" errors name the slots or speed that would fit | barrel_model.ml; neg cases; can_node under A | tested |
| C5 | Checker ≥ compiler on every resource for all 49 instances, on A, B and C | xcheck/xcheck.ml (647c526; 0 broken at 7644d2b) | deleted in r4 (was: tested) |
| C6 | Every instance fits 1024 program words; 8,380 words over 35 programs (−25%) | jsc -target barrel-a (ba64c59) | measured, **for bisa's study machine, not tport** |
| C7 | 46/48/49 instances (A/B/C) fit ≤ 8 slots at top speed in the compiler; 42/43/43 in the checker | barrel-checker.md table (7644d2b) | deleted in r4 (was: measured (models)) |
| C8 | The receive split makes spi_target 1 slot at 6 MHz (from >8); jtag 1 slot; swd 4 | barrel-isa-ab.md §3 (ba64c59) | measured (compiler model) |
| C9 | The optimiser and outliner preserve behaviour | compile/barrel_check.ml: lowered vs final code on an ISA A interpreter, 24 seeded input streams, every entry, all 49 instances | tested (differential, not validation) |
| C10 | Per-program translation validation | none | planned |
| C11 | ISA A over B: B is 0.76x the words but 1.49x the bits, lowers slots in 3/49, fits fewer combos at equal bits | barrel-isa-ab.md (a3fcb23, ba64c59) | measured |
| C12 | Encoders/decoders round-trip every word of all 49 programs on both ISAs | jsc, compile/test/test_barrel.ml | tested |
| C13 | Build-time rejection of mistakes the types miss | dsl/neg/neg.ml | tested |
| C14 | "Proven pin deadlines" | the checker is bounded against the compiler (C5), but the deadlines are not proven, and there are known holes: run-length timing (minimal-changes §1), receive-then-work loops (heldout-2 gap 11), @T range, T aliasing, 12-bit phases, uneven slots, replay (council-1 H3-H7) | **open: do not claim** |
| C15 | The compiled code targets the silicon | compiler emits bisa ops the RTL lacks (watch slots, TSMP, hunt, 32-bit FIFOs; council-1 H1) | **open: false today** |

## Verification and end-to-end

| # | claim | evidence | status |
|---|---|---|---|
| V1 | A cycle-accurate reference interpreter; board tests against partners with hand-worked cycles; 559 checks over 28 boards | dsl/interp, dsl/interp/test (9e1096f) | tested [TBD current count] |
| V2 | Loopback round trips for UART, SPI, I2C, CAN (arbitration), 1-Wire | d058418 | tested |
| V3 | The interpreter found protocol bugs in our programs (Modbus, DShot bidir, PS/2, LIN) | b85556d | tested |
| V4 | End-to-end: compiled images run on the RTL chip over SPI and match the interpreter | e2e/, tools/rev/e2e.sh (8e66db1): **0/29**, decoder is not ISA A | **open** [TBD] |
| V5 | The load and host path works on the RTL | e2e ISA probe in bdecode's encoding passes (8e66db1) | tested |
| V6 | A revision verdict gates tape-out | docs/flow.md, tools/rev/summary.py | tested (pipeline runs; verdict "not a revision") |
| V7 | Per-instruction RTL vs ISA, any program | none | planned |
| V8 | Spec monitors under an adversarial line model (drift, glitch, collision) | none | planned |
| V9 | Interpreter jitter mode | none (minimal-changes M1) | planned |
| V10 | Gates vs RTL (gate-level sim, eqy) | none for the barrel; TT action runs GL on the placeholder | planned |
| V11 | Independent oracles (sigrok, cocotb bus models) | none; test/ covers the placeholder top | planned |
| V12 | The earlier engine matched the interpreter on 69 board tests to 400k cycles | cosim/ (bab64b6) | tested (old engine; history only) |
| V13 | 11 SBY proofs pass | `make formal` | proven [TBD: say which apply to the barrel top: tport, barrel, bchan, host_spi, pin_share (+fifo, crc if used)] |

## Protocols and held-out

| # | claim | evidence | status |
|---|---|---|---|
| P1 | Protocols shown, with speeds (draft §7 table) | xcheck -table, jsc (model) | measured (models); e2e open |
| P2 | Combos: 7 of 13 fit at 1024 words | barrel-isa-ab.md §4 | measured (study machine) |
| H1 | Held-out set 2: 16 protocols expressible, all interpreter benches pass, 12/16 at standard speed on the checker | docs/studies/heldout-2.md, .hub/tmp/heldout/results_*.md (6882734) | tested (interpreter) + measured (checker); 2 passes unsound |
| H2 | No set-2 gap is in the ISA; at most 5 in port hardware | heldout-2.md "Frozen-layer summary" | tested (analysis) |
| H3 | Held-out set 1: 13 protocols; gaps closed by 10 general mechanisms | docs/studies/minimal-changes.md | **analysis only**; sources and per-protocol results not in the repo |
| H4 | The sets were sealed from the design work | job worktrees ("sources stayed in the job's worktree") | **open**: no written procedure, no hashes |
| H5 | Held-out set 3 on the frozen RTL | none | planned |
| H6 | Gaps are fixed only by general mechanisms | minimal-changes.md §6, council-1.md | tested (design review); implementation planned |

## Area, timing, layout

| # | claim | evidence | status |
|---|---|---|---|
| L1 | bchip cells 425k µm² (A), 59.5% of the 1.208 mm² core with both SRAMs | hw/barrel_area.sh, barrel-rtl.md (7644d2b) | measured pre-layout |
| L2 | Longest path 6.61 ns (A), 8.13 (B), 8.45 (C) against 16.67 ns | OpenSTA typ, no wires | measured pre-layout |
| L3 | Floorplan with the real ports: pdngen clean, VPWR/VGND connected | barrel-rtl.md "Memories" | measured |
| L4 | The design routes, meets 60 MHz post-route, and passes TT precheck | none for the barrel | **planned** (`make pnr`) |
| L5 | A port costs 8.2-9.7k µm²; 20 ports + synchronisers 164k | barrel_area.sh | measured |

## Related work and novelty

| # | claim | evidence | status |
|---|---|---|---|
| N1 | Deadlines derived from the protocol description, plus slot allocation and chip fit, are not done by XTA or others we know | prior-art.md §3, §5 | literature review |
| N2 | "Decision too fast" as a named diagnosis | prior-art.md §5 | literature review |
| N3 | Generic readback/arbitration in a programmable port | prior-art.md §5 says "check this claim again" | **open: re-check** |
| N4 | The whole verification chain per program on a taped-out engine | depends on V4, V7, V8, C10, L4 | **open** |
| N5 | One description → cycle-exact program + fit + composition without interference proof | C2, C3, A6 | tested in models; e2e open |

## Summary

| status | count | claims |
|---|---:|---|
| proven | 8 | A2-A4, A7-A8 (reduced port parameters), A13-A14, V13 |
| tested | 26 | A1, A5-A6, A9-A12, A17; C1-C5, C9, C12-C13; V1-V3, V5-V6, V12; H1-H2, H6; N5 |
| measured | 11 | A18; C6-C8, C11; P1-P2; L1-L3, L5 (pre-layout, and for the study machine where noted) |
| planned | 10 | A15-A16; C10; V7-V11; H5; L4 |
| open | 7 | C14, C15, V4, H3, H4, N3, N4 (and A7 at the shipped parameters) |
| literature review | 2 | N1, N2 |
| total | 64 | |

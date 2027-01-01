# Single source (round 4)

**History:** the round-4 audit. Most files it names (dsl/src,
dsl/interp, jsc, verif/tv, xcheck, barrel_model, barrel_time,
verif/handbuild.py) were removed at W10c (2a9cbf0). The rule stands.

The rule: nothing is defined in more than one place with room to
diverge. Each semantics has one executable definition, and every other
copy is one of three things:

- **generated** from that definition;
- **proved** equal to it, or proved to refine it (formal, not sampled);
- **deleted**.

A differential test is not an end state. Here it is only a smoke check
on top of one of the three.

The table lists every duplicated definition found in the audit at
dsl-v4 13bd8af (file:line refer to that commit). For each copy it gives
how the copies are linked today, the risk, the chosen single source, the
mechanism, and the state on branch r4-single.

Link today:

- `shared` — one module is imported;
- `gen` — generated;
- `proved` — formal;
- `test` — a sampled differential or unit test;
- `none` — nothing links them.

## Findings: bugs the duplication hid

Each was a place where two copies disagreed and nothing noticed. Findings 1-3
are fixed by collapsing the copies into hw/src/bisa_sem.ml, and
compile/test/test_bisa_sem.ml has a regression test for each. Finding 4
is fixed by Ir_eval.

1. **Wide CRC halves swapped in TV.** verif/tv/isa_exec.ml:290 built a
   wide CRC's state as `r(rd) : r(rd+1)`, so rd was the high half. The
   RTL, Bisa section 1 ("the odd register the high half") and
   barrel_lower all put the high half in rd+1. The proved boards have no
   wide CRC, so no proof result changed.
2. **ADDC and SUBC did not chain Z in barrel_check** (or in TV's copy,
   which was translated from it case for case). The ISA text and the RTL
   chain Z for ADDC, SUBC and CMPC. Both copies agreed, and the random
   selftest between them passed, so the selftest proved nothing.
3. **The I form of SEL, SET, EXT, INS and BREV.** `Bisa.decode_a` gave
   aux = 0, but the RTL takes imm16 as the aux. The encoder refused an
   I-form aux, and the compiler only emits the R form. The rule is now
   written into bisa.ml section 3 (`Bisa.takes_aux`): aux is word bits
   15:0 in both forms, decode_a gives aux = imm16, and encode_a requires
   it. The RTL was right; decode_a was the bug.
4. **Interp's mux on a wide selector.** dsl/interp/interp.ml:199 picked
   the last case for any selector wider than 30 bits, whatever its
   value. Irsem picked the case by value. Ir_eval now has one rule:
   Hardcaml's mux.
5. **`make prove-hand` never ran the spec lines layer.**
   verif/handbuild.py:182 linked frames_main.ml and spec_main.ml into one
   spec.exe, and frames_main exits first. Dune builds them as two
   executables. Fixed (f49284d): handbuild builds spec.exe without
   frames_main.
6. **The checker's chip had 24 ports, the chip has 20.**
   dsl/src/proto.ml's `Barrel.ports` said 24; Bisa, Barrel and Cond say
   20, so the checker accepted boards that cannot be placed. Fixed
   (d8c5989). compile/test/test_single.ml now pins every chip figure the
   checker repeats to hw/src's value, and dsl/neg's ports case is at 20.
7. **Finding 6 again, in the merge of dsl-v4 (r4-param).** proto.ml's
   Barrel took 24 ports for a package with no pin mux. It now takes
   `pkg.ports` from hw/pkg/pkg.ml, and test_single pins it under every
   package (below).
8. **The host SPI gap in two copies.** dsl-v4's test_barrel had its own
   SPI waveform with the one-port data SRAM's gap, and held sclk high
   during the gap. Host_spi_model.wave holds it low. The gap is now
   `Host_spi_model.host_gap` (16 for One_port, 0 for Two_port). Bhost,
   e2e/rtl.ml, hw/test/test_barrel and hw/test_pkg all use the one wave.
9. **The slot-entry rule in three places.** The rule is 7 entries with a
   one-port data SRAM and 8 with a two-port one. It was in proto.ml,
   barrel.ml (group_fit) and barrel_image. It is now
   `Chip_pkg.Pkg.slot_entries`.
10. **A fourth copy of the board tests.** verif/oracle/prep_tests.sh made
    it with sed. It is deleted: the oracle builds dsl/interp/test's files
    through dune copy_files, with its own dut.ml, the same way e2e does.
11. **The image's ready cycle used variant A's issue model.** dsl-v4's
    barrel_image walked `R.issue_start R.A` while the chip runs C. A's
    slower count hid a cut walk: paths were cut at 64 ops, and stuffing's
    sender reaches its first OUT after about 110 (declared 141 under C,
    first item in X at 256; e2e stx failed). The walk now uses C, the only
    model, and its paths run to 256 ops. A loop's passes are not known
    there, so the ready cycle is an estimate, not a bound. Open: a
    loop-aware bound.
12. **The code-copy rule in two places (rev-arch D3, D4).** The image
    shared a process's code by its name, when it had no channels and no
    condition entries. The combo table counted one copy per process,
    whatever the process used. They disagreed: the table counted 8 x can
    at 31k bits, but the image makes 8 copies, 251k bits. The image's
    rule was also wrong: port numbers and soft flags are in the code, so
    a second placement of a param-only process on other pins would have
    run the first one's code on the first one's pins. No board does this
    today, and every image is byte-identical before and after the fix.
    The rule is now `Barrel.code_key`, used by both: code that is equal
    op for op, with equal LDX tables and no channels, entries or flags,
    is shared. Open: combos that repeat one instance (8 uart tx, 8 x can,
    8 x usb) put the copies on the same pins. Their images "fit", but
    such a board cannot be placed. Making them real needs per-copy pins
    in compile/barrel.ml's combos (owner's call, packages.md's fit
    column).
13. **Undefined opcodes in two definitions (rev-arch D5).**
    `Bisa.decode_a` raised, while the RTL (bdecode) runs FAIL #255.
    decode_a now gives such a word as `Fail {e = fail_undef}`, from the
    same `Bisa.defined_opcode` bdecode reads. test_barrel checks that
    decode_a and defined_opcode agree on all 64 opcodes, next to the RTL
    run of each undefined class.

## A. Semantics

| # | item | copies (file:line) | link today | risk | single source | mechanism | state |
|---|---|---|---|---|---|---|---|
| A1 | ISA A data semantics (ALU, flags, cc, CRC, B*I, DBNZ, OUT word, IN alignment) | RTL hw/src/barrel.ml (ALU/CRC datapath, crc_steps); compile/barrel_check.ml:57-150 (interpreter); verif/tv/isa_sem.ml:37-130 (symbolic); verif/tv/isa_exec.ml:202-265,442-450 (count, wire, align, B*I, DBNZ) | test (isa_sem selftest vs barrel_check, random); none to the RTL | high (findings 1-3) | **hw/src/bisa_sem.ml**: `Make (C : Comb.S)`; every operand is a domain value, so the instruction word can be symbolic | **gen** (instances): barrel_check = Make(Bits); TV = Make(Smt_comb) (verif/lib/smt_comb.ml); RTL: **prove** barrel.ml refines Make(Signal), per instruction (branch r4-hwformal) | done for barrel_check and TV; the selftest is deleted; the RTL proof is r4-hwformal's |
| A2 | ISA A encoding | hw/src/bisa.ml encode_a/decode_a; hw/src/bdecode.ml (RTL decoder, from Bisa.F fields) | shared (field constants); round-trip test in compile/barrel.ml | med (finding 3) | bisa.ml | bdecode takes every field from Bisa.F (shared); decode_a vs bdecode: **prove** in r4-hwformal's per-instruction proof (its decode is the word's); round trip of every ALU form: test_bisa_sem | decode_a fixed; the proof is r4-hwformal's |
| A3 | ISA B (64-bit pairs, a study) | bisa.ml:153-175,641-664; compile/barrel_code.ml layout_b; barrel_time `B`; compile/barrel.ml roundtrip_b; test_barrel "on A and B"; xcheck; barrel_model | none (not built in hardware) | med (a second ISA kept in step by hand) | ISA A only | **delete** | done (984a5a2): bisa.ml's B section and encoder, barrel_code's scheduler, barrel_time's/barrel.ml's isa parameter, jsc's barrel-b. jsc -v output byte-identical |
| A4 | IR expression semantics | dsl/interp/interp.ml:184-239 (eval, plus a second `cond` fast path for 1-bit conditions); verif/lib/irsem.ml:181-240 (eval over Smt) | none | med (finding 4) | **dsl/src/ir_eval.ml**: `Make (C : Comb.S)`; the leaves (vars, pins, stables, channel levels) belong to each instance | **gen** (instances): interp = Make(Bits), Irsem = Make(Smt_comb); interp's `cond` fast path deleted (cond = eval) | done |
| A5 | IR frame / line semantics (bit slots, NRZI, stuffing, chars, CRC feed, monitors, arbitration) | interp.ml:557-1300 (cycle-accurate); irsem.ml:267-600 (order-level, symbolic); verif/spec/line_kit.ml:213-270 (period receiver again in SMT) | none (e2e compares the RTL with interp; TV compares ISA with Irsem) | **high** | interp is the reference (common.md) | an intentional abstraction (time → order), so it must be a **proved refinement**: Irsem's event paths ⊒ interp's traces with timing erased. Proposal: write interp's per-bit layer (crc_step, stuff_after, char_end, code/decode bit) as an Ir_eval-style functor shared by both. The cycle layer stays interp's. Then only the order abstraction needs a proof | open: needs a design. interp is 1.8k lines, and r4-lang and r4-tv are editing both files. The read point (A11) is shared |
| A6 | Timed port semantics | RTL hw/src/tport.ml:836-1505; ghost tport_props.ml; TV's port model isa_exec.ml:143-265,400-437 (rep, drop after a loss, PCFG blocking, PSTAT layout); compile/barrel_time.ml:139-400 (timing: pipe 4, accept 2, sync 3); barrel_model.ml:147-173,1908-2055 (checker's) | ghost: **proved** vs RTL (small instance; lanes by sim only); TV model: none; timing: xcheck (bound, sampled over 49 instances) | **high**: TV assumes under/over/late = 0, which nothing proves | tport.ml, with tport_props as the proved spec | TV's order model: **prove** it is an abstraction of the ghost (an SBY property: with no under/over/late the result sequence equals the order-level model). Timing contract: **prove** barrel_time.simulate's acceptance bound against the ghost's timing machine | done (r5-w2): tport_props' ghost is `Port_spec.Make (Signal)` itself (`step_ev`: the spec's events), no cycle machine of its own; the code table and Manchester are deleted (r5 W3, tport 5); W3 drops the x15-off assumption: the coder, until (x9), Follow and F8 are proved through Port_spec, the bank a free input held constant from reset. Before that, partly done (r4-cert2-port): `hw/src/tport_contract.ml` is the contract's one executable definition (Comb.S functor): start / due / txr again / bit change and read times / a, b as w-bit counts / es hunt start / deposit, rxv, over / readback, loss, dropped pending item / PSTAT word. tport_props' ghost computes txr, flags, loss and its phase lengths through it and checks the plain timer's event times against it (timing_0..5, k-induction at depth 3 and the default 20); Bisa_step's PSTAT, isa_exec's readback/loss/PSTAT and cv's port model call it; `accept` moved to hw/pkg/pkg.ml (Barrel_model reads it). Still the ghost's own: the cycle-level machine (queue places, timer, code table, Manchester, ck, resync, hunt), which the contract's time functions are checked against; isa_exec's order-level reading (results queue, rep, PCFG blocking) and its "under/over/late = 0" assumption; pipe/sync (barrel side, A8) |
| A7 | Port timing constants (pipe, accept, sync, tick table, at_max, phase_max) | barrel_time.ml:139-141; barrel_model.ml:147-172; cond_net.ml:61-65 (ticks) | none (equal today) | med | barrel_model (protodsl), until a dependency-free constants library exists | **delete** barrel_time's copies (use R.pipe etc.). The checker's ticks and phase_max: **pinned** to tport/cond by test_single. That is an equality of constants, checked in full, not sampled | done (d8c5989) |
| A8 | Issue rule (variants A, B, C) | hw/src/barrel.ml (Sched/Hz per variant), barrel_props.ml; dsl/src/barrel_model.ml separation/slot_gap; barrel_time facts; hw/test/test_barrel.ml's own model | shared (Barrel_model.separation used by the compiler and checker); RTL vs rule: test (test_barrel random programs) | med | variant C only (owner decision) | **delete** A and B, and BARREL_VARIANT. RTL vs rule: **prove** (barrel.sby has the scheduler; the per-op issue rule is r4-hwformal's) | done (merged r4-single-c: 226b18d, d6af159; Bhost 7). make formal 12 PASS. e2e 34 → 33 pass (dshot/quad now SKIP: slot entries 16 > 8, an image slot-choice policy question for the owner); d6af159 fixes the one real regression C exposed (monitored_held). Owner decisions: dshot/quad fall back to their transfers' own slot counts when the thread is late between transfers (barrel_image; both fit again). The drain's other branch (a region that ends in its own IN, `field ~into`) has a regression test: t_paths monitored_into, which runs in the interpreter and in e2e. claims.md A4/C5/C7 are kept as history and marked "deleted in r4". Bhost 8 (below) Issue rule proved (r4-cert2-issue): the rule's core, `separation`, is one functor (hw/pkg/issue_rule.ml, over bool/int and over Hardcaml signals); Barrel_model.separation is its int instance (jsc output, images, @compile/test, @dsl/runtest unchanged). make formal-isa task ISSUE (hw/src/barrel_isa_props.ml, k-induction depth 6, 20 s on c2d-16) proves, for any thread T and the RTL's own slot table: at each D cycle whose F cycle was a slot of T, with T's last op remembered, D accepts T's op fetched then iff for each of T's last 3 accepted ops e the fetch is >= separation(e, op) cycles after e's fetch (facts: Hz's, from the decoded words). So every op issues at T's first slot at or after Barrel_model.issue's bound; events outside the rule (an op blocked in X, a W replay, an ~on vector, host start/stop) reset the history (Barrel_model.issue_wait's case, not claimed). Cover c_ISSUE reaches an accepted and a held check (step 11). Mutants of the rule (control 3->2, no late-RAW term, no port term, every 1->2): none proves (each UNKNOWN: induction fails at depth 6, ~300 s; the depth-6 basecase from reset is shorter than the 11 steps a checked op needs, so no reset counterexample at that depth). Open: the op facts are two definitions, Hz's (decoded word) and compile/barrel_time.ml facts (Bisa.effects), not yet linked by a proof |
| A9 | Checker bound vs compiler cost (slots, words, ports, ...) | dsl/src/barrel_model.ml (checker, IR op counts) vs compile/barrel*.ml (real) | test: xcheck, an upper bound on 49 instances | med | the compiler's cost table | see section C below | the issue-cost half is **proved** (test_single enumerates the rule's whole input domain: worst_separation ≥ separation). The op-count half is open (section C) |
| A10 | Condition unit | RTL cond.ml:219-464; ghost cond_props.ml (proved); hw/test/test_cond.ml:111-256 (a third full model, `Ref`); dsl/src/cond_net.ml (entry builder: lut_of, entries, ticks, latency claims re-typed); TV axiom tv.ml:111-139 (entry k = the IR condition) | ghost proved; Ref: random test; cond_net: none; TV: assumed | high (TV axiom), med (cond_net constants) | cond.ml + cond_props | **delete** test_cond's Ref (the ghost is the model). Tried: the ghost is written for the proved small instance only (prescaler fixed at tick 2, 4-bit age, 6-bit run, a thr·u table, and an f history as long as the counter's max, 4095 at the chip). It can't run at the chip instance until it is made parametric in `p` (the run as a counter of width cnt_bits+tick+1, thr·u a shift, the history replaced by the run). That is r4-hwformal's proof file, so it is left to them. Until then Ref is the only check at chip parameters. Make cond_net's constants **shared** (a dependency-free table). The TV axiom becomes a **proof**: each entry's mode is compared, not just `held`, and Cond_net's latency claim is checked against Cond §2 | ghost done (r5-w2): cond_props steps `Cond_spec.Make (Signal)` (hw/src/cond_spec.ml; sizes from the widths) at its small instance; hand-written only the bus, source map, the RTL's filter (fed to the step's `?f`), rdata and pads. test_cond's Ref: open |
| A11 | Sample-point rule ("~sample, else p/2; Manchester 3p/4") | dsl/src/proto.ml:1300,1761; interp.ml:1246; barrel_model.ml:1169; barrel_lower.ml:3882,3950; compile/tables.ml:63; verif/spec/line_uart.ml:73,199-231 | none | med-high | one function in protodsl (`Ir.read_point`) | **shared** | done (67f8406). compile/tables.ml is gone with the engine |

## B. Build

| # | item | copies | link today | risk | single source | mechanism | state |
|---|---|---|---|---|---|---|---|
| B1 | Board file list (29 protocol files) | `copy_files#` in compile/bin, compile/test, cosim/test, dsl/interp/test, e2e/test, verif/spec, verif/tv, xcheck dune files; obuild.sh:126-128; handbuild.py:142-143 | none | med | a `protoboards` library (dsl/examples + dsl/fanout as one library; check.exe in its own dir) | **delete** the copies | done (aa1141e): dsl/boards (`protoboards`), one `copy_files#` |
| B2 | Board name lists | compile/bin/all_boards.ml; dsl/examples/check.ml; dsl/fanout/run.ml; tools/rev/check.sh:122-156; verif/protocols/verif_boards.ml | none | med | all_boards.ml (in the library above) | check.ml iterates it; run.ml is deleted; check.sh reads it (2a0a1d8, output identical); verif_boards adds boards, so it is not a copy | done |
| B3 | dsl/interp/test copied with sed into cosim/test and e2e/test | cosim/test/dune:10-29, e2e/test/dune:11-29, obuild.sh:140-149 | three copies of the same sed | med (a reworded line silently skips begin_test) | one source: the tests open `Dut`. dsl/interp/test/dut binds it to the interpreter, e2e/dut to the RTL harness | **delete** the sed | done (4f0b471). cosim is gone with D1, and e2e copies the sources unchanged |
| B4 | tools/obuild.sh and verif/handbuild.py mirror dune | library sets, ppx runtime package lists (differ), executables (finding 5) | none | med | dune | handbuild: **delete** (obuild covers it) or split spec/frames; obuild: **generate** library deps from `dune describe` where dune runs | partly: finding 5 fixed. Board lists are globs and the e2e sed is gone. The ppx/library lists are still hand-kept |
| B5 | Gate scripts | verify_fp.sh, $S/r2/verify.sh, Makefile test/check, tools/rev/rev.sh, ci.yaml | none | med | the Makefile | verify.sh becomes `make gate`; rev and CI call make targets | open |

## C. The checker's bound (A9): can xcheck be a proof?

Today xcheck runs the checker (barrel_model, on IR op counts) and the
compiler (barrel_lower + barrel_time, on the real code) on all 49
instances and requires checker ≥ compiler. That is a test over 49
inputs. A new board can break the bound, and a heldout protocol can be
accepted by the checker and rejected by the compiler.

Two parts can be made sound by construction:

- **Issue cost per op.** Both already take the rule from
  `Barrel_model.separation` (shared). The checker charges each op the
  worst separation; the compiler applies the rule op by op. Worst ≥ any
  holds by the rule's definition (`worst_separation = separation any any`).
  That is a lemma about one function, and it is checked exhaustively
  over its finite fact domain: every flag combination of both ops, and
  every pair of the register masks the rule compares (compile/test/
  test_single.ml, 67M cases, 5 s). Done.
- **Port timing constants:** one table (A7).

The op counts themselves are a different matter: the checker's count of
the ISA ops a node lowers to, against barrel_lower's actual lowering. The
lowering is 6k lines and the checker's count is a separate estimate. A
bound by construction would need the checker to run the lowering (then
it is no longer an estimate: delete the estimate and call the
compiler), or a per-node cost table that the lowering is checked
against as it emits (an assertion in `emit`: each node's emitted ops ≤
its table entry, so a violation fails at compile time for every board,
not just the 49). The second keeps the checker fast and makes the bound
a checked invariant of the compiler, not a sampled test. That is the
proposal. It touches barrel_lower.ml, which other agents are editing,
so it is left as a design here.

## D. Legacy and constants

| # | item | state |
|---|---|---|
| D1 | Old engine target: hw/src engine modules, compile/compile.ml etc., cosim/, engine formal, cocotb test/, src/ engine top, the checker's Engine target | branch r4-single-legacy (list of what goes in its commit); the checker's Engine target, `Chip` engine classes and `~engines`: r4-single-chk (the default is now no target: the language's rules only; constants the language keeps are in dsl/src/limits.ml) |
| D2 | proto/barrel/ (throwaway prototype) | deleted with D1 |
| D3 | barrel_model.ml `study` model and `sim_fifo` (unused) | done (984a5a2): deleted with the `model` parameter |
| D4 | Versions: Bisa.version in docs/barrel-rtl.md:261 ("2") and verification.md:213 ("Bisa 3"), stale; Cond.version missing from flow.md's table; nothing reads Bisa/Tport/Cond versions | done (73947b2). flow.md's table is the one place, Cond is added, and test_single checks every `X.version` N there against the code. The stale copies now point at the table. Open: the image header does not carry Bisa.version |
| D5 | Ports: proto.ml:3002 says 24, the chip has 20 (Bisa.ports, Barrel.ports, Cond.pins) | fixed (finding 6). Every figure the checker repeats is **pinned** by test_single (threads, ports, ~on entries, cond entries/low entries/counter/flags/ticks, tport ticks/phase_max, pipe/accept/sync used directly). Since the dsl-v4 merge, the package figures come from hw/pkg/pkg.ml (`chip_pkg`, a library with no dependencies, chosen by CHIP_PKG). proto.ml imports threads, ports, ~on entries and slot entries from it. test_single runs under every package (default, A, A8, B, B8, C) and pins the figures to the chip's: threads, ports, pins, ~on, slot entries, cond stamps/filters and host_gap. Mostly done; the clock and SRAM sizes are still open (D10) |
| D6 | Host address map: bhost.ml:322-336 (writer) vs bchip.ml:40-104, barrel.ml:43-53,184, bchan.ml:35 (decoders), test_bchip_cond.ml:17-22 | hw/src/hostmap.ml, **shared** by barrel.ml, bchan.ml, bchip.ml, bhost.ml, test_bchip_cond (0a42191; make gen output byte-identical); done. The dsl-v4 merge added the mux, running and done addresses, which are in Hostmap too. Bhost version 8: dsl-v4 (r4-param) and r4-single had each used 7 for different changes, and 8 has both |
| D7 | Host SPI waveform: e2e/rtl.ml:67-83, test_barrel.ml:88-106, test_top.ml:68-86 | `Host_spi_model.wave`, **shared** by e2e/rtl.ml and test_barrel (79ff66c; test_top is gone with D1) |
| D8 | Packed-FIFO host protocol only in e2e/rtl.ml:419-467 | move to Bhost (open) |
| D9 | barrel_lower's tport mode masks `Pm` (barrel_lower.ml:110-129) re-typed; isa_exec's event-source ranges and PSTAT layout re-typed | **shared**: Pm from Tport.m_* (df50917), the event sources from `Bisa.decode_src` (718dc05, an inverse of every encoder, tested injective). Open: isa_exec's PSTAT layout |
| D10 | Clock 60 MHz in ~7 places; SRAM sizes; info.yaml pinout copied by hand from pinout_barrel.yaml | Chipdef (D5); info.yaml **generated** by make gen (D1) |
| D11 | Environment switches (two definitions in one: `JS_BARREL_*` in barrel_lower, barrel_model and barrel_image, `JS_TV_*` merges and leniency, `E2E_*` bench variants, `JS_ASIC_TARGET`, `JS_BARREL_CAPS`, `JS_ASIC_JITTER`, the dead `BARREL_VARIANT`) | **deleted** (decided A/Bs, fixed-bug debug), or an **explicit argument** (`Proto.target`, `jsc -caps`, `-jitter`); the chip is `CHIP_PKG`'s package alone; the tooling variables left are in docs/flow.md section 7 (r4-noflags; jsc images, reports and certificates byte-identical, default and C) |

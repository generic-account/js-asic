# The revision flow: `make rev`

One command takes every core board (the registered programs,
`dsl/core/boards/registry.ml`) down to a simulated, synthesized barrel
chip. The rule: **at any commit where `make rev` ends with "a revision can
be cut", we can tape out that commit.** Layout is a separate step
(`make gen` writes its inputs to `src/`, below). The compiler's and the
programs' validation is `make certify` and `make prove`
(docs/verification.md), not steps of `make rev`.

```
make rev                      # everything
STEPS="corec e2e" make rev    # a subset (corec e2e formal synth src)
E2E_JOBS=4 make rev           # e2e parallelism (default: the CPUs)
```

Output goes to `_build/rev/`. The page to read is `summary.md`. The
steps are `tools/rev/rev.sh`'s (its header is their list).

## 1. The pipeline

```
 dsl/core/boards ──corec (compile/core, compile/barrel_image.ml)──▶ words, slots, image fit   corec.txt
 (registry.ml)   ──Core_interp (dsl/core/core_interp.ml) ─┐
 hw/src/bchip.ml (TT top) ──Cyclesim── load image over SPI ┴─▶ traces ─▶ compare (dsl/trace)   e2e/e2e.txt
                        ──gen──▶ Verilog ─▶ make formal                                        formal.log
                                          ─▶ yosys + OpenSTA (hw/barrel_area.sh)               area.txt
                                          ─▶ LibreLane inputs                                  src/
```

| step | what it does | tool | output |
|---|---|---|---|
| build | the whole tree with ocamlfind (`tools/obuild.sh`, dune-style wrapping). It also works where dune cannot run, so make rev always builds this way. | `make hand` | `_build/hand/bin/*` |
| corec | the core compiler over every board (`Registry.boards`: each registered program alone, and the boards of several): per instance its words, slots and the schedule check's verdict (compile/core/core_time.ml), per board the image's fit. Then the interfaces' self-test (`e2e/run/test_trace.ml`: the trace comparator). | `corec`, `test_trace` | `corec.txt`, `interfaces.txt` |
| e2e | every kept scenario (`e2e/scenarios/*.scn`) and every registered program's generated bench (`gen:<registry name>`, `e2e/gen.ml`) on the RTL chip against the core interpreter, one process each (section 3); then the oracle cells `oracle:<protocol>/<kind>` (`verif/oracle/e2e_cells.py`) where the oracles' venv and sigrok are, else one SKIP cell | `tools/rev/e2e.sh` | `e2e/e2e.txt`, `e2e/<test>.log`, `e2e/times.txt` |
| formal | `gen` writes the props, then `make formal` (every `formal/*.sby`) | sby | `formal.log` |
| synth | bchip: cell area (yosys, abc area script), longest path to a flop (OpenSTA, typ corner, 60 MHz) | `hw/barrel_area.sh` | `area.txt` |
| src | the LibreLane inputs for the barrel top: the generated Verilog, `src/config.json`, macro blackboxes, PDN script, cell excludes (what `make gen` writes to the committed `src/`); a check that every macro instance config.json places is in the Verilog | `gen` | `src/`, `src_check.txt` |
| summary | one page: per board corec's verdict, words, slots, image fit, e2e result and first divergence; the clocks the chip drives (worst stretch); the chip's area, utilisation and path; formal; the verdict | `tools/rev/summary.py` | `summary.md` |

Every step runs even if an earlier one failed. The verdict says a
revision can be cut only when all of these hold (`tools/rev/summary.py`):
- every board compiles with no instance error;
- every board's image fits;
- every e2e cell of every board passes;
- the LibreLane inputs check passes;
- the interfaces' self-test passes;
- no proof fails;
- the path is under 16.67 ns;
- utilisation (cells + both SRAMs over the core) is at most 65%.

## 2. The fixed interfaces

Each interface is owned by one file. That file has a version number and
a short spec at its top. A change that a consumer must follow bumps the
version; readers reject a version they do not know.

| interface | owner | version | consumers |
|---|---|---|---|
| core language | `dsl/core/core.ml` | `Core.version` 2 (r5 W3d: Rate alt, Word alt, the shadow word, coder follow; the IR, `dsl/src/ir.ml` `Ir.version` 3, was removed at W10c) | the reference interpreter (`dsl/core/core_interp.ml`), corec (`compile/core`), its certificate (`compile/core/core_cert.ml`), cc (`verif/cert/cc.ml`), Core_frames (`verif/spec`), e2e |
| ISA encoding (A; B deleted in round 4, never built) | `hw/src/bisa.ml` | `Bisa.version` 9 (ISA A rev 2 + undefined-opcode fault + the condition unit; SFLG's opcode 45 undefined; 4: an RX OUT with keep reads its register, the hunt pattern: a RAW, no encoding change; 5: AT exact for 5 <= T - w <= 4098, T - w = 4 marked late; 6 (r5 W4): CHK and OUTC removed, opcodes 30 and 38 undefined, OUTC's stash gone; 7 (r5 W3): OUT aux 3 is raw, tport f[12]; 8 (r5 W3d): OUTA, opcode 38: an OUT whose item runs at the port's second rate pair (tport f[13]), class OUTA in formal-isa; 9 (r5 ISA1): the ops no program emits removed: ADDC SUBC CMPC SAR TST SEL INS (opcodes 2, 4, 11, 13, 14, 16, 19 undefined), INC (39 undefined), POP nowait and the pair hints (imm bits ignored), CIN cnt (ignored), the pin-low event sources 96..115 (free); the other opcodes unchanged, so every core image's code is the same) | corec (`compile/core`), the image builder (`compile/barrel_image.ml`), ISA interpreter (`compile/barrel_check.ml`), the RTL decoder (`hw/src/bdecode.ml`) |
| port interface | `hw/src/tport.ml` (spec §1-6) | `Tport.version` 7 (2: late, x8 tick; 3, rev-tport: lanes released under od, an es RX word after any item waits for its edge, no phantom edge after a mode write, AT exact from T - w = 5; a repeating TX word is legal at n = 16 only, no keep / arb; 4: the rsy rule (an edge in the read's own cycle re-times that read: linecode-2 §6), the line coder (feature coder: x15, the bank input, raw words f[12]; §7), package R5; 5 (r5 W3): F8 (a result register: txr = not full), x9 until (a repeating RX word ends at its net's rise, F17's gated-segment rule), Follow segments (seg + mon: net 3), the until count marker, hunt prefill with the idle cell, the bank's row flags an input (computed once in bchip); Manchester mode, the code table (x2..x5), stuff / psel / hs1, x15's car and vend deleted; R5 by hw/pkg_area.sh: 345.2k µm², path 9.21 ns, vs 336.8k / 9.41 ns at tport 4); 6 (r5 W3c): odr, a port feature (token of C and R5's od classes): an open-drain pin's oe is a flop of the next state's drv & ~(od & lvl), the same value each cycle, no static hazard; R5 by hw/pkg_area.sh: 350.0k µm², path 9.13 ns, vs 349.3k / 8.84 ns at tport 5 (dsl-v4 0c083cd); with the barrel's X-stage decode (r5 W3c, no ISA change) 345.0k / 9.36 ns; 7 (r5 W3d): features alt (a second rate pair: x10 a2, x11 b2, item f[13], mode bit 13 altr; the switch at the last read of the item before, an item behind a non-alt one switching only after a 1 read with altr: CAN FD's BRS; a stop or a config write puts the first pair back), shadow (an RX word with mon: the coder runs it as a TX word, the pin undriven, each read sets mis on a difference: TDC), ifol (mode bit 3, the retired Manchester bit: the idle level follows net 3 from a load-time Config, C1); the port bus 80 -> 81 bits; the core's version 2 (Rate alt, Word alt, coder follow, the shadow word); R5 by hw/pkg_area.sh: 355.6k µm², path 10.08 ns, vs 345.0k / 9.36 ns at tport 6 (ifol alone +0.1k; the pair cleared at a stop or config +0.4k)) | barrel.ml's W stage, bchip, the compiler's port model |
| condition unit | `hw/src/cond.ml` | `Cond.version` 4 (3: the counters' tick select, restarted prescaler; 4 (r5 W3b): the counter cascade, ts 3 counts the previous entry's wraps behind the package token `cascade` (C, R5): a held time past one entry's reach is a pair of entries, exact to (A x 4096 - B) x u, `Cond_spec.pair`) | bchip, corec (`compile/core/core_lower.ml`), the image builder, cc |
| program image + host protocol | `hw/src/bhost.ml` | `Bhost.version` 13 (shared clocks, first start, cond records, cond tick select, go clears the cond counts, the boot leaves thread 0 idle; 8 merges round 4's two 7s: every entry's ready cycle is counted at C's rule, the RTL's only issue policy, and the chip packages' `pkg` and `pinmux` records and the 1P host's `host_gap`, in the non-default packages; 9: the chip ID, a read-only register at 0x32E0 (bchip): the package's number and the Bhost, Bisa, Tport and Cond versions; the image records it (`id`) and the host checks it before the load); 10: the coder bank (`bank` records, bchip 0x3300 + 2r); 11 (r5 W4): rings of 2^k words at a multiple of their size, the load writes k (bchan +2), channel numbers below the package's count; 12 (r5 W3): the chip is package R5, tport 5's port registers (x9, x15; the coder pin need); 13 (r5 W3b): the chip tokens of C and R5 (`Chip_pkg.Pkg.hw`): `yield` (a 1P image keeps no slot entry empty when it shows a free data SRAM cycle in every 8, `Issue_rule.Yield`) and `hsnap` (a 16-bit value read low then high byte in one frame is untorn) | image builder (writer), e2e (reader, host), a board host driver |
| chip package | `hw/pkg/pkg.ml` (`CHIP_PKG`) | package `R5` only (the chip: test/tt.txt; docs/arch.md); `CHIP_PKG` R5 or R5 without chip tokens (`Pkg.find`, e.g. `R5-yield`). The packages `default`, `A`, `A8`, `B`, `B8`, `C` were removed at W10c (docs/studies/packages.md): threads, ports, any-pin mux, port classes, ~on entries, cond stamps / filters, 1P data SRAM, channels (6) | the RTL (barrel, bchip, bhost, data1p), corec and the image builder, the props, e2e, `make rev`, `make gen/formal-isa/eqy PKG=` |
| trace format + comparator | `dsl/trace/trace.ml` | `Trace.version` 1 | e2e (Core_interp and RTL sides), `compile/barrel_trace.ml` (ISA interpreter, untimed) |

**Image** (`.img`, text): program words from address 0, data SRAM
initial runs, the slot table, the CRC table, nets, clock nets and pin
drivers (clock-out: a clock pin driven by its data port), the boot
program's PC, channel rings, and per thread: instance, page, slots,
entry PCs, host-visible words (each 16-bit word's page offset), FIFOs
(chip channel, width, depth, direction, packed), and the port binding
(the thread's line -> its chip ports; the code names chip ports, one
port per pin), and per entry its first start: a pre-run PC, a ready PC
and a ready cycle (below). The builder renumbers each thread's channels, CRC table
entries, LDX tables and nets (PCFGI's csel / rnet fields) into the
chip's. `gap` lines record what the chip cannot take yet.

**Host protocol**: SPI frames on ui5-7/uo7, in this order:
1. load: program, data, rings, CRC table, pages, nets, clock nets, pin
   drivers;
   then the boot, if the image has one: thread 0 runs the boot program
   alone (each port's idle mode and clock-out register, then a STOP, so
   every pin sits at its line's idle level), the host polls its status
   until done, and an empty slot table goes in; thread 0 is then started
   and stopped, so its status reads idle again, not the boot's done;
2. the params, pushes and starts made before go; start each thread at
   its entry PC;
3. first start: each thread started there runs its entry's pre-run
   alone (the line setup: the PCFGs of its ports and what they are
   computed from, params included, up to the first port item; the
   compiler moves there every PCFG, LD, LDI and ALU op of the entry's
   first straight run (up to its first port item, branch or event wait;
   POPs, PUSHes and holds stay, in order) that does not depend on an op
   that stays), polled until done, then is started at its ready PC (the rest of
   that run, then the first item);
4. go: a CLR of the condition unit's counts and fired bits (what the
   boot and pre-runs left), the slot table, then commit. With held
   entries, each thread's ready copy CLRs them again (counts and fired
   bits) at its first timed op (a straight CALL before it is copied in
   whole), so a `stable` counts from the RTL's cycle 0 (the board's
   ready cycle), as the interpreter's from its cycle 0: one rule, the
   ready copy's (round 4). The table applies whole at the next
   slot-0 cycle. Threads are started while the table is empty, so every
   thread begins in the same cycle.

**Ready**: each entry's ready cycle is the compiler's count (the
thread's first op in X one cycle after its first slot table entry, then
the issue rule at its slots along the latest path, plus the pipe: exact
at 1, 2, 4 or 8 slots, an upper bound at others) of the cycles
from go to the thread's first port item (OUT, IN, AT, DRV, INC),
WAIT or timer op (ADDT, SETT, TIME: a hold counts from there) reaching
its port, given its host data are there. The board's
ready cycle is the largest of its started threads'. **The rule: a bench
does not drive a line before the board is ready.** The image declares
when that is; the e2e (section 3) holds the bench until then, and that
cycle is the RTL's cycle 0. The receivers whose benches drive from cycle
0 to 3 therefore see the first bits, and the start tolerance below only
covers the port's own first-item slack.

After that, host calls work through the data SRAM:
- write/read: params, results and vars in the thread's page;
- push/pop: the channel windows, checking the count first;
- status: a thread's status register.

**Trace**: events stamped with cycles.
- `Pin (t, pin, level, oe)`: changes only;
- `Host (t, op, inst, name, value)`;
- `Fault (t, what)`: a late port (tport underrun or overrun), a load
  error.

The comparator takes the interpreter as the reference (in the e2e the
closed-loop one, section 3).
- Pins: per pin, the same sequence of states. An interval inside a
  frame (shorter than 3 bit times) must match within max(2, bit/8)
  cycles. A gap between frames may differ. The first change must come
  within the start tolerance (max(64, 3 bit times)) of the reference's,
  both counted from the board's ready cycle; a change the RTL makes
  before it (a fast thread on a board whose other thread is slower)
  counts at cycle 0. The first change on an instance's pins after a
  later host start (after cycle 0) must come within [-edge, bound] of
  the reference's: the chip's start latency past the reference's, with
  the bound from the ready-cycle model (section 3).
- A clock the chip drives (a core line's `Clock_out`; r5 W8, the
  owner's pause rule): its intervals after the first change by
  `Core.Window.interval` (they may only stretch, never shrink, by at
  most the line's `stretch`); the
  worst stretch per test is in the e2e line (`stretch <pin> <n>`) and
  make rev's summary. Its data pins: their states in order and their
  state at each of the clock's sample edges, not their times. The rules
  per pin and the tolerances above come from `e2e/rules` (the harness);
  `dsl/trace/trace.ml` is the mechanism only.
- Host calls: per call, the same values in the same order (push, pop,
  write, read, start, stop), plus each instance's final status.
- Faults: any fault fails.
- The divergence it reports names the pin or call, the index, the cycle
  and both sides.

## 3. The barrel e2e

The grid (W10a: core native): the kept scenarios (`e2e/scenarios/*.scn`,
the format at the top of `e2e/play.ml`) and one generated bench per
registered program (`gen:<registry name>`, `e2e/gen.ml`: its peer, host
words and line jitter). Each chip of a bench is a core board's image on
the RTL (`e2e/rtl.ml`) against the closed-loop reference, the core
interpreter of the same board: `e2e/chip.ml`, whose head comment is the
harness's definition (host calls at the cycle the RTL's host completed
them, the later-start bound, the pop slack, closed nets, the tail). The
comparison rules: `e2e/rules/e2e_rules.ml`. The RTL's cycle cap per
test: `e2e/caps.ml`. An ISA probe runs first (`Rtl.isa_probe`). The
oracle cells: `tools/rev/e2e.sh`'s header. Variables: section 7.

Run one test by hand: `_build/hand/bin/e2e e2e/scenarios/uart.scn` or
`_build/hand/bin/e2e gen:uart.transmitter` (dune: `e2e/run/e2e_run.exe`;
`e2e_run list` names the generated benches).

**History (before W10c, 2a9cbf0):** the rest of this section describes
the harness over the old DSL's board tests (`e2e/interp.ml` over
`dsl/interp/test`, both removed at W10c); its figures are that
harness's.

`e2e/interp.ml` implements the interpreter's interface (`Interp`) over
two sides: the interpreter itself, and one RTL chip per bench chip
(`e2e/rtl.ml`). The board tests of `dsl/interp/test` are copied in with
`Protointerp.Interp` replaced.

- The interpreter answers every call and drives the bench. The RTL
  therefore sees the bench interpreter's world (open loop), and the
  peers on other pins are that interpreter's, except a closed-loop peer
  (r5-w8b): the other side of a clock the chip drives (the flash, SD
  card, MDIO PHY, JTAG TAP, SSI/BiSS encoder, SWD target models:
  `Harness.peer`; the SPI target chips of spi_write/read, spi_mode1,
  tt_spi: `Harness.twin`, their program on the old interpreter, the
  bench's calls on that chip made there too). Such a peer has a copy per
  side: the bench's, the RTL's (its pins from go on, `Rtl.inputs` with
  the chip's drive in the cycle) and the closed-loop reference's, each
  on a world of the chip's closed nets (nets only the chip and its twins
  are on), so each side meets a peer that answers the clock it drives,
  pauses and latency included. A test's changes to a model go to every
  copy (`Harness.each`). Clocks the bench drives (i2s_slave's codec,
  spi_pair, hdlc) stay open loop.
- The reference is closed-loop (r4-e2e-start): a second interpreter per
  RTL chip, stepped with the RTL cycle for cycle from its cycle 0 on the
  levels the RTL gets, and given each host call (start, stop, write,
  push, pop, read, status) at the cycle the RTL's host completed it (its
  last SPI frame's end: the chip has taken it). The RTL's SPI latency is
  then no timing difference; the pins, host values and final statuses
  are compared against this reference. The chip's own start latency is
  still checked: after a later start, the first change on each of the
  instance's pins must be within [-edge, bound] of the reference's,
  bound = `Barrel_image.ready_cycles` from the entry (no pre-run after
  go) at the worst slot phase, plus 4 cycles (the host block's PC
  write). Each chip's line reports, per instance, the later starts and
  the largest excess over the bound ("later-start latency: inst N
  starts excess max x/bound"). The RTL's host waits, as a host does,
  until a thread is not running before it starts it or writes its
  params after go (the bench made the call with its interpreter's
  instance idle); the reference does the same. A pop the RTL made is
  the reference's next value within the pop slack; a pop the RTL gave
  up takes the reference's value if it has one then (so the RTL lacks
  it). Where the bench's interpreter and the closed-loop reference
  differ in host values, the line says "open-loop ref differs": the
  bench's stimulus was timed for the open-loop interpreter, not for the
  RTL. The comparator's
  old rule for this (an interval across any later host start was a gap)
  is gone. At the end both run one pop slack of cycles more, and the
  reference's pins are compared up to the last cycle less it; the RTL's
  after it only against the reference's left. The cycle cap's pin cut
  is gone too (both sides stop together); a run the cap cut before the
  bench's end fails if the bench's interpreter's host values differ from
  the closed-loop reference's ("the RTL cut at N ... before the bench's
  results"): what the RTL never reached is not a pass (ir_nec at 400k;
  modbus, modbus_errors and modbus_start_bits run 0.8-1.35M cycles and
  have no long_tests entry, so they are cut at 400k too).
- The RTL is loaded over SPI before the bench's first cycle. The host
  calls made before that cycle are queued behind the load and the boot:
  params, pushes, starts, then each started thread's first start
  (pre-run, ready PC), then go.
- The RTL's cycle 0 is the cycle its first item is written to a port
  (the port bus in W; r5 W8) where the reference is the core's, as its first Put is at its
  cycle 0 (Core.Window.start); if no thread writes one by the board's
  ready cycle after go (section 2), that cycle. Until the ready cycle the
  RTL sees the bench's cycle-0 levels (the closed-loop reference steps
  the cycles from cycle 0 on them); its pins before cycle 0 are recorded
  at negative cycles. The interpreter stays the reference and
  is not shifted. Each RTL chip has its own (a bench's chips are
  separate RTLs). After each chip's line the harness prints, per started
  thread, the declared ready cycle and the cycle after go its first item
  was in X (`ready ...`).
- Later calls run on the RTL's SPI host in real time, at 4 cycles an SPI
  clock. Their results are stamped when their last frame ends; the
  closed-loop reference makes them then too.
- At exit, the RTL host finishes its queue and both sides' final
  statuses are taken. The traces are then compared, and one line per
  chip goes to `E2E_OUT`. `E2E_TRACES=dir` keeps both traces.
- `E2E_VCD=dir` writes each RTL chip's waveform (its named signals) to
  `dir/<n>.vcd`, in creation order (slow: for tracing one test).
- The RTL is cut at a cycle cap. Both traces are compared up to that
  cycle. The cap is `E2E_MAX_CYCLES` if set; otherwise the test's entry
  in `e2e/caps.ml` (the one table; r5 W8 added ir_nec, ir_nec_bad_inverse
  7.3M and modbus_errors 1.4M; tools/rev/e2e.sh runs the table's tests
  first, `E2E_LONG=0` skips those over 1M); otherwise 400k. An entry is either the test's own
  length, where the verdict needs it (wiegand_good and wiegand_errors
  3.42M, long_stable 4.91M; cec 8.51M since r5 W7c, its core board
  passing), or a cap just past the first divergence the RTL shows. ir_nec and
  ir_nec_bad_inverse need 7.3M cycles (20-30 min each) and still fail
  there (ir_rx reports nothing), so they stay at 400k; run them by hand
  with `E2E_MAX_CYCLES=7300000`. The RTL costs about 0.2 ms a cycle a
  chip. The table adds about 17-31 CPU-minutes to make rev's e2e step,
  about 2-4 minutes of wall time on 8 CPUs. Measured on Colab (8 vCPU):
  the sum of test seconds went from 5307 to 6334 on a faster worker, and
  the longest test is still modbus_errors, not a long one. With the
  whole table, cec 8.51M and ir_nec 7.3M, the step took 4262 s against
  1163 s, with cec alone at 3959 s. `tools/rev/e2e.sh` writes each
  test's wall seconds to `times.txt`.
- A host pop the reference made, but that finds the RTL's FIFO without a
  whole value, is retried. The rule: the RTL host reads the count again
  (first in its queue) until its RTL cycle is the reference's pop cycle
  plus the pop slack. The slack is the comparator's start tolerance,
  the largest over the program's pins, and at least 64
  (`pop_slack`, the same slack the comparator gives a port's first
  change). Past that cycle the pop gives nothing, and the comparator
  fails the missing value. A value the RTL makes later than the
  reference by more than the slack it would also fail on a pin. The
  retry only waits; it never takes a value the reference did not pop,
  and values are still compared in order.
- An ISA probe runs first. It loads a 3-word ISA A program (LDI, ST,
  DONE) and checks that it ran. The same program in bdecode's encoding
  checks the harness itself (load, start, go, read, status).

## 4. State at this commit (what the summary shows)

**History (before W10c, 2a9cbf0):** the state at each round's commit,
on the old flow (the checker, jsc's images, `dsl/interp/test`'s e2e, the
packages other than R5: all removed at W10c). The current state is what
`make rev`'s summary shows.

Not a revision (round 3): checker 10/29, image fits 18/29, e2e all-pass
3/29 (test-local programs 26/55); e2e tests 34 pass / 58 fail / 36 skip
of 128 (round 2: 16 / 76 / 35); formal 12 pass; the chip 867k um2 with
SRAMs, 71.8% core use, longest path 8.69 ns.

- **r5 W7f** (hdlc, spi_pair; e2e at C and R5 x core / old refs,
  E2E_CORE=1). hdlc: core ref PASS at R5, old ref FAIL by decision (the
  core reference wins): the old transmitter's first bit changes TxD at
  once, the core's sends a raw 1 first (W7d), so its frames are one bit
  (40 cycles) later and the RTL follows the core; the host pushes are
  not the cause (the closed-loop reference takes them when the RTL's
  host did; host values agree on both refs). At C: SKIP (the coder
  bank). spi_pair: the board within the one-port-user rule (W5d): each
  target its own MOSI pin (ui 1, ui 4) tied on the board, as MISO
  already was; SCK stays shared (a clock net is no port). PASS at C and
  R5 on both refs; T3's old RTL overrun on ui1 was the two targets'
  reads on one port (ui1), gone with the pin each.
- **round 4, r4-hwformal** (layer 1, docs/verification.md): the barrel
  refines ISA A per instruction (`make formal-isa`: 86 classes PROVED by
  k-induction, each reached from reset). Five decoder fixes (bdecode.ml,
  words decode_a defines that bdecode read otherwise; no ISA or encoding
  change, no compiled image changes; barrel 230 839 -> 230 398 um2,
  longest path 7.08 -> 7.15 ns): INC's aux bit 1 (nr), IN's aux bit 0
  dropping its nr RAW, CIN aligned as an IN, INS I form's RAW on rd, SEL
  I form selecting on Z.
- The RTL decoder decodes ISA A: the ISA probe passes, and compiled
  programs run on the RTL (push_pull, manchester tx, od_fall rx, sent
  and sent_pause pass end to end).
- Idle levels: the image's boot program puts each port at its line's
  idle level and drive before the threads start (no break at power-up);
  a lanes line's too (its lead lane's port).
- First start: each thread started before go runs its line setup alone
  first (section 2); the e2e holds the bench until the board's ready
  cycle.
- What the e2e failures come from, as far as traced (not yet traced
  one by one: monitored):
  - **round 4, r4-ttcontent** (not traced): the TT test's demo board
    (e2e/tt/tt_script.ml: UART transmitter + receiver + SPI target, three
    threads) on the RTL, every package: the SPI target misses the first
    bit of the data byte after the command byte at an SCK period of 22
    cycles or less (it pops (0x05, 0x57) for 0x05 0xab 0xcd); the
    interpreter takes it at 12, and the line allows 10. A guess: the compiler's
    timing does not bound the re-arm of the receive after a push when
    the thread shares the slots. The TT test runs SCK at 32 cycles.
    **Fixed in r4-fuzzfix.** Command -> Write did PABORT and re-armed the
    receive after the command's last IN, which dropped the data word that
    had already started. Nothing bounded that gap (docs/reviews/fuzz.md,
    the TT note). The state's item is now queued behind the running word.
    dsl/interp/test/t_fuzz.ml `tt_spi` (SCK period 20) passes on the RTL.
  - **round 3, item f**: i2s's late @T was the send start delay on a
    line its peer clocks (dropped there); its clock_stopped had fired
    before it was armed (go now clears the cond counts, Bhost 6);
    idle_speed's never-started thread read the boot's done (the boot now
    leaves thread 0 idle); qspi is on the chip's lane group (uio 0..3,
    the leader io0 on uio 0; a lanes line elsewhere is a build error, so
    the two-lane lanes tests are image skips); the checker shares
    condition entries between threads as the image does. Left: fb_tx
    and ethernet_collision need a cut stream's words given back (bchan
    has no take / rewind: a cut send's POPs are final), and ethernet's
    1514-byte ring needs byte packing that its odd first stream and run
    -time count do not allow on whole-word POPs.
  - **bench limits** (round 4, item 8; section 3): the per-test cycle
    caps and the pop retry. wiegand_good, wiegand_errors and long_stable
    now pass (on C: 32 -> 35 pass of 128, nothing else changed). They
    were cut at 400k and never reached their reports. cec now shows its
    real divergence, the RTL never drives the wire (uio0, the first
    low at 720005), where before its pops found nothing at the cut.
    ir_nec stays at 400k (see section 3). The caps alone do it:
    wiegand_good and wiegand_errors also passed with the retry off (`E2E_POP_RETRY=0`, deleted in r4-noflags).
    Their "value not there" came from the cut, not from RTL lateness. No
    test changes verdict on the retry today. It stays for a value made
    within the slack after the reference pops.
  - **start latency** (fixed, round 2): a thread's first item came after
    its line setup (about 100-130 cycles at 1 slot), past the
    comparator's 64-cycle start tolerance, and a receiver whose bench
    drives the line from cycle 0 to 3 armed after the first bits. Now the
    setup runs before go (the pre-run, section 2), and the RTL's cycle 0
    is the board's declared ready cycle (5 cycles at 1 slot for a thread
    whose first op is its item; the uart transmitter 61, its POP and
    character framing before the OUT). What remains on those boards is
    other causes: the steps between transfers (uart, uart_duplex: the
    second character), the send start delay the compiler gives an NRZI
    word (nrzi tx: ADDT now+264, AT), the lanes' second pin (lanes tx: uo2
    never driven), a hunt left running after its word (hunt: overrun),
    and the receivers that need > 8 slots (fb_rx, nrzi_rx).
  - **watched conditions** (round 2, item cond): the condition unit
    (cond.ml) is wired in; the image configures its entries and the code
    waits on their level / fired bits. Its counters (entries 0-3) count
    every cycle, every 16 or every 256 (the ctl tick select, exact held
    times), so a ms-long [stable] fits in one entry or a short chain.
    The boards that blocked on a watch slot now run on until their next
    divergence.
  - **early changes** (round 3, items D/E): a held counter counts from
    the instance's start (the first start zeroes it at the first timed
    op; a run-time length over 12 bits sets its tick select, in the
    pre-run when it is the params' alone): modbus's 121,879-cycle start
    silence holds. The CRC op's alignment (dshot passes), a fresh Nrzi
    receive's level and a resync receive's start (dshot_bidir), an
    open-drain clock's high phase from the clock read high (+3: i2c,
    od_fall). Left: clock stretching and t_hold in clock-out mode
    (tport), and the steps between transfers below.
  - **long stables** (round 3, item g): a wait's [stable] longer than
    the condition unit holds is counted in software, exact (Cond_net
    long_stable, barrel_lower soft_stable): over vars (ir_nec's 108 ms)
    a pulse entry and a count-to of its pulses, read with the stamp;
    over pins past a chain of 4 held entries (lin's 4 s) one held entry,
    its stamp and counter, re-checked after each 16384-cycle chunk on T
    (late only if the run as the wait starts is past 17.5 ms). ir_nec now
    fits (328 words): at E2E_MAX_CYCLES=7300000 (the test's length; the
    default 400k stops inside the first frame) its tx pins match, the
    repeat 6480040 cycles after the frame (the interpreter 6480005: the
    ops after the wait at 1 slot), but ir_rx reports nothing (not
    traced). lin lowers but does not fit (counters 7 > 4, program 1155
    words, late between transfers). An ~on's long stable
    (dali's 0.5 s bus down, dmx512's 1 s timeout) is still refused: the
    thread cannot count it while running the state, and the unit's
    counters cannot reset a count of pulses on a break (a hardware tick
    cascade would).
  - **steps between transfers**: the compiler's timing check is per
    transfer (and per loop: throughput only), so the line setup and DRV
    between two sends, or a receive's restart, are not counted against
    the port's one item ahead. At 1 slot ws2812 (155 cycles between
    pixels for 51), dshot, dshot_bidir and the uart_proxy receiver
    (overrun) run late. The compiler and the checker now charge that
    work (the junction check, docs/studies/barrel-checker.md) and report
    those instances "slots > 8 (between transfers)". Round 3 (item A)
    changed the lowering: a machine pins pulse, pulse-table and
    run-time-period lines (params only) and configures them once at its
    start; a pulse send ends on its last segment marked last (no
    trailing DRV taking the item ahead); a machine's same-size plain
    receives keep their RX item armed across passes; a send's start
    delay (ADDT, AT) is kept only where the timing model needs it and
    never on a send that may follow a transfer on its port; an open
    repeating RX word is stopped before a goto, wait, hold and DONE (TV
    bug A). uart transmitter and receiver, uart_proxy receiver and sent
    now take 1 slot, ws2812 2; dshot and dshot_bidir still report
    "between transfers" (the hold after a frame, timed from its ADDT
    before the frame's end), and spi_target (its 8-bit receive on their
    clock re-armed each pass, not an armed shape).
- **receive overruns** (round 3, item c): a receive left running at
  DONE / FAIL is stopped; a stream ~until into a byte channel reads a
  byte a word (its count host-visible: no var promotion without a gain);
  INC / OUTC pairs pack the image's FIFO; under an armed ~on, a state
  change right after a send waits for the frame's end; on our clock a
  receive's last RX item does not repeat and each 1-bit read is its own
  item (tport takes nothing behind a 1-bit repeating word); a lost
  arbitration's handler reads the lost word with no new item; go
  restarts the condition unit (Bhost 6). Left: our clock's t_hold (ps2: data changes
  at the clock edge, so the open-loop RTL sees the interpreter's frame
  as a request to send), qspi's send start delay.
  - **round 3, item b1** (spi_pair, spi_mode1, spi_target, ons,
    timers, lanes, wiegand, copies): a machine's pinned port setup runs
    before its ~on entries; an ~on handler clears every ~on fired bit;
    unused slot entries go to the threads (1 -> 2 -> 4 -> 8); promoted
    vars are stored to the page at DONE; pins rest at DONE / FAIL; a
    receive split's first word is 3 bits (a 1-bit keep word blocked the
    item behind it); our clock without clock-out sends a clock word per
    received word, its first phase the one before the sample edge; a
    transfer's setup goes before an event WAIT; long timers are exact
    (chunks from T). Left: open-loop alignment of a receive after a hold
    (WAIT exit and two OUTs, ~13 cycles: spi_mode1's controller), the
    trailing release (item a), overruns (item c), lanes other than 4 on
    uio0..3 rejected, ~elapsed values exact only to the issue slot
    (timers), copies (no copy path).
  - **round 3, item b2** (hunts, receives after an edge wait, 1-Wire answers):
    a hunt's pattern register is live (Bisa 4); a receive is stopped at
    DONE, FAIL, goto (item a's armed ports stay) and a state's end (hunt,
    manchester rx pass); a receive
    right after a wait for its pin's edge is configured before the wait and
    timed from the edge; a by_receiver pulse answer sends our symbols (each
    ending marked last, its tail short by the wake) with no RX item armed
    under them (ow_device's pins match). Left: the 1-Wire master's holds
    drift (~20 cycles a hold step), ow_device's vars live in registers
    (the host reads 0), can_fd's receiver arms after the SOF edge (its rsy
    word hard-syncs on the next fall, 4 bits on).
- **round 4, slots** (r4-e2e-slots; issue variant C): the instances an
  image refused with "slots > 8" (a transfer alone over 8 slots). tport
  takes no item behind a 1-bit keep word once it started (all of it is its
  last bit) and, behind any keep word, only between its result's IN and
  the next bit's start; the lowering kept items there. Now:
  - a software hunt's receive reads on with the hunt's 1-bit repeating
    item, a bit a read (IN, INS; port_in's bitwise), and decodes NRZI per
    bit (the interpreter hunts the decoded bits; the compiled hunt
    compared raw ones); on our clock without clock-out it sends a clock
    bit a bit, one ahead (nrzi_rx: >8 -> 4 slots, PASS);
  - the setup the r3-b1 hoist moves before an event WAIT leaves the
    transfer's timing trace (srx: >8 -> 8); soft_rx's complement path no
    longer XORs into r0 (it was b when b was r0: srx PASS; CAN's receive
    had it too);
  - a send's data keep word (~into) goes before the IN of the one before,
    its LD with it, the IN's ST after (spi_controller: >8 -> 1, spi_write
    PASS; spi_read fails on the open-loop start, below);
  - a send's released OUT after an IN its tests branch on (to an ~else_)
    goes right after the IN (mdio: >8 -> 4; fails on the host's start of
    the second transaction, 167 cycles late);
  - a stuffed send's first word (and the first after a partial flush) is 8
    bits (OUT nr, the count in a register; not under NRZI or complement
    stuffing: registers), so it is ready by the end of the opening flag
    (hdlc_transmitter: alone >8 -> 8; the image still needs the data SRAM,
    1104 > 1024, and 12 slot entries);
  - no RX item before a 1-bit IN on our clock without clock-out (it hung
    the port: SSI); biss/ssi's encoder_master is refused again, honestly.
  Left (> 8 alone): encoder_master (SSI's expect bit, then a run-time
  width field: bitwise reads of a run-time width would do), sd_host's
  block read (a 4-lane stream after a software hunt), fb_rx (an 8-bit item
  behind the reserved 1-bit word, with the count's test between),
  audio_clocks (8 alone, the image's sum is 10: 14 ops in the frame's
  first bit). jsc -v prints why at 8 slots (JS_WHY_K=k: at k) and the
  slots alone; E2E_DETAILS=1 the same and the listing per e2e program.
- **round 4, r4-e2e-clk** (our clock, i2c): a lost arbitration in a
  two-word region's second word has its own handler (TV bug B; i2c
  PROVED, TV_XFAIL empty); a drive of our open-drain co clock is its
  data port's co (PCFG x1, bit 4 marks it for TV), no co at boot for a
  low-resting one, the START's setup before its drive; a receive ending
  in our bits (ACK) leaves no RX open and its last items have last; a
  wait right after it waits for the port first (ps2's `acked`). Left:
  co data changes at the clock's change edge, not t_hold after it (ps2's
  reply start bit 1203 early after idle; needs t_hold in co, a tport
  change); od_fall tx (the reference times the end release from the
  clock's release, the bits from its high; pulled early needs
  stretching); spi_mode1 m1c (a timed DRV/ADDT/AT chain, delta 29 > ~6);
  i2c_pair (one pin, two threads' ports: hw); i2c_b's ACK from the
  port's preload after the PABORT (36 early).
- **round 4, item arm** (start delays, first changes, arming; variant
  C; each was a flag, default on; r4-noflags deleted the flags, the
  names below are their labels): the setup after a wait (r3-b1's hoist)
  takes the ALU ops between its PCFGs (jtag's half-period clamps), and
  goes up to the transaction's untimed start, a label that only the
  entry reaches with no port item, wait or timer op on the way (qspi:
  the length guard's join; the ready cycle takes it, as the pre-run's)
  (JS_BARREL_HOIST_ALU); a state with one plain receive on a
  pinned port, no wait or hold and a goto to itself keeps its RX item
  armed across its passes: armed at the state's entry, or at a goto into
  it (before the JMP), the goto to itself jumps past the arm, a goto
  elsewhere stops it (spi_target's Write, under the machine's ~on where
  machine_armed takes none; spi_write's target passes)
  (JS_BARREL_SELF_ARM); a first item that is a send's start delay (ADDT
  now+d, AT) declares its ready cycle at T, where the reference's send
  starts (fb_tx: d = 104) (JS_BARREL_LEAD_READY); spare slot entries
  are kept from a thread only where an ADDT now+ may issue behind a
  frame (back along every path, through register work and branches, an
  OUT / OUTC / AT / CALL before any drive, port stop, PCFG or wait:
  dshot's gap, ws2812's reset), not for holds after a drive or a wait
  (jtag, qspi, can_fd, modbus, ps2, cec, lin, dmx512 now take 8 slots,
  dshot_bidir 2, i2c_pair, ir_nec and ethernet 4) (JS_BARREL_NOW_AFTER_FRAME).
  The comparator (Trace.compare) took an interval across a host start
  the reference makes after cycle 0 as a gap: the RTL's host makes later
  calls in real time over SPI (jtag's scan_ir after reset: ~500 cycles);
  r4-e2e-start replaced that with the closed-loop reference (section 3).
  Left: jtag and jtag_stuck run 3 cycles late between the TMS walk and
  the shift (interval 22 for 19 +- 2: steps between transfers); qspi's
  bytes have 12-16 cycles between them for 4-6 (the Bytes loop: IN,
  PUSH, the count, the branch, the has_room WAIT, the next arm; its
  receive is on our clock, so it cannot stay armed); fb_tx needs the
  cut stream's words back (above); spi_pair's third transfer reads the
  bytes the bench pushes at 900 (the RTL's host pushes them at 1863 and
  2030, after the transfer started: open-loop host latency); can_fd at 8
  slots: the receiver overruns at 25350 inside the frame, the sender
  stops after its third change (not traced further).
  dshot_bidir at 2 slots: its reply receive no longer overruns (99 pin
  changes match); each later frame's reply wait wakes ~390 cycles after
  our frame ends with no reply driven (Bad_code where the reference
  times out: No_answer), so the next frame comes ~1500 cycles early. Not
  our frame's own edges: a port wait (PCFG x_wait) and up to 64 cycles
  before the wait's CLR change nothing (tried, not kept).
- **round 4, e2e timing** (modbus, the 1-Wire master, timers,
  ir_nec; variant C):
  - one condition-unit start rule (section 2, go): a held count runs
    from the RTL's cycle 0, re-zeroed (with its fired bit) at the
    thread's first timed op; a straight CALL before that op (an
    outlined assignment) is copied into the ready copy, so the CLR is
    not ~250 cycles early (modbus's first change: 121,617 -> within the
    start tolerance of 121,879).
  - a drive right after a send on another port (modbus's DE after the
    frame) first waits for the send's last item (PCFG x_wait), as the
    interpreter's drive comes after the transfer's release.
  - a frame's CRC over its chars is fed once per byte (it was fed by
    the frame and again by each char: modbus sent C6 9F for C4 0B).
  - hold chain (JS_BARREL_HOLD_CHAIN): a constant hold after a hold
    (through drives and assignments only) is ADDT T+n plus the
    interpreter's cost of those steps, so the chain does not drift by
    the WAIT exit and CALL/RET ops (~20 cycles a step before).
  - hold trim (barrel_image trim_holds, JS_BARREL_HOLD_TRIM): DRV;
    ADDT now+n is set at the thread's final slot count so that the
    drive-to-next-step time is the interpreter's n + 1 rounded to the
    slot gap (issue rule along every CALL path to the WAIT and past
    it): onewire's reset low 28824 -> 28800 (interpreter 28801), so its
    read after the presence wait lands before the interpreter's next
    slot.
  - ~elapsed: a var wider than 16 bits counts in 16384-cycle chunks on
    T (JS_BARREL_WIDE_ELAPSED; ir_nec's frame gap: ir_rx now reports);
    each elapsed wait counts from the exit TIME of the step before it,
    stored there (JS_BARREL_ELAPSED_ANCHOR), not from a TIME after the
    ops between. Left: timers' e1 / e2 (125 / 34 for 144 / 37): the
    store that restarts a stable and the WAIT exits are issue-slot
    late at 1 slot (8 cycles an op); exact values need the cond
    stamps (CIN) on edge entries and the stable's restart counted in.
  - e2e (C): ir_nec and ir_nec_bad_inverse pass (E2E_MAX_CYCLES=
    7300000); onewire's ow_master and onewire_pullup's no-device chip
    pass; modbus's request matches on the pins (31 changes, DE
    included), but the master never takes the reply (busy at 976k
    cycles with E2E_MAX_CYCLES=1200000; the default 400k stops before
    the reply): the reply machine (~on expired / frame_over over held
    entries) is not traced yet. Left on 1-Wire: onewire_match's read
    bytes (pins match, 166 changes; rx_bytes empty), onewire_search
    (change #58), onewire_pullup's spu 582 cycles early (the wait for
    dq high after the last slot).
- **round 4, size** (r4-e2e-size): Barrel_opt's liveness and values are
  sharper: an ~on target's live-in is live only where its ON may be armed
  (a forward flow: ON arms, OFF and the fire disarm, a start disarms all);
  a CALL's live-in is its callee's summary plus what is live after it (not
  everything); an RX word (keep, no tx) on a port that never hunts reads
  no register; a load or LDI of the value its register holds goes; a MOV
  of a CALL's result names the source too (its reads go to the source);
  INS into a known 0 at bit 0 is an EXT (all 16 bits: a copy); CMP #imm8
  and its Z / NZ / C branch fuse into BEQI / BNEI / BLTUI. The image: when
  the threads' counts with the work between them (slots_a) exceed the
  table, the one that gives up most runs at its transfers' own count, late
  between transfers, until they fit (dshot fits again: 1,1,1,4; e2e PASS);
  an image with held entries whose first-start CLR copies do not fit is
  refused (it was silent). probe_and_can: program 1103 -> 1024 words with
  its first starts (can_node 975 -> 874, swd_host 123), fits; usb_device
  alone >8 -> 4. Left: both boards' slot entries (12 > 8: can_node 8 +
  swd_host 4; hdlc_transmitter 8 + hdlc_receiver 4) and hdlc's data SRAM
  (1104 > 1024: two 512-byte rings at a word a byte; packing them needs
  odd-length streams on a packed ring, a host convention).
- **round 4, skips** (r4-e2e-skip; variant C): the "slots > 8" refusals
  left by round 4 slots, in barrel_lower:
  - a field received with a run-time width was read at its full width (a
    bug): now a counted bit loop per 16-bit word (bitwise, one clock bit
    ahead on our clock), the counts computed before the frame when the
    width is known there; bitwise reads of 8 bits or more loop too. A
    run-time shift was wrong at 0 and at 16 or more (fixed). The SSI
    hang: tport takes nothing behind a 1-bit keep word, so an OUT hoisted
    before its IN blocks the thread for good. encoder_master >8 -> 8 (fits;
    ssi's first frame is right, the second late by the host's start;
    biss overruns: the frame starts ~300 cycles late, open loop);
  - a send frame evaluates its later fields before its first item
    (presend): audio_clocks alone 8 -> 2, the image fits (e2e fails on the
    start: WS's first change 56 cycles, interpreter 1);
  - a counted receive stream right after skip bits takes the skip bits
    in its first item (fb_rx >8 -> 2; e2e fails on the open-loop start,
    the RTL catches a later edge);
  - a stream after a software hunt on our clock reads bitwise, a clock bit
    a bit (sd_host's block read >8 -> 4); sd_host's other > 8 verdicts are
    junctions (alone fits). sd needs ~830k cycles (the e2e cap is 400k:
    overrun at the cap); at 1M it fails at the first response (the CMD
    line released ~1060 cycles late: the send -> receive junction).
  - the r3-b1 WAIT hoist also moves a Bi (its target keeps a WAIT copy)
    before the WAIT when an OUT follows.
  - a var the process only writes (a received field's, an assign's or a
    pop's destination) is not promoted: its register would reach its
    shadow only at a DONE, never in a forever machine, and with round 4
    size's CALL liveness its MOV went (ow_device's cmd: e2e FAIL after the
    size merge, PASS again; no jsc board changes).
  Left: the open-loop start latency (host ~167 cycles plus thread start)
  behind every new FAIL above, and sd's junctions on our clock.
- Images that do not fit: slots > 8 (biss, sd, fb_rx; round 4 skips: biss, fb_rx and i2s_master now fit), the
  program or data SRAM (lin, dmx512, hdlc), slot entries (hdlc,
  probe_and_can). A clock pin
  that several data ports clock in turn (jtag: tap and scan; qspi: spi
  tx, spi rx and quad) fits since round 2: bchip's shared-clock pin
  drivers (1 + j: clock nets 2j and 2j + 1 merged; 3: all four).
- Image gaps: **copies** (bchip has no copy path).
- **Hardware asks** (round 4, item 9: not built; the owner's call; every open ask, ranked, with the recommended frozen set: docs/studies/freeze.md). Each
  has its compiler side behind a target capability
  (`compile/barrel_caps.ml`), off for the chip as built, so its images
  are unchanged (checked: every image byte-identical with the caps off).
  `jsc -emit DIR -caps copy,rewind,bytes` (or `all`) turns them on.
  The fit report then adds an `ask <image>: ...` line per need. An image
  built that way needs the hardware: it does not load on the current
  chip. Areas: the added logic alone, as a Verilog sketch synthesized
  with hw/barrel_area.sh's yosys flow (abc area script, CMOS5L typ). No
  wires, no integration into bchip/bchan and no proof, so read them as
  ±30%. The core is 1.208 mm². The sketches and the script that sizes
  them are in `docs/studies/asks/` (`area.sh`).
  - **Copy path** (uart_proxy, copies: 2 tests). The ask: a copy table
    in bchip's pin muxes. Each entry is {en, inv, dst port, src pin}, 12
    flops, written by the host before go. The source is the pin's
    synchronised input (or, for a pin the program drives, the port's
    drive), plus one register, which gives the DSL's 3-cycle copy. A
    destination pin shows the entry's value wherever its port does not
    drive (oe low). Compiler: `copy_table` turns each Ir.copy into an
    entry and refuses an input or SPI pin as the destination and an SPI
    pin as the source. The `copies` image gap goes. uart_proxy asks for
    one entry (uo0 <- ui0). Area: 1 entry 3.0k µm², 2 entries 5.4k µm²
    (0.25% / 0.45% of the core).
  - **Channel take / rewind** (frame_buffer's fb_tx, ethernet_collision;
    the DSL's stream takes words and removes them only at the frame's
    end, but bchan's pop is final). The ask: per channel a take cursor
    beside head, plus three channel ops for a thread. MARK starts taking
    (rd := head). A POP in take mode reads base + rd and moves rd, and the
    thread's has_data counts from rd. COMMIT (head := rd) runs at the
    frame's end; REWIND (rd := head) runs on the cut path. Room still
    counts from head, so the host cannot overwrite taken words. The ops
    need an encoding: a CHK / channel-op subfield, which is an ISA change
    and is not made here. Compiler: `rewind_sites` finds each stream of a
    host channel inside a send that an ~on of its machine, or a
    monitored or arbitrated frame, can cut. Each such site gets MARK
    before the stream, COMMIT at the frame's end and REWIND on the cut.
    The sites found: ethernet eth_tx.tx_bytes (its collision ~on),
    can_fd tx_data (arbitration), spi_target and i2c_node read_data (an
    ~on; the tests do not cut there), and the test-local fb_sender.
    Area: 8 channels 20.2k µm² (1.7%; 96 flops: an 11-bit cursor and a
    take bit each); on 2 channels only, 5.1k µm².
  - **Byte rings** (ethernet, ethernet_collision: data SRAM 1586 > 1024).
    eth_tx's first stream moves one byte and its count is set at run
    time, so whole-word pair POPs cannot pack its 1514-byte ring. The
    ask: a bytes bit per channel. Head and tail then count bytes (one more
    bit each), the SRAM word is base + ptr >> 1, a read selects the byte
    lane by ptr[0] (thread and host sides), and a write uses the data
    macro's bit mask (the 2P 1024x16 is a `_bm_` macro). Compiler: with
    `bytes`, every FIFO of w <= 8 that is not already packed gets
    ceil(depth / 2) ring words, and its code is unchanged (a POP still
    gets one value). ethernet then fits: data 829 words (757 for
    tx_bytes). Area: +3.4k µm² (0.28%) over today's pointers (bytes.v
    27.7k against the same logic with word pointers, 24.3k).
- The chip has 8 channels, and one code copy per instance with channels.
  Most combos therefore overflow the channels and the program SRAM (see
  `fit.txt`). The study's combos assumed shared code.

## 5. How to add a protocol

A protocol is its program and one registry line: `dsl/README.md`
("Adding a protocol"). Then run `STEPS="corec e2e" make rev`: the
summary row shows corec's verdict, words and slots, whether the image
fits, and the e2e cells' first divergence. Fix the program until the
row is clean; for a chip or compiler gap, record it. Its certificate:
`make certify CERTIFY_BOARDS=<board>`.

## 6. How to cut a revision

1. `make rev` on a clean tree (the summary's header shows the commit and
   "(with uncommitted changes)" if any).
2. The verdict must read "a revision can be cut at this commit". Archive
   `_build/rev/summary.md` and `_build/rev/corec.txt` with the tag.
3. `make tt` (package R5, the only one):
   - writes the barrel top to `src/`, `info.yaml`'s description and
     pinout (`Bchip.pinout`), `docs/info.md`'s generated sections (the
     datasheet: package, pins, chip ID, register map) and the TT cocotb
     test's script `test/tt.txt` (`e2e/tt/tt_script.ml`: a UART + SPI
     target demo board brought up by `Bhost.bringup`), then runs the
     cocotb test at RTL (`make tt-gl`: gate level on a yosys netlist).
     `src/config.json` is `tools/pnr_pkg.py`'s. CI's `make regen`
     rebuilds and fails if anything differs from what is committed;
   - commit and push. `.github/workflows/gds.yaml` (tt-gds-action,
     workflow_dispatch only) runs LibreLane, about 70 Actions minutes,
     and its gl_test runs `test/` on LibreLane's netlist.

   The same inputs, unstaged, are in `_build/rev/src/`.
4. Check the GDS run: precheck, gate-level test, timing. Then tag the
   commit.


## 7. Environment variables

The owner's rule (docs/single-source.md): one executable definition per
semantics. No environment variable changes what the compiler, the
interpreter, the RTL or a prover does. What the chip has is
the package's (`hw/pkg/pkg.ml`), chosen by `CHIP_PKG` alone; anything
else that selects behaviour is an explicit argument. The variables below
are tooling only: budgets, output, verbosity, test volume, subsets.
r4-noflags deleted the rest (list after the table).

| variable | read by | what |
|---|---|---|
| `CHIP_PKG` | `hw/pkg/pkg.ml` (`Pkg.current`), every step of `make rev`, `make gen/tt/formal-isa/eqy PKG=` | the chip package: R5 (the default and the only one), or R5 without chip tokens (`Pkg.find`: `R5-yield`). Not a switch inside a definition |
| `STEPS`, `E2E_JOBS` | `tools/rev/rev.sh` | the steps of `make rev`; e2e parallelism |
| `E2E_ONLY`, `E2E_LONG`, `E2E_ORACLES`, `ORACLE_PY`, `ORACLE_TARGETS` | `tools/rev/e2e.sh` | those tests only; `E2E_LONG=0` skips the caps over 1M cycles; `E2E_ORACLES=0` no oracle cells; the oracles' Python and targets |
| `E2E_TIMEOUT` | `tools/chipcheck/xsim.sh` | a test's wall-clock limit |
| `E2E_MAX_CYCLES` | `e2e/chip.ml` | a test's cycle cap (default 400k, or the test's `e2e/caps.ml` entry): a run budget |
| `E2E_OUT`, `E2E_TRACES`, `E2E_IMAGES`, `E2E_VCD` | `e2e/chip.ml`, `e2e/play.ml`, `e2e/gen.ml`, `e2e/rtl.ml` | e2e output: the result line's file, both traces, each board's image and listing, each chip's waveform |
| `E2E_SEED`, `E2E_GEN_CYCLES` | `e2e/gen.ml` | a generated bench's seed (default 1) and length (default 100000) |
| `HELDOUT`, `LIST`, `WITNESS`, `CORE_LISTS` | `dsl/core/boards/registry.ml`, `compile/core/bin/corec.ml` | corec: the held-out protocols' boards too, the code, each refusal's witness and replay, the two lists with BOARD args (corec.ml's header) |
| `CERTIFY_BOARDS`, `CERTIFY_TIMEOUT` | Makefile (`make certify`) | the boards certified; cc's limit per image (default 1800 s) |
| `E2E_HW_TRACE` | `verif/e2e_hw/gen.ml` | a trace print |
| `BARREL_SEEDS` | `hw/test/test_barrel.ml` | random programs per test (default 12) |
| `TPORT_VARIANTS` | `hw/bin/barrel_blocks.ml` | also write the per-feature tport netlists (area study) |
| `DBG` | `compile/core/test/test_core_time.ml`, `dsl/core/test/test_port_spec.ml` | a test's debug print |
| `JS_SMT` | `verif/lib/smt.ml`, `verif/spec/line_kit.ml`, `verif/cert/cc.ml` | the SMT solver (z3, bitwuzla, cvc5, yices, boolector) |
| `JS_FRAMES_DEPTH` | `verif/spec/frames.ml` | a prover budget: a bounded depth, never a different verdict |
| `JS_LINES` | `verif/spec/lines.ml` | a subset of the line lemmas |
| `JS_LINES_DEBUG`, `JS_FRAMES_DEBUG` | `verif/spec/line_kit.ml`, `verif/spec/frame_tok.ml` | prover traces |
| `ORACLE_*` | `verif/oracle` | the oracles' executables, seeds, counts, scenarios, results |
| `FUZZ_CASE`, `FUZZ_TRACE`, `FUZZ_RTRACE`, `FUZZ_BISECT` | `tools/fuzz/isa/fuzz_isa.ml` | the ISA fuzzer's case filter, traces, a bisect print |
| script knobs: `JOBS`, `PAR`, `MEM`, `BLOCKS`, `NETLIST`, `PDK`, `CMOS5L_PDK`, `YOSYS`, `YOSYS_BIN`, `MUTANT`, `MUTANT_DESIGN`, `EQY_*`, `FSM_TIMEOUT`, `ISA_*`, `ENGINES`, `MUT_ENGINE`, `CASE_TIMEOUT`, `NO_TESTS`, `BURST_OUT` | `verif/eqy`, `verif/e2e_hw`, `verif/hw`, `verif/oracle`, `hw/*.sh`, `tools/chipcheck`, `burst/` | parallelism, memory, tool and PDK paths, which designs, solver engines and depths, time limits, output |

**Variables that break the rule above** (they select behaviour, not
volume or output; each is a finding to resolve, listed here so none is
hidden; W10c inventory, not changed by it):

| variable | read by | what it changes |
|---|---|---|
| `CORE_TAKE=late` | `dsl/core/core_interp.ml`, `e2e/chip.ml` | where a Get ends in `Core.Window.take` (the latest take instead of the earliest): the reference interpreter's semantics, for an A/B of the e2e reference |
| `CORE_SHARE=1` | `compile/core/core_barrel.ml` | forces code sharing in the image budget even when the board fits (`CORE_SHARE_DEBUG`: its print) |
| `CT_K`, `CT_BUDGET`, `CT_SUBSUME=0` | `compile/core/core_time.ml` | the schedule check's first slot count tried (default 1), its search budget (100k), subsumption off: can change a refusal or the slots chosen (`CT_TRACE`, `CT_DEBUG`, `CT_WHY`: prints) |
| `CC_INV=1`, `CC_CUT=all`, `CC_WIDEN`, `CC_SLICE=0`, `CC_QCACHE=0`, `CC_THR=0` | `verif/cert/cc.ml` | the certifier's strategy: invariants on, a cut at every point, widening steps (3), slicing / the query cache / the program's thresholds off; cost, and UNKNOWN vs a verdict |
| `CC_SKIP=a,b` | `verif/cert/cc.ml` | obligations whose names hold these are not checked (a diagnosis; the result is then not a PROVED) |
| `CC_WIT=DIR`, `CC_TRACE` | `verif/cert/cc.ml` | output only: a refusal's witness files; a trace |
| `RA_LIVE=reg`, `RA_DEBUG` | `compile/core/core_lower.ml` | output only: the register allocator's liveness / debug prints |
| `CORE_DEBUG`, `CORE_DEBUG_REGS`, `CORE_MEMO_CHECK` | `dsl/core/core_interp.ml` | output only: traces; the memo's self-check |
| `DBGS`, `DBGW`, `DBG_FROM`, `REPLAY` | `compile/core/test/test_core_time.ml`, `dsl/core/test/test_port_spec.ml` | a test's debug prints, a replay of one seed |
| protocol knobs: `APA102_HALF`, `BIT` (spacewire_s1), `DHT22_MIN_INTERVAL_US`, `ENDAT_MIN_HALF`, `I3C_CELL`, `PDM_HALF`, `TAMA_BIT`, `TDM_P`, `TDM_P_MASKED`, `UART_FLOW_BIT`, `USB_PD_CELL` | `dsl/core/boards/heldout/*.ml` | a held-out program's timing constant (its default is the registered program); another value is another program |

Removed with the old DSL at W10c (no code reads them): `E2E_EXE` (an
argument of e2e.sh), `E2E_DETAILS`, `BPROMO`, `BDEBUG`, `JS_WHY_K`,
`JS_TV_*`, `TV_TIMEOUT`, `TV_MUT_AT`, `TV_XFAIL`, `PROVE_BOARDS`,
`ORACLE_RTL_CHECK`, `FUZZ_OUT`, `FUZZ_SHRINK`, `FUZZ_AVOID`, `DRY`.

**History:** deleted at r4-noflags (the files named below are the old
DSL's, removed at W10c), each a debug, bisect or A/B switch now decided;
the code is the "on" path, and every jsc image, report and certificate
of every board, default package and C, is byte-identical:
`JS_BARREL_{CO, DBNZ, FUSE, PCFGI, HOLD_CHAIN, ELAPSED_ANCHOR,
WIDE_ELAPSED, DRIVE_RELEASE, DEFER_HELD, TX_DONE, PACK, LAST_SEG, RX_TX,
HS, LEAD_FREE, HOIST_ALU, TABLE, SPLIT, PIN, PIN_MORE, ARMED, SELF_ARM}`
(compile/barrel_lower.ml), `JS_BARREL_{RX1_SINGLE, ELSE_JUNCTION,
PIN_MORE, ARMED}` (dsl/src/barrel_model.ml: the checker's copies),
`JS_BARREL_{NOW_AFTER_FRAME, LEAD_READY, HOLD_TRIM, SPARE}` and
`JS_IMAGE_CLR_INLINE` (barrel_image.ml), `E2E_STRICT`, `E2E_POP_RETRY`,
`E2E_FIRST` (and Bhost's `?first`), `JS_TV_LENIENT`, `JS_TV_MERGE`,
`JS_TV_IR_MERGE`, `JS_TV_LOOPS`, and `BARREL_VARIANT` (issue rule C
only since r4-single-c; the scripts still exported it). Made explicit:
`JS_ASIC_TARGET` (the checker's target: `Proto.target`, set by the
executable before any declaration, e.g. tools/rev/check.sh's first
module; `barrel:WORDS` is gone), `JS_BARREL_CAPS` (`jsc -caps`,
`Barrel_image ?caps`), `JS_ASIC_JITTER` (`test_heldout.exe -jitter
SEED:EXTRA`, `Interp.default_jitter`).

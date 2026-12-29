# js-asic: protocols as programs on a timed barrel engine

A judge-facing overview (about a 10-minute read). Written at dsl-v4
c12e72e (2026-12-29). The verification story is in
[verification-chain.md](verification-chain.md) and the limits in
[limitations.md](limitations.md). Every number that will change before
tape-out is marked `{{TBD: ...}}`, with the place its final value comes
from.

## 1. What it is

js-asic is a Tiny Tapeout entry for the Jane Street protocol emulator
competition: IHP SG13CMOS5L, 8x4 tiles (a 1.208 mm² core), a 60 MHz
target clock {{TBD: clock_hz after the slow-corner decision,
docs/reviews/tapeout.md J14}}. The chip has no protocol in it. A protocol
is a short OCaml file. Our tools check it against the chip's timing,
compile it to the chip's instruction set, and load it over SPI. Several
protocols run at once, each on its own hardware thread.

```
  protocol in the DSL      checker               compiler (jsc)          chip
  (OCaml, dsl/)        --> deadlines, slots, --> ISA A words, image --> barrel engine
  let%transaction ...      chip fit (build       (compile/barrel_*)     (hw/src/barrel.ml)
                           time, dsl/src/                                    |
                           barrel_model.ml)                           one timed port per pin
                                                                      (hw/src/tport.ml)
```

## 2. The idea in four layers

1. **A protocol DSL embedded in OCaml** (dsl/src/proto.mli, IR version 2).
   A protocol names its pins, host FIFOs, params, vars, *lines* and
   *transactions*. A line says how bits are timed (`period`, `clocked`,
   `clocked_by` the other side's clock, `pulses`), coded (NRZ, NRZI,
   Manchester) and driven (push-pull, open drain). Frames are items on a
   line: fields, `chars`, `crc`, `stuffed`, `monitored`, `arbitration`.
   Steps are `send`, `receive`, `hold`, `wait ~timeout ~else_`, `branch`,
   and `machine`/`goto` (the only loop). Mistakes the OCaml types cannot
   catch are rejected when the board is declared, at `dune build`
   (dsl/neg/neg.ml lists the cases and messages).
2. **A checker and a compiler.** The checker (`JS_ASIC_TARGET=barrel`,
   dsl/src/barrel_model.ml) derives each pin deadline from the line's
   description and the port's contract; nothing is annotated by hand. It
   finds the fewest slots a process needs and whether a board fits the
   chip (threads, ports, slots, words, condition entries). The compiler
   (`jsc -target barrel-a`, compile/barrel_lower.ml and friends) lowers
   the IR to ISA A and builds a program image (compile/barrel_image.ml).
3. **A barrel engine with a frozen, small ISA** (hw/src/bisa.ml, Bisa
   version 5). Threads share one 4-stage F/D/X/W pipeline through a
   static 8-entry slot table. Static slots are there so that a thread's
   timing never depends on another thread's code, and protocols compose
   without an interference analysis. (The scheduler's table and issue
   are proved; isolation itself is tested, not stated as a proof:
   claims.md A6.)
4. **Timed ports** (hw/src/tport.ml, Tport version 3): one per pin. A port
   does only what an instruction stream cannot do in time: shift bits on
   exact cycles, clock edges from a synchronised net, Manchester, open
   drain, readback and bitwise arbitration, resync, start on an edge,
   edge stamps, 4 lanes. A thread hands the port one item ahead; `@T`
   (the AT op) puts the next item's first level on the pin at exactly
   cycle T. The instruction stream is coarse, and the pin is exact.

### A protocol, end to end

The UART 8E1 board (dsl/examples/uart.ml), abridged (comments, the
`error` helper and the state type left out):

```ocaml
let%pin tx = output
let%pin rx = input
let%param baud_divisor = bits 16
let%from_host tx_data = bits 8
let%to_host rx_data = bits 9
let%var tx_byte = bits 8 and rx_byte = bits 8 and rx_ok = bits 1

let uart = line ~tx ~rx ~bit_order:Lsb_first
    (Timing.period (cycles_of ~min:(cycles 16) baud_divisor))
let character ?ok ?else_ byte = chars ~parity:`Even ~stop:1 ?ok ?else_ [ field byte ]

let%transaction send_bytes =
  [ forever [ pop tx_data ~into:tx_byte; send uart [ character tx_byte ] ] ]

let%transaction receive_bytes =
  [ machine Next (function
      | Next ->
          [ receive uart [ character rx_byte ~ok:rx_ok ~else_:[ error 2; goto Next ] ];
            branch rx_ok [ push rx_data (gnd @: rx_byte) ] ~else_:[ error 1 ];
            goto Next ]) ]

let%process transmitter = [ send_bytes ]
let%process receiver = [ receive_bytes ]
```

From this one description:
- the checker states the deadlines (each item accepted 2 cycles before
  its first bit is due, results read before the next deposit, the
  receiver's work done before the next start bit can fall) and the slots
  each process needs;
- the interpreter (dsl/interp) runs it cycle by cycle against a partner
  model, and that trace is the reference for everything below;
- jsc emits the ISA A words and the image; the host loads it over SPI and
  starts both threads in the same cycle.

{{TBD: worked numbers for this board at the submission commit: slots,
words, ready cycle, from `jsc -target barrel-a -v uart` and
`_build/rev/summary.md`; figures.md F11.}}

## 3. The hardware

| block | what | source |
|---|---|---|
| barrel | up to 8 threads (the package sets it), 4-stage F/D/X/W, latch register file (8 x 16 bits a thread), ALU, CRC step, waits, up to 4 `~on` vectors a thread, a timer compare T | hw/src/barrel.ml |
| slot table | 8 entries, cycle mod 8 → thread, staged by the host and applied whole at the next slot-0 cycle | barrel.ml `Sched`, formal/barrel.sby |
| issue rule | a scoreboard with forwarding (the only one since round 4); no branch prediction, so timing never depends on a branch's direction; a blocked op keeps its slot | barrel.ml `Hz`, dsl/src/barrel_model.ml (the same rule) |
| timed ports | one per pin; item interface ITEM / CFG / STOP / CLR; a 16-bit shift register, one item ahead, a 12-bit timer with a x1/x16/x256 tick | hw/src/tport.ml §1-6 |
| condition unit | chip-wide watched conditions (edges, levels, held-for counters, filters, soft flags) for `wait` and `~on` | hw/src/cond.ml (Cond version 3) |
| channels | 8 FIFO rings in the data SRAM, hardware pointers | hw/src/bchan.ml |
| memories | program SRAM 1024 x 32 (all threads); data SRAM 1024 x 16 (pages, rings) | bchip.ml, docs/barrel-rtl.md "Memories" |
| host | SPI target on ui5-7/uo7; load, boot, first start, go; chip ID register (package and interface versions) checked before a load | hw/src/host_spi.ml, hw/src/bhost.ml (Bhost version 9) |

The chip comes in *packages* (hw/pkg/pkg.ml), one parameter record that the
RTL, checker, compiler, image builder, proofs and e2e all read. The
`default` package (8 threads, 20 ports, a two-port data SRAM) does not
route on 8x4. The candidates are B (6 threads, 6 ports with an any-pin
mux, one-port data SRAM) and C (4 threads, 6 ports)
(docs/studies/packages.md). {{TBD: the taped-out package; owner decision,
docs/reviews/tapeout.md §3}}. The hardware additions still open before the
RTL freeze (line coding for stuffing/NRZI, port lookahead, channel
rewind, byte rings, and others) are ranked by value per µm² in
docs/studies/freeze.md. {{TBD: the frozen set}}.

Design history in one paragraph: the first architecture was a set of
microcoded protocol engines. It was built and verified (k-induction of the
core, co-simulation of 69 board tests against the interpreter, bab64b6),
but about 2.3x too large: two engines could not fit on 8x4. The barrel
replaced about 357k µm² per extra process with about 39k per extra thread
(docs/studies/barrel-study.md §5, a toy-RTL estimate, ±30%). The DSL, IR,
interpreter and board tests carried over unchanged.

## 4. Why it is flexible

Flexibility is judged first, so here is the argument and the evidence.

1. **Nothing protocol-specific is frozen.** The silicon has threads,
   general ports, a condition unit and FIFOs. A new protocol is a new
   program loaded over SPI. The language, checker and compiler can change
   after tape-out; only the ISA, the port, the condition unit, the
   channels and the pads freeze.
2. **The frozen layers were chosen by one rule.** Only what an
   instruction cannot react to in time goes into hardware (tport.ml §1
   gives the reason for each port feature). Everything else is software,
   paid for in slots.
3. **Composition by design.** Static slots and one port per pin mean
   each process is checked alone, and a board fits if the sums fit (the
   isolation is tested, not proved).
4. **The build says what will not work, and why.** "Decision too fast"
   names the slots or the speed that would fit; "slots > 8 (between
   transfers)" names the work that makes a transfer late
   (docs/studies/barrel-checker.md).
5. **Held-out protocols, sealed in advance.** Protocols were written from
   their standards alone by agents that could not change the language,
   compiler or hardware (docs/studies/heldout-method.md). Results are
   reported as found:

| set | protocols | probed | result | source |
|---|---:|---|---|---|
| 1 | 13 | 2026-12-24 at 647c526 | gaps closed by 10 general mechanisms (M1-M10); per-protocol results not in the repo | docs/studies/minimal-changes.md |
| 2 | 16 | 2026-12-24 at 167d9e8 | all 16 expressible, all interpreter benches pass; 12/16 at standard speed in the checker (4 as written, 8 with workarounds); 2 of the 12 were unsound checker passes | docs/studies/heldout-2.md |
| 3 | 16 | 2026-12-28 at 13bd8af (list SHA-256 matched) | all 16 interpreter benches pass; 5 as-is, 11 with workarounds; 10 at standard speed in the compiler model, 3 with clock pauses, 3 short; **no ISA gap**, 2 port gaps (pin latency floor, run-time read delay); on the RTL: 5/43/3 board runs pass/fail/skip before the fixes it prompted, 16/32/3 after | docs/studies/heldout-3.md |
| 4 | 16 | sealed 2026-12-28, SHA-256 a69c5f35…cbe6 | {{TBD: probe on the frozen RTL}} | docs/studies/heldout-method.md |

Set 3 is the best current answer to "protocols nobody planned for": the
interpreter runs all 16, the ISA needed no new op, and 16 of 51 board
runs pass end to end on the RTL after the fixes. Its failures are mostly
compiler bugs the checker did not see, which is a statement about our
compiler, not about the frozen layers (heldout-3.md "Gaps by layer").

## 5. What it runs

29 boards (dsl/boards/all_boards.ml): UART (and a proxy), SPI controller
and target, I2C (controller with arbitration and target), SWD + CAN, CAN
FD, 10BASE-T Ethernet, BiSS/SSI, CEC, DALI, DMX512, DShot (and
bidirectional), HDLC, I2S (master and slave), IR NEC, JTAG, LIN, MDIO,
Modbus RTU, 1-Wire, PS/2, QSPI, SD, SENT, USB low speed, Wiegand, WS2812.

What each layer says about them today:

| question | answer at c12e72e | source |
|---|---|---|
| expressible and correct in the reference interpreter | every board's tests pass against a partner model; {{TBD: board and check count}} | dsl/interp/test, `dune test` |
| agrees with independent decoders (sigrok, cocotbext, scapy) | interpreter: every check passes or has a classified cause | docs/verification-oracles.md |
| image fits the chip | default package 20 of 42 images (29 boards, 13 combos); B and C 19 of 42 | docs/studies/packages.md §1; {{TBD: on the taped-out package}} |
| runs on the RTL chip end to end, matching the interpreter | 41 of 128 e2e test cases pass under issue rule C (merge 7f96095); {{TBD: current count, `make rev` → _build/rev/summary.md}} | docs/flow.md §4 |
| runs on the RTL against independent decoders | UART fully (board, 40/40 random, both cocotb directions); SPI mode 1 and slow-clock targets; Ethernet RX (cocotb/scapy, first 20 bytes); WS2812 except an open DSL-semantics bug; 1-Wire in part | docs/verification-oracles.md "Limitations" |

The honest reading: the language and the reference cover the list; the
chip runs a subset of it end to end. The rest fail on compiler timing
(steps between transfers, ready cycles), on hardware not yet in the
frozen set (stuffing, rewind, byte rings), or do not fit the package.
limitations.md lists them.

## 6. How it is verified

Each layer has one executable definition, and each is checked against
the one below it (docs/single-source.md: a copy must be generated,
proved, or deleted). In brief:

| layer | method | status |
|---|---|---|
| DSL → interpreter | the interpreter is the reference; board tests against partner models with hand-worked cycles | tested |
| checker ≥ compiler | issue cost per op proved exhaustively; op counts checked on 49 instances (xcheck) | partly proved, partly tested |
| DSL program → ISA program | translation validation per program (verif/tv), unbounded, order and content only | proved for the `make prove` boards; {{TBD: survey}} |
| DSL program → protocol standard | frame monitors written from the standards, symbolic inputs, bounded | proved to the bound (5 subjects) |
| ISA → RTL | per-instruction refinement, 86 classes, k-induction | proved (unbounded; default package, before the last port changes) |
| RTL blocks | SBY proofs of scheduler, port, channels, condition unit, 1P arbiter, host SPI | proved (ports on a reduced instance) |
| RTL → gates | eqy, chip top, every partition | proved (logic only; on a synthesis stand-in; RTL before the latest fixes) |
| chip at its pins | chip-level miters of a compiled image vs a monitor from the standard | bounded (139-251 cycles), unmerged branch r4-chip |
| RTL vs interpreter | e2e over the SPI host, every board test | tested; partial pass |
| independent oracles, held-out sets, fuzzing, reviews | sigrok/cocotb, sealed sets, a DSL-level differential fuzzer, adversarial reviews | each found bugs |

What is *not* proved, said plainly: that the compiled code meets its
deadlines on the chip. Timing is checked by the checker and the
compiler's own model, bounded against each other, and tested by e2e; no
proof connects them to the RTL's cycles. The full chain, its
assumptions, and the 105 distinct findings the layers made are in
verification-chain.md.

## 7. Area and timing

| package | yosys synth (hw/pkg_area.sh) | LibreLane synth | routed (LibreLane 3.1, GCE) | setup slack typ / slow | hold |
|---|---:|---:|---|---|---|
| B | 356.2k µm² | 344.7k | DRT 0, LVS 0, antenna 0; precheck: KLayout DRC pass, pin check fail (power pins cut by the macros; fix under test) | ~0 / −7.74 ns | 95 violations |
| C | 330.7k µm² | 321.7k | the same | 0 / −6.05 ns | 176 violations |

Source: docs/studies/freeze.md "Budget" and branch r4-gds
docs/studies/pnr/gds.md (not merged into dsl-v4). The slow corner
implies about 41 MHz (B) or 44 MHz (C). {{TBD: final area, post-route
timing at every corner, precheck, GDS render, after the freeze; figures.md
F7, F8}}.

## 8. Where to read more

| topic | file |
|---|---|
| the pipeline, interfaces and versions, e2e state | docs/flow.md |
| the barrel RTL, issue rule, port ops | docs/barrel-rtl.md, hw/src/bisa.ml, hw/src/tport.ml |
| the proof chain in detail | docs/verification.md, verif/eqy/README.md |
| independent oracles | docs/verification-oracles.md |
| packages and the frozen set | docs/studies/packages.md, docs/studies/freeze.md |
| held-out sets | docs/studies/heldout-method.md, heldout-2.md, heldout-3.md |
| reviews | docs/studies/council-1.md, docs/reviews/*.md |
| tape-out readiness | docs/reviews/tapeout.md |

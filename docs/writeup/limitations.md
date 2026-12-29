# Limitations

Written at dsl-v4 c12e72e (2026-12-29). What the chip cannot do, what
we have not shown, and where the evidence is weaker than it may look.
Numbers that will change before tape-out are `{{TBD: ...}}`.

## 1. Out of reach by design

These follow from a 60 MHz core, binary pins and one thread deciding
serially. We state them as limits, not as future work.

| limit | why | source |
|---|---|---|
| self-timed lines faster than about 5 cycles a bit (USB full speed at 12 Mbit/s; anything at 20 Mbit/s and up) | one port bit a cycle at best; software NRZI/stuffing cannot keep up at any slot count | docs/reviews/rev-arch.md §1; usb-fs study (branch r4-usbfs) |
| a peer clock above about 6 MHz (I2S TDM at 12.288 MHz BCLK, a fast SPI or JTAG target) | the 2-flop pad synchroniser plus the output register make P ≥ 10 cycles the floor | heldout-3.md gap 21 |
| a data-dependent reply within ~30-100 cycles of the last bit (USB FS turnaround, SWIM ACK; CAN ACK at 1 Mbit/s is marginal) | one thread decides serially, a branch holds fetch 3 cycles, the port holds one item ahead | rev-arch.md §1; heldout-3.md (SWIM) |
| 10BASE-T receive jitter of ±13.5 ns | one sample a cycle (16.7 ns); measured ±8 ns (interpreter), ±10 ns (RTL) | docs/verification-oracles.md "Limitations" |
| I2C Fast-mode spike suppression (50 ns) | no glitch filter on the I2C path today; the condition unit's filter is 0 on packages B and C | verification-oracles.md; freeze.md F10 {{TBD: frozen set}} |
| frames over about 1.5 kB | 1024 x 16 data SRAM | flow.md §4 |
| multi-level or analog lines (MLT-3, PAM), run-time sub-bit delay compensation (EnDat) | binary pins; the read point is fixed to the clock edge | rev-arch.md §1; heldout-3.md gap 22 |
| more than 4 counted or held conditions; an `~on` with a very long `stable` (DALI 0.5 s, DMX512 1 s); LIN (7 counters) | 8 condition entries, 4 counters, no tick cascade | flow.md §4; freeze.md F4 {{TBD: frozen set}} |

## 2. Protocols that do not run on the chip today

The reference interpreter runs every board. The chip does not:

- **Images that do not fit** the program or data SRAM, the slot table or
  the package: lin (counters, 1155 words), hdlc (1104 words, 12 slot
  entries), dmx512, probe_and_can (program or data SRAM), ethernet (1586 data words without byte
  rings), biss, sd, fb_rx (slots > 8), can on a one-port-SRAM package
  (8 slot entries, 7 allowed) (flow.md §4, packages.md §1). B and C fit
  19 of 42 images (29 boards and 13 combos). {{TBD: on the taped-out
  package with the frozen set}}.
- **Bit-stuffed protocols** (CAN, USB LS, HDLC) wait on the line-coding
  hardware (stuffing, NRZI, lend), built and proven on branch r4-usbfs but
  not in any package yet (freeze.md F2). {{TBD: frozen set}}.
- **End to end against the interpreter:** 41 of 128 e2e test cases pass
  under issue rule C (7f96095). The failures come mostly from the
  compiler's timing (the steps between transfers, ready cycles, holds) and
  from hardware not yet in the frozen set (copy path, channel rewind, byte
  rings). {{TBD: the pass count at the submission commit}}.
- **Combos:** the combo metric repeats one instance on the same pins
  ("8 uart tx" is 8 threads on one pin), so combo fits overstate
  multi-protocol capacity (rev-arch.md D4, open).
- **Held-out set 3 on the RTL:** 16 of 51 board runs pass after the
  fixes it prompted (heldout-3.md "Fixes"); 7 of its 16 protocols are
  only clean in the extended language, which is interpreter-only
  (branch r4-lang lowers part of it; not merged).

## 3. What is not verified

The chain is in verification-chain.md; its §3 lists the gaps. In short:

1. **Timing is not proved.** That the compiled code meets its deadlines
   on the chip rests on the checker's cost model and the compiler's
   timing model, bounded against each other (the issue cost proved
   exhaustively; the op counts tested on 49 instances), and on e2e. No
   proof ties either model to the RTL's cycles. Timing bugs were found
   only by tests, oracles, the fuzzer and simulation.
2. **The checker has known holes:** run-length-dependent timing, W
   replay {{TBD: status}}, the image's ready cycle on loops (an estimate,
   not a bound), and cases where it accepts what the compiler or image
   builder then refuses (fuzzer F9, F10; set 3 gap 2).
3. **Two IR semantics.** e2e compares the chip with the interpreter;
   translation validation and the frame monitors use Irsem. Their
   expression semantics are one functor; their frame and line semantics
   are written twice and not proved to agree.
4. **The port model in TV is linked to the RTL by review.** TV assumes no
   port flag (under, over, late) fires; nothing proves it. The condition
   unit's meaning in TV is an assumption checked against the IR, not the
   RTL.
5. **The port proof is on a reduced instance** (4-bit words, 3-bit timer,
   2 nets, no lanes, flops in place of latches). Lanes, stuffing, psel and
   hs1 are simulated only. The condition-unit proof is reduced too.
6. **TV coverage.** Of 48 certificates in the last full survey (round 3):
   16 PROVED, 23 STUB (paths using pulse lines, `wait ~elapsed`, streams
   with `~until`, run-time widths are unchecked), 6 timeouts. TV proves
   order and content, not timing. {{TBD: re-survey}}.
7. **The spec layer is bounded** (2 messages by default) and covers 5
   subjects on dsl-v4 (17 on branch r4-tv-spec, not merged; CAN there is
   single-bit flips of fixed frames, not all frames). The step to every
   message is argued by inspection. Line lemmas exist for UART only.
8. **Gates = RTL** was shown on a LibreLane-style synthesis of an older
   RTL (13bd8af, the default package), not on the netlist we will tape
   out, and not after PnR. The FSM re-encoding check has no teeth yet.
   {{TBD: eqy on the final netlist}}.
9. **The chip-level miters are bounded** at 139-251 cycles (at most the
   first message) and are on an unmerged branch (r4-chip).
10. **The ISA refinement and block proofs were run before the last RTL
    changes** (rev-tport's Tport 3 and Bisa 5, the frozen set) and on the
    default package. {{TBD: re-run `make formal-isa`, `make formal`,
    `make formal-pkg PKG=<taped-out>` on the frozen RTL}}.
11. **Independent oracles** cover most protocols on the interpreter but
    few on the RTL (UART fully; SPI, Ethernet RX, WS2812, 1-Wire in part).
    There is no oracle for biss, dshot, hdlc and sent. Some board tests
    catch fewer than half of their waveform mutants (modbus 0 of 6).
12. **The fuzzer** (branch fuzz-dsl) is not merged, and most of its
    findings are not yet re-run against the current compiler.
13. **Test infrastructure:** Cyclesim never applies bchip's reset, so no
    simulation runs with reset applied (docs/reviews/chip.md 1; benign
    while every reset value is 0). e2e is open loop: the RTL sees the
    interpreter's world, not its own peers' answers (the oracles' RTL
    target is closed loop).

## 4. Open bugs

From verification-chain.md §4, open at c12e72e: T-C (OUTC underrun),
T-D (wide POP? race), X1 (UART false start), O6 (WS2812 last bit on an
underrun), O8 (SPI target below ~30 cycles of SCK), H3-2/3/4/7/8, PK1,
S11 and S12 (open parts), R-A4, R-C1, R-C7, M1, M2, and the fuzzer's
F2-F15 until re-run. R-C4, R-C5 and R-C6 wait on the frozen set.

## 5. Tape-out status

- **No GDS of the submission has passed the TT precheck yet.** Packages
  B and C route (DRT 0, LVS 0, antenna 0, KLayout DRC pass), but fail the
  power-pin check (straps cut by the macros; a fix is under test), on
  branch r4-gds, not merged (docs/studies/pnr/gds.md there;
  docs/reviews/tapeout.md §0).
- **Timing:** the slow corner misses 60 MHz by 7.74 ns (B) and 6.05 ns
  (C), about 41-44 MHz; hold has 95 (B) and 176 (C) violations before
  post-GRT repair. {{TBD: post-repair timing at every corner; the clock
  decision}}.
- **No gate-level test of the barrel top:** test/ still targets the old
  engine (tapeout.md T2, P10). {{TBD}}.
- **The package, the frozen hardware set and the submission branch are
  open owner decisions** (tapeout.md §3, freeze.md "Owner decisions").

## 6. Method

- **Held-out sets** were chosen by the orchestrator (mild contamination,
  accepted by the owner, 2026-12-24). Sets 1 and 2 have no recorded hash,
  and set 1's per-protocol results are not in the repository. Some set-3
  timings were written from memory, not from the standard (heldout-3.md
  "Spec caveats"). Fixes made after a probe are fixed-after-seeing; only
  set 4 (sealed, unprobed) can measure the frozen design fresh.
- **Partner models, monitors and reviews were written by agents** under
  the owner's direction; the monitors are written from the standards, but
  by the same kind of author as the code. The independent oracles are the
  check on this. {{TBD: the owner's AI-use statement, written by the
  owner}}.
- **Area estimates** for asks not yet built are sketches (±30%), and the
  design-history comparison (357k against 39k µm² per process) is a
  toy-RTL estimate.

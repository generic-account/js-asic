# Held-out probe, set 2 (16 protocols, 2026-12-24)

Express-only probe against the DSL/compiler/checker at 167d9e8 (before the ISA/port reconciliation). Benches ran on the interpreter. Sources stayed in the job's worktree.

All 16 protocols are written in the DSL and build under both targets, and every interpreter bench passes. I changed no language, hardware or compiler files.

On the barrel chip, 12 of 16 reach their standard speed: 4 as written, 8 only with workarounds. Four fall short: USB full-speed, the quadrature encoder, RFFE and stereo PDM. Each protocol's files and a `results_<name>.md` are in `.hub/tmp/heldout/`.

The benches run on the interpreter, which always uses engine step costs, so they confirm protocol logic but not barrel timing. The barrel checker also passed some programs that would not run on the chip (gaps 1, 4 and 11).

Words below are the checker's estimate / the compiled barrel-a count.

| protocol | expressible | barrel checker | slots | words | speed vs standard | missing feature |
|---|---|---|---|---|---|---|
| USB FS | yes (end-of-packet workaround) | **fails** at 5 cycles/bit (receive overruns, send late) | >8 | 2160 / 873 at 40 cycles/bit | 1.5 Mbit/s (12.5%); engine meets 12 Mbit/s | NRZI and bit stuffing in the port |
| PROFIBUS DP | workaround (raw 11-bit words after the start delimiter) | pass at 12 Mbaud; the plain `chars` version fails | 2 | 2062 / 955 | 100%; plain version 50% | faster `chars` receive; arithmetic FCS |
| KNX TP1 | workaround (each bit as 3 cells from a table) | timing pass; fails on the words estimate only | 1 | 2482 / 797 | 100% | pulse symbols starting at different levels; response windows |
| SDI-12 | workaround (inverted 7E1 written bit by bit) | pass | 1 + 1 | 506 / 222, 327 / 157 | 100% | inverted line; 7-bit characters |
| IO-Link COM3 | workaround (checksum before data needs a 64-bit var) | fails on the words estimate only | 1 | 1589 / 619 | 230.4 kbaud is +0.16% off | fractional timer; FIFO peek; `repeat` |
| RC-5 + 36 kHz | workaround (carrier as sub-bits, Manchester written by hand) | pass | 1 + 1 | 118 / 67 TX, 118 / 51 RX | 100% (checker); RX can't run on the real port | carrier; 12-bit port timer |
| PDM mic | workaround | pass, but the mono pass is wrong (needs 2 slots); stereo passes but can't be built | 1 mono (really 2) | 121 / 40 | 3.0 MHz (−2.3%); stereo impossible | read point before our clock edge; both-edge reads; fractional timer |
| Quadrature + index | yes | pass, but nothing models the edge rate | 1 (needs 2) | 39–513 / 19–166 | 0.43–0.88 MHz against 1 MHz | counting in hardware |
| Commodore IEC | yes (1-cycle hold) | pass | 1 + 1 | 372 / 197 | 100% | response deadlines unchecked |
| HD44780 4-bit | yes (barrel); engine fails, 7 pins > 6 | pass | 1 | 366 / 161 | 100% (E cycle 517 ns) | `clocked ~read` |
| cJTAG OScan1 | workaround | pass, our clock pauses | 2 | 782 / 496 | ~3.2 MHz TCKC with pauses, 1.15 MHz without (probes run 10–50 MHz) | per-bit output enable |
| Microwire 93C46 | yes | pass, SK pauses on every read | 2 (compiler says 4) | 64 / 53 | 2 MHz only by pausing SK; 46% without | queue the next read item ahead |
| MIPI RFFE | workaround (bus park, one transfer per frame) | pass | 2 (compiler says 1) | 139 / 76 | 15 MHz (58% of 26) | 1-cycle clock phases; release at the sample edge |
| DHT22 | workaround (bits framed from the rising edge) | pass | 1 + 1 | 94 / 71 | 100% | pulse-width tolerance |
| MDB | workaround (mode bit sent as a raw word, received through the parity check) | pass | 1 + 1 | 290 / 162, 435 / 204 | 100% | 9-bit characters; arithmetic checksum |
| PT2262 / EV1527 | workaround (software edge loop; sync done with drive/hold) | pass | 1 + 1 | 680 / 306 decoder | 100% | 3+ symbols; ratio decoding; run-time segments |

**Gaps, most widespread first** (layer; smallest fix; LUT = the proposed port line-coding table; M = minimal-changes.md)

1. **Timing that depends on how long steps take; response windows and edge rates unchecked** (language/checker). Affects 12: USB FS, PROFIBUS, KNX, SDI-12, IO-Link, MDB, DHT22, IEC, RC-5, PT2262, quadrature, PDM. Fix: M1 `~at` windows, `~on_edge`, and rule 3 with `~min_gap`. LUT: no.
2. **12-bit port timer** (port hardware, frozen). A phase or segment tops out at 4096 cycles (68 µs), and neither the checker nor the compiler models this. Affects 7: RC-5, PT2262, SDI-12, KNX, MDB, DHT22, IO-Link. It blocks RC-5's Manchester receive in the port; the rest can chain segments in software. Fix: compiler chaining plus a checker model; a timer prescaler for the Manchester and period receive modes. New. LUT: no.
3. **Pulse symbols are too limited**: only 2 symbols, both starting at the same level, constant lengths, no width tolerance (language). Affects 6: KNX, RC-5, PT2262, DHT22, SDI-12, IO-Link. Fix: M2 symbols. LUT: partial, KNX only.
4. **Reads and releases on a clock we drive** (language/compiler): read point fixed at the edge, release only at the next rise, next item queued only after the previous read. Affects 5: Microwire, RFFE, PDM, cJTAG, HD44780. Fix: `clocked ~read`, a half-bit release item, and queuing one item ahead (the port already buffers one). New. LUT: covers the half-bit release only.
5. **Checksum scope and kind** (language). Affects 6: PROFIBUS, MDB, DHT22, KNX, SDI-12, IO-Link. Fix: M4 accumulators plus a new `sum ~width:8` kind, and a FIFO `peek` for IO-Link's checksum-before-data. M4 is partial; `sum` and `peek` are new.
6. **No retransmit from a stream** (language). Affects 5: USB FS, PROFIBUS, MDB, KNX, IO-Link. Fix: `stream ~keep` plus a `commit` step. New.
7. **The checker's barrel words estimate is 2–3× the compiled count**. It wrongly rejects 4: KNX, IO-Link, PROFIBUS, USB at 40 cycles/bit. Fix: bound it by the compiler's count. New.
8. **Character framing variants** (language/compiler). Affects 4: 9-bit MDB, 7-bit inverted SDI-12, per-word parity RFFE, `chars` too slow at 12 Mbaud PROFIBUS. Fix: M2 framing with a data-width parameter, M10 inverted line, and a raw-word lowering of `chars ~ok`. Partly new.
9. **No arrays, lookup tables or untimed `repeat`** (language/compiler). Affects 4: KNX, IO-Link, MDB, PT2262. Code size and group-address tables. New; M3 helps only with code size.
10. **RS-485 driver enable as a line property** (language). Affects 2: PROFIBUS, IO-Link. Fix: `line ~de:pin` lowered to a segment item. New. LUT: only with the partner-pin output.
11. **Receive-then-work loop not modelled** (checker soundness). Affects 2: quadrature, PDM; both passed but are wrong. Fix: a steady-loop rule plus a check that each pin's port serves one thread. New.
12. **Fractional rates** (port hardware). Affects 2: IO-Link, PDM. Fix: M9, or a 59.904 / 61.44 MHz board clock.
13. **Per-bit output enable within an item** (port hardware). Affects 2: cJTAG, RFFE bus park. Fix: an oe mask on a send-with-readback item. New; M8 is per item, not per bit. LUT: only with ≥2 state bits (count mod 3); the 1-bit version doesn't.
14. **Single-protocol gaps:**
    - USB FS NRZI and stuffing in the port (hardware). New. LUT covers NRZI but not stuffing.
    - Quadrature counting in hardware. New. A count mode, or M7's A-xor-B net plus a partial-word read.
    - RC-5 carrier: `line ~carrier`, or the pin ANDed with a chip net. New. LUT: no.
    - RFFE needs 1-cycle clock phases; 26 MHz itself needs a different board clock.
    - SDI-12/IEC: an inout line's transmit pin should rest released, not at its idle level.
    - HD44780's 7 pins and the 8-transaction limit hit the engine target only.

**Frozen-layer summary:** at most 5 port-hardware gaps (2, 12, 13 and the USB/quadrature singles). None is an ISA gap. The LUT as specified (data bit, previous level, half-bit phase, 1 state bit) would close only USB's NRZI half and the RFFE/cJTAG release. Every other gap is in the language, compiler or checker. M1–M10 cover about half; the new items are 2, 4, 6, 7, 9, 10, 11, 13 and the arithmetic `sum`.

**Interpreter bug found:** a pulses symbol whose first level is `released` is read as if it started low (`dsl/interp/interp.ml:872`). DHT22 works around it.

**Flexibility score:** 12/16 reach the standard on barrel (4 clean, 8 with workarounds). The 4 short are USB FS, quadrature, RFFE and stereo PDM; 2 of the 12 rely on an unsound checker pass or a port limit the checker doesn't model.



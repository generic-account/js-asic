# rev-arch: architecture critique (hostile judge), HEAD 81a5132

Sources read: docs/flow.md, docs/barrel-rtl.md, docs/studies/packages.md,
docs/studies/heldout-3.md, hw/src/bisa.ml, tport.ml §7-8, pkg.ml, Makefile,
tools/rev/rev.sh, compile/barrel_image.ml, compile/barrel.ml.
**docs/studies/area-levers.md and docs/studies/usb-fs.md are not in HEAD.**
I read them from `area-study` (87f5cae) and `r4-usbfs` (7b9ca6d). A judge
reading the main branch can't see either one, and packages.md cites the
first.

Severity: bug = wrong result reachable today; risk = likely to bite at or
after tape-out; weakness = a judge will mark it down. Conf = my confidence.

## 0. Defects found (ranked)

| # | sev | where | scenario → wrong result | conf | smallest fix |
|---|---|---|---|---|---|
| D1 | bug (tape-out) | Makefile:13-15, 71-79; hw/src/barrel.ml:94-100; dsl/src/barrel_model.ml:50-52; hw/src/bhost.ml (no variant record) | Variant C is "the only one going forward", but every generator defaults to **A** when `BARREL_VARIANT` is unset. `make pnr PKG=B` in a fresh shell writes variant-A RTL to src/, and the GDS action tapes it out. Images are compiled and e2e-verified under C: `trim_holds` and ready cycles come from `R.issue_start R.variant` (barrel_image.ml:390, 441). On A silicon, sep is 4 instead of 1, so the hold trims, the ready cycles and every "fits at k slots" verdict are wrong. The image does not record the variant, so nothing refuses it. The same holds for `CHIP_PKG`: it defaults to `default`, which does not route. | high (mechanism read; not run) | Make C the hard default in both `variant` functions, or delete A/B. Record the variant and package in the image and in the generated Verilog's header. Have `make pnr` refuse to run without PKG. |
| D2 | risk (no silicon ID) | bchip/bhost: no ID register | The host cannot ask the chip which ISA, tport version, variant or package it is. The Bhost v7 "refuses an image of another package" check compares the image with the host's own `CHIP_PKG`, not with the silicon. With a mismatched board or bitstream, the image loads and runs wrong with no error. | high | Add a read-only 16-32-bit ID word (Bisa.version, Tport.version, variant, threads/ports/mux bits) on the host bus. Bhost checks it before loading. The cost is a few tie cells. |
| D3 | bug (latent) | compile/barrel_image.ml:540-543, 599 | Code is shared by **process name only** (`key = bi.process`) when the process has no channels and no condition entries. The lowered code holds chip port numbers, and so do the WAIT/ON/EVT port sources (header lines 20-21). Two placements of one such process on different pins (for example, two param-only PWM or clock generators, `place p [o => uo 0]; place p [o => uo 1]`) both run the first copy, so the second instance drives the first one's pin. No current board hits this: every repeated process (esc_driver, strip, i2c_node, ...) has a channel or a condition entry. | high (read end to end) | `key = (bi.process, ii.pins)`, or compare the lowered op arrays before sharing. |
| D4 | weakness (fiction in the combo metric) | compile/barrel.ml:270 (`"8 uart tx", List.init 8 (fun _ -> only "uart" ["transmitter"])`), compile/test/test_barrel.ml:893-894 | The combos copy one *instance*, pins included, n times. "8 uart tx" is 8 threads on one pin. `program_bits` counts one code copy. area-levers.md admits that "8 uart tx counts as 1" port in mux mode. The combo-fit numbers (20/42, 19/42) that the package decisions rest on therefore overstate multi-protocol capacity. | high | Build combos with distinct pins and the image builder's real copy rule. Report the fit from barrel_image, not from `group_fit`. |
| D5 | weakness | hw/src/bisa.ml:520-571 vs bdecode | `Bisa.decode_a` raises on opcodes 31/45/47/61-63 and on opcode 0 in a non-zero word. The RTL runs these as FAIL #255. TV (verif/tv/cert.ml:62) and the compile tests decode through `decode_a`, so the fault semantics exist only in bdecode. That is a second executable definition, against docs/single-source.md. | high | `decode_a` returns `Fail {e = fail_undef}` for undefined words, and bdecode derives from that. |
| D6 | nit (stale docs) | docs/barrel-rtl.md:24, 241, 222, 261 | (a) "default A" is true and dangerous (D1). (b) The undefined-opcode list omits 45. (c) "DRV p, r → r[0] level, r[1] drive", but DRV takes its level from aux (bisa.ml:96, 477; barrel.ml:900). (d) "Bisa.version 2", but the code is 4. | high | Edit the doc. |

## 1. What this ISA + port + cond design fundamentally cannot do

| class | why (hardware) | defensible? |
|---|---|---|
| Any line faster than ~5 cycles/bit self-timed (USB FS at 12 Mb/s even with the line features; anything ≥ 20 Mb/s) | 60 MHz core and one port bit per cycle at best | Yes, for TT. State it as a cycle bound. |
| Peer-clocked lines with SCK/BCLK above ~6 MHz (I2S TDM at 12.288 MHz, fast SPI target, fast JTAG target) | 2-flop synchroniser + output register → P ≥ 10 (heldout-3 gap 21) | Mostly. A per-port "clock-follower" path that bypasses one synchroniser flop would buy 2×. That is a hardware decision now or never. |
| **Data-dependent replies within ~30-100 cycles of the last bit** (USB FS turnaround of 32 cycles, SWIM ACK, CAN ACK at 1 Mb/s is marginal, RDM DUB) | One thread decides serially. Every branch holds fetch 3 cycles (barrel-rtl.md, sep table). The port holds one item ahead and has no receive-ahead. usb-fs.md §4 measured 74-137 cycles at 8 slots | **No.** This line is not documented anywhere, and it is the real ceiling, more binding than bit rate. |
| **Bit-stuffed protocols on the routable chip: CAN, USB LS/FS, HDLC/AX.25** | Stuffing is "not built" (tport.ml:82, 401-407). NRZI is "the code table's" (tport.ml:86), and every package drops the table (pkg.ml:83). CAN needs 8 slot entries, and a 1P package allows 7 (packages.md §1). usb_ls needs > 8 slots even on default. | **No.** Option a (stuff + nrzi + lend + pair) is built and proven on r4-usbfs and costs +2.1k µm² per port (0.6% of B). Leaving it out drops three of the most-recognised protocols for nothing. |
| Frames over ~1.5 KB, or ethernet at all on the chip as built | 1024×16 data SRAM, word-only rings, no byte mode (flow.md §4 "Byte rings") | Size cap: yes. Ethernet's 1514 B not fitting for lack of a +3.4k byte bit: no. |
| A cut or retransmitted stream (collision, arbitration loss with retry) | bchan POP is final, with no take/rewind (flow.md §4) | No: it is cheap (5.1k µm² on 2 channels). |
| Multi-level and analog lines (MLT-3, PAM, BMC with ±10% drift), codes with > 3 phases or lookahead | Binary pins, a fixed set of receive forms (tport.ml §7) | Yes (out of scope), except USB PD BMC: "none at any cell time" (heldout-3 #1). |
| Sub-bit run-time delay compensation (EnDat) | The read point is fixed to the clock edge | Yes (niche). |
| More than 4 counted/held conditions; an ~on with a long stable (dali 0.5 s, dmx 1 s); lin (7 counters) | cond: 8 entries, 4 counters, no tick cascade (flow.md §4) | Partly: a counter cascade is small. |
| Many concurrent protocols | Package B: 6 threads, 6 ports, 8 channels, 1024 words with no code sharing (ports and channels are immediates) | Partly (area). The code-sharing part is self-inflicted (F5). |

Verdict: the rate lines are defensible. The latency line and the
stuffing/CAN/USB line are not. Both come from choices made to save area,
and the measured fix costs under 1% of the die.

## 2. Freeze risks (hardware can't change; ranked)

1. **Line features (stuff, nrzi, lend, pair) absent from the shipping port classes.** See above. The RTL, the tests and the formal proof (tport_line.sby) all exist on r4-usbfs behind `TPORT_LINE=1`, which is off. Merge it onto the lead and uio classes of the chosen package.
2. **Port lookahead depth (1 item) and no receive-ahead rule.** "Steps between transfers" is the most common failure class: flow.md §4, heldout-3 gap 1 (10 of 16 protocols), the usb-fs blocker. The compiler can hide some of it, but USB needs port rules: the hunt gated by ~SE0, and lend keeping the queued item (usb-fs.md §5.1). Decide these rules before tape-out. Consider 2 pending items (tport §8 `psel` already has the storage for 2).
3. **1P data SRAM reserves one slot entry**, so at most 7 slot entries. That kills every single-thread design that needs 8 (CAN today), and the limit is permanent. packages.md §5 lists a fix: a 2-entry host write FIFO plus an idle thread's window. Build it, or pay 75k for the 2P macro.
4. **Channels: no take/rewind, no byte rings.** The ops need an encoding. CHK's M-format imm16 is unused (bisa.ml:469), so MARK/COMMIT/REWIND fit there with no new opcode. Freeze the encoding even if only 2 channels get the cursor.
5. **Code is not relocatable.** Port, channel and condition-entry numbers are immediates, so each instance needs its own copy (barrel_image.ml:5-8), in 1024 words. LR is one level deep, which pushes the compiler to inline (lin 1155, hdlc 1104, RDM 957, SWIM 976 words). Per-thread port-base and channel-base offsets (5 + 3 bits, an add in D or W) and a 2-deep LR are small and fix code size for every combo.
6. **No silicon ID or version register** (D2).
7. **Cond counters: 4, no cascade.** Packages also set stamps to 0, so `CIN` returns 0 and the exact ~elapsed values that flow.md's timers note "needs the cond stamps" are gone on every routable package.
8. **Pin input latency floor** (2 synchroniser flops). It sets the peer-clock ceiling. A bypass option is cheap now and impossible later.
9. **16-bit time base and the AT window (4..4098 cycles); undefined opcodes trap with no escape.** Software chunking works around both. Low.

## 3. Complexity that buys no flexibility

- **Three issue variants (A/B/C)** across barrel.ml `Sched`/`Hz`, barrel_model, compiler time rules, tests and barrel.sby. Only C ships, and A is still the default (D1). Delete A and B, or freeze them out of generation.
- **ISA B** (bisa.ml §4, `pair_error`, `encode_b`, `decode_b`, compile/barrel_code `layout_b`, `b_words`/`slots_b` in every report): specified and scheduled for, never built ("not built: A is the ISA").
- **The old std engine is still the default top.** `make gen` and `make check` emit it into src/ (Makefile:7-9, 51-53), and `make pnr` overwrites it. Two tops in one src/ invite tape-out of the wrong one.
- **Line-code table:** +3.5k µm² per uio/lead port (about 28k on default). No board uses it (area-levers §2b), every package drops it, yet the spec, props and compiler paths carry it.
- **Cond stamps and filters:** the compiler never emits them (no `Layout.cond` field), yet they are in default and proven.
- **4 ~on entries per thread:** at most 2 are used (lin wants 3), which is 18.6k on default.
- **A `default` package that does not route** (71.8% use, GRT overflow) is still the reference for every tool, the byte-identity checks and Bhost v6, so the project maintains two chips. Pick B (or B + line features) and make it the default.
- Pseudo-port overloading of PCFG/PSTAT/IN/PABORT for the cond unit (bisa.ml:42-62) saves opcodes, but every P-format decode now branches on the port number. This one is minor and acceptable.

## 4. What a judge would say

**Strongest**
1. **One encoding source and versioned interfaces.** bisa.ml feeds the decoder, the compiler and the TV. The IR, Tport, Bhost and Trace each have a version (flow.md §2). Across 16 sealed held-out protocols, "ISA: none needed a new op" (heldout-3).
2. **Measured, priced design space.** There is a per-feature µm² against capability-lost table (area-levers §2), GRT probes per package, and A/B write-ups with verdicts (usb-fs.md §2). Few entries will show this.
3. **Layered verification with real teeth:** SBY per block, including the 1P arbiter and per-class tports at package parameters; translation validation; independent oracles; a sealed SHA held-out method; an independent USB host written from the spec, which found 4 bugs.

**Weakest**
1. **No tape-out candidate exists three weeks out.** default does not route. B has only reached GRT ("Nothing has been run through PnR here", packages.md §4). The variant and package are env-var defaults that point at the wrong thing (D1). flow.md's own verdict ("a revision can be cut") has never been reached.
2. **The chip does not do most of what the language says.** e2e passes 41 of 128 on C (merge 7f96095). Held-out set 3 has 1 full RTL pass of 16, and most failures are "bugs the checker does not see". Combo capacity is overstated (D4).
3. **The flagship protocols are missing on the routable chip:** CAN (needs 8 slot entries, 7 allowed), USB LS/FS (stuffing not in the port; turnaround 3-4× over spec even at 8 slots), Ethernet (no byte rings), HDLC (> 8 slots / SRAM). The fixes are measured, small and partly built, but not in the design being shipped.

## Not done

Nothing was run. The build tree is absent, and D1 and D3 were confirmed by
reading the code paths, not by execution. A follow-up could build with
`BARREL_VARIANT` unset versus `C` and diff the bchip.v slot logic, and add
a two-placement param-only board to show D3.

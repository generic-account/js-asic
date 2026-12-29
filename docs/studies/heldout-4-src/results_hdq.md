# TI HDQ host (bq27xxx gauges)

Files: hdq.ml (hdq_host: dq uio 0, open drain; the direct form), hdq_test.ml; hdq_wa.ml / hdq_wa_test.ml (the barrel workaround; the bench is hdq_test.ml with the module renamed).
Base: r4-heldout4 0f6ae74 (dsl-v4 d640727).
Spec: TI SLUA408A "HDQ Communication Basics", Table 1 (updated timing): t(B) >= 190 us, t(BR) >= 40 us, t(HW1) 32..50 us, t(HW0) 100..145 us, t(CYCH) >= 190 us, t(DW1) 32..50, t(DW0) 80..145, t(CYCD) 190..250, t(RSPS) 190..320 us from the R/W bit's fall to the first data bit's fall; LSB first, 7-bit address then R/W; "Reading 16-Bit Words" (H0, L0, H1, then L1 if H1 /= H0). The R/W value (1 = write) is from memory (spec caveat).
Feature probed: the break, LSB-first pulse-width bits on a 190 us cycle, the device's answer read with a timeout.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| hdq: one `Timing.pulses` alphabet line (0, 1 and the break as `~others`, `sym brk`), the answer `receive ~from:cmd ~at:(window (R/W fall + 130 us) (R/W fall + 320 us)) ~else_:[fail No_response]` on a pulses reader (read 65 us after each fall) | as-is | pass / **refused**: anchors only on `Timing.period` lines; an anchor spans at most 32 704 cycles (this one 112 800); the receive's first item 48 cycles late after the send | - | - / not compiled ("send ~mark: on a line that is not Timing.period") | interpreter: standard (exact: break 11400, first bit 13800 after it, bits 11400 apart, lows 2400/6900) |
| hdq_wa: the answer as `wait ~timeout:(cycles 7800) (falls dq)`, bit 0 read by hand (`hold (us 65); b0 := is dq high`), bits 1..7 a pulses receive | workaround | pass / pass | 1 | 357 / 245 (image 269) | standard |

Package C image: hdq: `REFUSED: hdq_host: not compiled (barrel: send ~mark: on a line that is not Timing.period (lx-timing))`; hdq_wa: `image hdq_board: fits (words 269, data words 16, slots used 1)`.

Bench (interpreter; hdq_wa also the barrel checker build): a behavioural gauge (decodes the host by low width, a >= 180 us low is a break; answers t(RSPS) = 250 us after the R/W fall with a 220 us bit cycle, lows 40 / 110 us). read 0x15, write 0x22 = A5 then read it back, read_word 0x0E (stable 0x1234: 3 reads), read_word 0x0C (a counter rolling 01FF -> 0200 as its high byte is read: H0 01, L0 00, H1 02, L1 00 -> 0x0200: 4 reads); device log as expected (a break before every command); host timing exact (break 11400, first bit 13800 after the break's fall, bits 11400 apart, lows 2400 / 6900). No device: No_response 112 801 cycles after the start (R/W fall + 320 us + 1). PASS (0 failures, all builds).

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=400000; on the RTL (E2E_OUT set) the bench is cut to the first read and the no-device read): hdq_wa **PASS** (both runs: 216 409 and 112 901 cycles; the no-device run notes "open-loop ref differs: final status want failed 0, got busy": the bench stops as the interpreter fails, the RTL ~14 cycles behind is still in its timeout; not a divergence of the pins). hdq: SKIP (image refused).

## Gaps

1. **Anchors on a `pulses` line are not lowered** (compiler). `send ~mark` / `receive ~from ~at` are lowered only on `Timing.period` lines (lx-timing). Smallest fix: take the mark from the first pulses item's issue and place the window on the reader's first fall, as for period lines. Classification: compiler.
2. **An anchor spans at most 2^15 cycles on the barrel** (hardware capacity; the anchor register is 16 bits). The read's window from the break's start is 1880 us (112 800 cycles). Workaround in the direct form: mark the R/W bit's own send (19 200 cycles); hdq_wa needs no anchor. Smallest fix: anchors counted in a wider register (2 words) or a prescaled anchor timer. Classification: hardware capacity.
3. **A pulses receive cannot start on an edge a wait already took** (language). The barrel workaround waits for the device's first fall with a timeout, then must read bit 0 by hand: a fresh pulses receive waits for the next change to the first level. The direct form is the anchored window (hdq.ml); without anchors, `receive ~within:t` (a timeout on the first symbol) on pulses lines. Classification: language, minor.
4. **No per-bit timeout inside a receive** (language, minor). A device that stops mid-byte hangs the receive until the host stops the transaction (t(CYCD) max 250 us is not enforced). Smallest fix: `~gap:t` on a pulses reader (a symbol not started by t is a violation, `coded`). Classification: language, minor.
5. **Where a pulses send ends** (language, documentation). The steps after the command start at the last symbol's end (190 us into the R/W bit), not where the symbols first differ (proto.mli's read rule); hdq_wa's timeout count (7800 cycles) was measured. Smallest fix: state it in proto.mli (pulses, Lines: End). Classification: language, minor (docs).

Classification: dsl-v4 as-is on the interpreter; workaround on the barrel (passes checker, image and RTL e2e).

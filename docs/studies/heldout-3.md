# Held-out probe, set 3 (16 protocols, 2026-12-28)

The list was sealed on 2026-12-24 outside the repository. At the probe its SHA-256 still matched the recorded value: `8949da98a3383e941b85db42e6397cd58ad4b7491d4d0d90d7e2f2557cd72df9`.

The probe ran against two bases:
- **dsl-v4** at 13bd8af (today's language, compiler, RTL and e2e);
- **lang-ext-merged** at d0f0650 (the extended language, interpreter only). It is based on 6882734, and its barrel checker and compiler refuse v2 processes.

Four agents probed four protocols each. They wrote each protocol from its standard and cited the spec section for every timing in the sources. They changed no language, compiler, checker, interpreter or hardware files. The sources, benches and per-protocol `results_<name>.md` are in `heldout-3-src/`. `heldout-3-src/probe/mk.sh` builds a protocol's interpreter bench, its `jsc -target barrel-a -v` report and its RTL e2e.

**Summary**
- **Interpreter:** all 16 benches pass, as do the 7 lang-ext variants written.
- **dsl-v4:**
  - 5 protocols are expressible as-is: MIDI, SNES, TM1637, APA102 (barrel) and I2S TDM (engine).
  - 11 need workarounds.
  - 2 have a required feature that no language can express without a port change: EnDat's delay compensation, and TDM at 12.288 MHz.
- **lang-ext:** 7 protocols are cleaner or only expressible with it: USB PD, PSI5, Oregon, RDM, S.BUS2, Tamagawa and EnDat. It changes nothing for the other 9.
- **Barrel speed** (compiler and checker, not the RTL):
  - 10 reach the standard speed;
  - 3 reach it only with clock pauses: APA102, TM1637 and EnDat;
  - 3 fall short: USB PD, SWIM and I2S TDM.
- **RTL e2e:** 1 full pass (PSI5) and 2 partial passes (the MIDI IN case, and the 1-Wire bench with no device). There are 9 FAILs, 3 SKIPs and 1 inconclusive run. Most FAILs are compiler or RTL bugs that the checker does not see (see the e2e gaps below).

## Results

The words column is the checker's estimate / the compiled barrel-a count. Speed is reached on barrel (compiler fit) against the standard.

| # | protocol | dsl-v4 | lang-ext (constructs) | interp | checker engine / barrel | slots | words | barrel speed vs standard | e2e (RTL) |
|---|---|---|---|---|---|---|---|---|---|
| 1 | USB PD BMC 300k | workaround (NRZI half-bit cells + decode in steps); barrel: no | needed: `Coding.biphase_mark`, `send ~from ~at:(window)`, `hold ~mark`, `peek`+`loop` retry | pass (±9% partner rate; ext nominal only) | pass (full class) / **refused** (receive overrun, sends 245–937 late, words 1094 > 1024) | >8 | 1094 / 613 | **none** at any cell time 100..60000 | FAIL (RTL never drives CC) |
| 2 | PSI5 125k | workaround (complemented bits, CRC3 by a build-time symbolic run) | cleaner: `line ~inverted` (keeps the `crc` item) | pass | pass / pass | 1 each | 111/63 sensor, 140/82 ECU | 100% | **PASS** |
| 3 | DMX512 + RDM responder | workaround (host completes the 16-bit sum; holds for turnaround) | cleaner: `sum_acc ~width:16`+`feed`, `~from`/`~at`, `hold ~mark` | pass (both; ext under jitter) | pass (full) / **refused** on the words estimate only (2127 > 1024; compiled 957) | 1 | 2127 / 957 | 100% | FAIL (DUB answer 35 µs late, still in the window); pair board SKIP (image too big) |
| 4 | MIDI + running status | as-is | – | pass | pass / pass | 1 + 1 | 87/40, 208/75 | 100% | IN case PASS; loopback FAIL at the interleaved F8 |
| 5 | APA102 / SK9822 | as-is (barrel); workaround on the engine | – (`loop` cannot hold transfers) | pass | **fail** at 10 MHz / pass, our clock pauses | 2 (checker), >8 (jsc) | 86 / 42 | 10 MHz with a 22-cycle pause per LED (~9 MHz average) | SKIP (slots > 8) |
| 6 | TM1637 | as-is | – | pass | pass / pass, clock pauses | 2 (checker), >8 (jsc) | 250 / 146 | 250 kHz with 35–121-cycle first-bit pauses; 124.7 kHz without | FAIL (first CLK rise 25 cycles late) |
| 7 | SNES controller | as-is | – | pass | pass / pass | 1 + 1 | 31/22, 40/19 | 100% | FAIL: **the RTL reads each bit one bit early** (reproduced: want 0x19, got 0x33) |
| 8 | Oregon Sci. v2.1 OOK | workaround (bit doubling by hand, software nibble sum, whole message as one frame) | cleaner: `Coding.cells`, `sum_acc ~word:4`/`feed`/`checksum` (but cells don't resync: ±2% lost) | pass (±2%, 34 µs jitter) | pass / pass | 1 + 1 | 230/83, 310/147 | 100% | inconclusive (a message is 10.3 M cycles; preamble matched) |
| 9 | 1-Wire overdrive | workaround (one frame per speed, 2 µs between) | – (`~others` would give the read slot its own symbol) | pass | pass / pass | 2 (checker) / 1 (jsc) | 196 / 166 | 100% | FAIL (open-loop artefact, RTL ~25 cycles behind); no-device bench PASS |
| 10 | S.BUS2 telemetry sensor | workaround (raw NRZ, software parity, slot by hold) | cleaner: `line ~inverted ~de`, `chars ~parity ~stop:2`, `receive ~mark` + `send ~from ~at:(exactly)` | pass (both) | pass / pass | 1 | 375 / 231 | 100% (slot +0.8 µs) | FAIL (ui0 port overrun on the first character; the checker passed it) |
| 11 | CRSF 420k | workaround (host checks the CRC; rx and tx on two tied pins) | – (`crc_acc` is wire order too) | pass | pass / one pin **refused** (fits at 102k), two pins pass | 1 | 137 / 83 | 99.9% on 2 pins (143 cycles/bit); 24% on 1 pin | FAIL (`frames` pop empty) |
| 12 | Tamagawa T-format 2.5M | workaround (DE by steps; CF echo checked after the frame) | cleaner: `line ~de`, `receive ~from ~at:(window)` | pass | pass / pass | 1 | 373 / 214 | 100% (fits down to 6 cycles/bit) | FAIL (a branch on a param inside `chars`+`crc` takes the wrong path from the 2nd transaction; then ui0 overrun) |
| 13 | EnDat 2.2 | workaround (mode bits reversed, DE by steps); delay compensation **not expressible** | cleaner: `field ~order`, `line ~de`; `clocked ~read` is a build-time shift only | pass | pass / pass (checker 2 slots, 2 MHz) | >8 at 2 MHz, 2 at 1 MHz | 202 / 160 | 1 MHz without pauses, 2 MHz with them (engine 5 MHz); 16 MHz max | SKIP at 2 MHz; FAIL at 1 MHz (ui0 overrun) |
| 14 | STM8 SWIM | workaround (NRST in one transaction, `falls` for sync) | – | pass at both speeds | pass (full) / **refused** (>8 slots; words 1362 vs 976) | >8 | 1362 / 976 | **none** (a send after a receive is 48–237 late; the ACK decision is too slow at high speed) | SKIP |
| 15 | UART RTS/CTS | workaround (idle `~on`, then `wait has_room`) | – | pass (CTS bound 3 cycles) | pass / pass | 1 + 1 | 21/10, 73/44 | 100% (fits to 276 kbaud) | FAIL (RTS never deasserts on the RTL) |
| 16 | I2S TDM-8 slave | engine as-is; barrel workaround (no slot masks, one stream each way) | – | pass at P = 20, 12, 10 | masked board: pass / **refused**; fast board: pass / pass at P = 10 | masked >8; fast 1 + 1 | 59/40, 61/38; 17/18, 14/14 | 6 MHz BCLK = 49% of 12.288 MHz (P ≥ 10 is the floor) | fast FAIL (first popped word from a later slot); masked SKIP |

**Classification count**
- dsl-v4: as-is 5 (MIDI, APA102, TM1637, SNES, TDM on the engine), workaround 11, not expressible in part 2 (EnDat delay compensation; TDM at standard speed).
- lang-ext: cleaner or required for 7 (USB PD, PSI5, RDM, Oregon, S.BUS2, Tamagawa, EnDat). It runs interpreter-only, so none of the 7 can be built for the chip yet.

## Gaps by layer, most widespread first

### Compiler (and the barrel model it shares with the checker)
1. **The next transfer's first item is not queued ahead across a run, hold or junction.** This affects 10: USB PD, Oregon, PSI5 ECU, EnDat, TM1637, APA102, 1-Wire OD, CRSF one-pin, SWIM and TDM. It is the same as set 2 gap 4, now seen in receive-then-receive, send-after-receive and frame loops on their clock. Smallest fix: issue the next transfer's first port item before the steps between (the port already buffers one item), and let a `hold` absorb the ops before it. This would remove the clock pauses (APA102, TM1637, EnDat), SWIM's late sends and TDM's per-pass cost.
2. **The checker and the compiler disagree on slots and pausing.** This affects 5: APA102, TM1637, EnDat, SWIM and TDM. The checker accepts 2 slots with pauses, but the compiler needs more than 8 and has no pausing fallback, so the image SKIPs. Smallest fix: one slot model (Barrel_model from the compiler's count), and a paused-clock lowering when it doesn't fit.
3. **The chip runs programs differently from the interpreter, and the checker doesn't see it** (e2e). Affects 9:
   - SNES: the read point of a `clocked ~sample:Fall ~idle:high` receive is at the first edge (reproduced here);
   - Tamagawa: a param `branch` inside `chars`+`crc` goes wrong from the 2nd transaction;
   - S.BUS2 and EnDat at 1 MHz: ui0 overruns that the checker passed;
   - CRSF: a to_host pop is empty;
   - UART RTS/CTS: `has_room ~words:4` is never false;
   - USB PD: CC is never driven;
   - MIDI: realtime interleaving;
   - TDM: the first word comes from a later slot.
   
   These are bugs, not missing constructs. Fix each in the compiler or e2e, starting with the SNES read point, which is reproduced and simple.
4. `chip ~copies` passes both checkers and jsc, then barrel_image drops it (PSI5 copy variant). Fix: reject it in the checker, or a bchip copy path.
5. Temporaries: 48-bit compares need 3 temp words and the engine has 2 (RDM, engine target).

### Checker
6. **The barrel words estimate is 1.4–2.2× the compiled count, and it refuses programs on that alone.** Affects 3: RDM (2127 vs 957), SWIM (1362 vs 976), USB PD. This is set 2 gap 7, still open. Fix: bound the estimate by the compiler's count.
7. The `clocked_by` tx-timing rule is applied to receive-only lines, which refuses P = 8 for a TDM reader. Fix: apply it only to lines with a tx.
8. lang-ext toolchain: jsc on a v2 program crashes at `compile/target.ml:50` (a match failure) instead of printing a refusal (Oregon, S.BUS2, all _ext).

### Language: gaps lang-ext closes (no barrel lowering yet)
9. **Anchored timing** (`~mark`/`~from`/`~at`/window). Affects 6: USB PD (GoodCRC deadline), RDM (turnaround), S.BUS2 (slots), Tamagawa (t_R), plus small run-cost drift in SNES and PSI5. Without it, RDM is 35 µs late on the RTL because the hold follows a run whose cost differs per target.
10. **`line ~de`** for RS-485 driver enable. Affects 3: Tamagawa, EnDat, S.BUS2. EnDat needs `~de` to end at the last bit's sample edge, not the next rise, or it overlaps the encoder by 1 cycle.
11. **`line ~inverted`**. Affects 2: PSI5, S.BUS2.
12. **Additive accumulators** (`sum_acc`/`feed`/`checksum`). Affects 2: RDM, Oregon. RDM also needs an MSB-first `checksum ~order`.
13. **Line alphabets**: `biphase_mark` (USB PD), `cells` (Oregon), `field ~order` (EnDat), `peek`+`loop` retry (USB PD).

### Language: gaps lang-ext does not close
14. **The CRC input order and source.** Affects 3:
    - USB PD's CRC-32 is over the 4b data, but `crc` sees the 5b line symbols;
    - CRSF's CRC-8 is MSB-first per byte on an LSB-first line;
    - RDM's checksum order.

    Fix: a `crc ~reflect_in` flag plus a step that feeds a value's bits to an accumulator (`feed acc v`). A 4b5b block coding would also cover USB PD.
15. **Cell and biphase codings don't resync** (lang-ext's own gap). Affects 2: USB PD (lost at 0.25% off rate; the spec allows ±10%) and Oregon (±2% lost). The plain Manchester reader holds ±2%. Fix: `~resync` on cell codings. Also, `biphase_mark` should start from tx's level (USB PD loses its first preamble edge), and a change of direction should start a fresh grid.
16. **SWIM's three needs:** a kept drive across transactions (`drive ~keep`, for NRST); a pulses receive that ends at the symbol's end, not its read point; and run-time pulse symbol lengths (both speeds now duplicate every frame, 976 words).
17. **Frame repetition**: there is no `stream ~prefix` or frame-level `repeat` (APA102's 111 header per LED).
18. **`expect` against a register value** (Tamagawa's CF echo).
19. **Minor language gaps:**
    - 2 FIFO thresholds for RTS hysteresis (UART);
    - fractional bit periods (CRSF 142.86 cycles);
    - a fresh-start flag on receive (PSI5, Oregon);
    - a third pulse symbol (1-Wire read slot);
    - an abort on a bad length byte (CRSF).

### Condition unit
20. `has_room` cannot be combined with `stable` by `&` in a watch (UART RTS/CTS). Fix: channel threshold flags as condition inputs, or a compiler split into `~on` + wait. The compiler split is the smallest fix.

### ISA
None. No protocol needed a new op.

### Port / hardware
21. **The pin latency floor.** The 2-cycle input synchroniser plus the output register make P ≥ 10 cycles the floor, so a 12.288 MHz TDM BCLK (4.88 cycles) is impossible. Fix: BCLK-clocked I/O registers, or a faster core clock. This probes the same limit as set 2's 12 Mbit/s USB.
22. **Run-time read delay on our clock** (EnDat delay compensation, its probed feature). The read point must be delayed by a measured cable delay that can exceed one bit. Fix: `clocked ~read:(cycles_of d)` in the language, plus a delayed E_read in the port (new hardware). lang-ext's `clocked ~read` is constant and within a bit.
23. Optional: the port cell table (ask 8) would move USB PD's NRZI/BMC out of software (15 ops per 16 bits). It would not fix gap 1 alone.

## Minimal changes, by expected yield

1. **Compiler: queue one item ahead across the steps between transfers, and let `hold` absorb them** (gap 1). This closes the speed shortfall or pauses for APA102, TM1637, EnDat, SWIM and TDM on the slow side, plus CRSF on one pin, and is likely needed for USB PD.
2. **Fix the e2e divergences, starting with the SNES read point** (gap 3). Every one is a compiler or RTL bug on a program the checker accepts.
3. **One slot model for the checker and the compiler; tighten the words estimate** (gaps 2 and 6). This unblocks RDM and SWIM and stops false acceptances.
4. **Land lang-ext's barrel lowering for anchors, `~de`, `~inverted` and `sum_acc`** (gaps 9–12). That is 7 protocols cleaner; the plans are in lang-ext-*.md.
5. **Language: `crc ~reflect_in` + `feed acc v`; `~resync` on cell codings; `drive ~keep`; `stream ~prefix`** (gaps 14–17).
6. **Hardware, only if wanted:** a delayed port read (EnDat) and faster I/O (TDM). These are the 2 port-layer gaps in this set.

**Stopping rule** (method §5): not met. The set needs no ISA change, but it has 2 port gaps (21 and 22) and several compiler bugs that only the RTL exposes.

**Spec caveats:** some values were written from memory, without a public spec at hand:
- the RDM E1.20 Table 3-2/3-3 numbers;
- the S.BUS2 slot timing;
- the EnDat CRC5 polynomial and preset;
- the SWIM entry sequence.

The results files say which.

## Fixes (r4-h3fix, variant C)

e2e on the 16 benches (h3 runs, pass/fail/skip over all board runs): 5/43/3 at
dsl-v4 81a5132, 16/32/3 after. Board make rev (check image e2e): e2e 10/40/23
before, 10/39/24 after; test-local 31/55 before, 34/58 after.

- After a send, the steps start after its last bit's read (proto.mli End), but
  the thread went on once the last item was queued. Now a wait (PCFG p, x_none)
  for the send's port comes before a fresh transfer or drive on another port,
  and before a wait. This holds across branches and machine states: a state
  starts with the sends of a path into it open. SNES (2/2 pass), MIDI
  realtime byte (2/2), uart_flow (1 → 9 of 17). Cost: usb_ls 1023 → 1033 words,
  over the SRAM (its e2e failed before too). Regressions: t_paths after_send,
  wait_after; test_barrel after_send.
- A hold after a send on a constant period line waits for the port's idle,
  then holds the rest (tamagawa's DE). Regression: hold_send.
- A receive that continues an our-clock send's grid runs on the send's port
  (rx through a net), so it queues behind the send (EnDat's answer).
  Regression: oc_answer.
- The checker's words problem over the SRAM uses the compiled count when
  the compiler is linked (Proto.Barrel.compiled_words; RDM 2136 estimated, 957
  compiled).
- CRSF passes at E2E_MAX_CYCLES 500000 (the probe's cap was short).
- Still failing, speed or hardware bound: tamagawa and EnDat overruns (gap 1),
  TDM (wake to armed ~13 cycles against a 10-cycle half bit), USB PD source
  (software BMC), S.BUS2 (tport takes no item behind a running 1-bit repeating
  RX word), uart_flow RTS (has_room ~words:4 compiles as "not full": needs a
  FIFO threshold).

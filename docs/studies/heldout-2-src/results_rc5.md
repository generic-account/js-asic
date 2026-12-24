# RC-5 (Philips RC-5 / SAA3010, extended RC-5X): IR transmitter + receiver, 36 kHz carrier

Files: rc5.ml (rc5_tx on uo 0, rc5_rx on ui 0, one board), rc5_test.ml (TX -> ideal TSOP demodulator model -> RX).

| variant | expressible | engine checker | barrel checker | slots | words (engine est / barrel est / barrel-a compiled) | speed vs standard |
|---|---|---|---|---|---|---|
| TX: 14 bits S1 S2(=~C6) T A4..0 C5..0, Manchester 889 us halves, 36 kHz carrier 1/3 duty, toggle flips per new key, repeats every 113.78 ms | with workaround (carrier written as bits: 556-cycle sub-bits, carrier period "100" = 1668 cycles = 35.97 kHz; Manchester by hand, a branch per bit) | pass | pass, 8884 cycles to spare | 1 | 154 / 118 / 67 | standard (half-bit = 32 carrier periods exactly; carrier -0.08%) |
| RX: demodulator output (active low), line `~coding:Manchester` period 106752 cycles; reports Code/Repeat (same toggle within 100 ms) with toggle, addr, 7-bit cmd; S1 check | yes (no mid-frame loss timeout) | pass | pass (no due check: 1 word) | 1 | 31 / 118 / 51 | standard |

Bench (interpreter): key 1 (addr 05, cmd 35, one repeat) then key 2 (addr 1A, cmd 45 with C6 = 1, so S2 = 0): rx_codes = Code t1 05:35, Repeat t1 05:35, Code t0 1A:45. Every demodulated edge of all three frames exactly on the 53376-cycle half-bit grid; first burst 32 carrier rises 1668 cycles apart; frame-to-frame 6832135 cycles (4096 carrier periods = 6832128, +7 run cycles; spec 113.778 ms, ours 113.87 ms because the carrier is 35.97 kHz). Same codes with a demodulator that stretches every burst by 150 us (TSOP distortion). PASS.

## Gaps

1. **G-CARRIER: no carrier modulation on a line or pin** (TX). The envelope is plain Manchester, which the line coding has, but a burst is a 36 kHz square wave, not a level, so the coding can't be used. Workaround: write the carrier as sub-bits (3 per carrier period) and Manchester as `branch b [space; burst] ~else_:[burst; space]`. Costs: carrier frequency and duty are quantised to the sub-bit (here 1/3 duty, 1668 cycles; 1/4 duty would need 417-cycle sub-bits); 2688 sub-bits per 14-bit frame (168 port words); the line's `Manchester` coding is unused. It is cheap at RC-5 rates (0.19 ops/sub-bit, 1 slot).
   - Layer: language/compiler for the smallest fix: `line ~carrier:(period, high_time)`, where a 1 (or a chosen level) is sent as the carrier. The compiler lowers it to the same sub-bit words, so the cost is the same but it is written once and works with `Manchester`/`pulses`. Port hardware would remove the per-word cost: pin_o = lvl AND a chip net that carries a free-running carrier (a `rep` word on a spare port). That is ~1 gate per port plus net selection, and is frozen at tape-out.
   - LUT (data bit, prev level, half-bit phase, state bit): **no**. The carrier is a second time base, unrelated to the bit grid. The LUT would need a net or carrier-phase input.
   - M1-M10: **new**. M7 conditions inputs only; M2 cells would need 192 cells per bit, which is impractical.
   - Other held-out protocols: none of the 16 (PT2262's OOK carrier is made by the RF module). It applies to every IR protocol (NEC, Sony SIRC, RC-6).
2. **G-TIMEBASE-12BIT: a tport phase counter/segment count is 12 bits (4096 cycles = 68 us)**. RC-5 RX on the port's Manchester mode needs a = 3/4 bit = 80064 cycles, so hardware Manchester RX can't run at 1.778 ms bits. The checker and the compiler (which lowers to bisa's study port, not tport) do not model this limit, so the program passes both but is not runnable on tport as compiled.
   - Workarounds on tport (compiler only): RX in stamp mode with software Manchester. Half-bit gaps (53376) fit the 16-bit tbase, but a full-bit gap (106752) wraps. Disambiguate it with a WAIT timeout, or with 1-bit reads timed by chained delay segments (a few ops per 68 us, so 1 slot). TX: chain segments (tport §5 says slow lines do this).
   - Layer: port hardware (a prescaler CFG field: the counter ticks every 2^k cycles; ~100 µm²/port). Or compiler plus checker: lower slow lines to chained segments/stamps, and model that.
   - LUT: no. M1-M10: **new** (M9's fraction is a different thing).
   - Others: SDI-12 (1200 baud: 50000-cycle bits > 2×4096), PT2262 TX segments (21000..651000 cycles), DHT22 start pulse (≥1 ms), the IO-Link wake-up pulse (80 us = 4800 > 4096), KNX/MDB (6250-cycle bits: fit only as a + b ≤ 8192), NEC.
3. **G-NO-MIDDLE-TIMEOUT: a Manchester receive has no "no transition within ~1.25 bit" exit** (RX). A frame cut short (signal lost) leaves the receive waiting, and it merges with the next frame's first bits (one bad code, then the 2.5 ms-quiet wait resyncs). A `stable (is ir_in high)` watchdog can't be armed only once the receive has seen its first transition, because the receive itself waits in idle-high.
   - Layer: language/compiler: an item `~else_` on a missing middle (the reader's code violation).
   - LUT: yes, if it gets the RX cell-pair decode and the sticky violation flag (minimal-changes §4). M2 covers it ("no middle" → `~else_`, as for 1553).
   - Others: KNX is not Manchester; none of the 16.
4. Minor: the 113.78 ms repeat is a `stable` timer, restarted by a store, so it runs +7..+20 cycles late from run costs (same as ir_nec). It is exact under **M1** (anchored `~at`).

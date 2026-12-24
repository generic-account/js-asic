# PT2262 / EV1527 433 MHz OOK remote: encoders + adaptive decoder

Files: pt2262.ml (two encoders from one functor, on uo 0 and uo 1, plus a decoder on ui 0; chip `full + 2 std`), pt2262_test.ml (encoders -> OOK channel with idle noise pulses -> decoder).

Wire format (unit u = 4 alpha): pulse cycle 4u, short = H1u L3u, long = H3u L1u; sync H1u L31u. PT2262 = 12 tri-state bits ('0' = short short, '1' = long long, 'F' = short long), then a sync. EV1527 = a preamble (sync), then 24 bits (short = 0, long = 1). Words repeat while a key is held.

| variant | expressible | engine checker | barrel checker | slots | words (engine est / barrel est / barrel-a compiled) | speed vs standard |
|---|---|---|---|---|---|---|
| encoder (PT2262 or EV1527 by param; host gives 24 pulse bits + repeat count; fixed u per program: 350 us nominal, and a skewed 600/1400 us one) | with workaround (sync is a third symbol: drive/hold between fresh sends; unit is a build-time constant) | pass | pass, 20996 / 35996 cycles to spare | 1 | 23 / 110 / 58 each | standard (highs 21000/63000 cycles exact; sync low 651007 = +7 run cycles) |
| decoder: learns u from each sync ((h+l)/32), checks sync low 20..40 highs, each pulse high in (u/2, 4u) and cycle in (3u, 5u), bit = high > 2u; PT2262 tri-state validity (no "long short" pair); PT2272-style confirm (word seen twice running), forget after 100 ms quiet | with workaround (no pulses reader: a software edge loop of `wait ~elapsed` and compares) | pass | pass (no transfers) | 1 | 149 / 680 / 306 | standard; any u from 67 us to 2 ms |

Bench (interpreter): PT2262 "01F0F110FF01" at u = 350 us, 5 words, behind 20 ms of random noise pulses: one confirmed code, pt_valid = 1, unit measured 21000 cycles (exact). EV1527 ID A5C3E, data 7, from the skewed encoder (600/1400 us, sync low 16 ms), 4 words, behind noise: one confirmed code, unit 31125 cycles. PASS.

## Gaps

1. **G-RATIO-DECODE: a pulses reader has a constant read point and no tolerance, no width capture, and no learned unit**. PT2262/EV1527 remotes differ in u by ±30% (Rosc) and in duty, so a fixed `Timing.pulses ~read` decodes only one remote. Workaround (it works): an edge loop with `wait ~elapsed`, the unit from the sync, and range compares. Costs: 306 compiled words (680 checker estimate) instead of ~40 for a pulses receive. On the engine, the compares had to be split into steps (2 temp words). The `~elapsed` time is taken from the wait's wake-up (barrel jitter ≤ issue gap + pipe, against ≥ 4000-cycle pulses: harmless).
   - Layer: language/compiler: `width ~into:v` items (edge-to-edge times into vars, lowered to tport stamp mode) plus tolerance ranges that are expressions of a var (ratio). Stamps exist in the port.
   - LUT: no (it is timing, not level coding).
   - M1-M10: **M2 partly** (its symbols with min-max tolerances and `width ~into` cover the capture; its tolerances are constants, so a learned unit or ratio still needs the software compares). M1 rule 3 (missed edge, `~min_gap`) is what the barrel checker should apply to this loop; today it doesn't check it.
   - Others: DHT22 (bit = high 26-28 vs 70 us, sensor tolerances), KNX/IO-Link wake-up detection, SDI-12 break (≥12 ms) and marking (≥8.33 ms) detection.
2. **G-SYMBOL-SET: a pulses line has exactly 2 symbols of at most 2 segments**. The sync/preamble (H1u L31u) is a third symbol. Workaround: drive/hold, then a fresh `send`. Costs: the sync low runs +1..7 cycles from run costs, and an EV1527 word is 3 timed steps instead of one frame.
   - Layer: language/compiler. Fix: `Timing.pulses ~symbols` and a `sym` item (M2).
   - LUT: no. M1-M10: **M2** (symbols); the run-cost jitter is fixed by **M1**.
   - Others: DHT22 (host start pulse, sensor 80/80 us response), SDI-12 (break + marking), IO-Link wake-up, KNX (ACK frame spacing is timing, not a symbol, though).
3. **G-RUNTIME-SEGMENTS: pulse segment lengths are constants**, so an encoder's unit (alpha, set by Rosc) can't be a param. Workaround: one process per unit (the functor here).
   - Layer: language/compiler: `cycles_of` in a segment. tport can do it, because a segment count comes from a register.
   - LUT: no. M1-M10: **M2** ("segment lengths may be cycles_of").
   - Others: none of the 16 (DHT22's are fixed).
4. **G-TIMEBASE-12BIT** (port hardware; see results_rc5.md). The TX segments are 21000..651000 cycles, beyond tport's 4096-cycle count. Chained delay segments would carry them (cheap at 1 slot), but neither the checker nor the compiler (which targets bisa's study port) models this. The decoder needs no port timing (waits only).
   - M1-M10: new. Others: RC-5 RX, SDI-12, DHT22 start, IO-Link wake-up, NEC.

Not gaps: tri-state is pairs of pulses (24 pulse bits; the decoder checks "no long-short pair"); the confirm-twice and forget-after-quiet rules are ordinary steps; the noise hunt is the sync check in a loop.

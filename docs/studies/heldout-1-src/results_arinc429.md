# ARINC 429, 100 kbit/s (and 12.5 kbit/s with SPEED=low)

Files: arinc429.ml (TX and RX), arinc429_test.ml (TX looped to RX).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| TX: lanes [a; b] at half a bit, each ARINC bit a 4-bit item (mux2 of two constants), label reversed by item order, odd parity in software, 4-bit NULL gap | with workaround | pass | pass (597 cycles to spare) | 1 | 349 / 223 | full (100k and 12.5k) |
| RX: software bit loop (wait rise on a or b, read a, check one-hot, 1.5-bit timeout ends a short word), label reversal and parity in software | with workaround | pass | pass | 1 | 172 / 80 | full; resyncs every bit, so any rate in tolerance |

Bench (interpreter): 4 words TX->RX, all equal with parity_ok; wire bit order of word 0 checked against the spec (label MSB first, then bits 9..32, odd parity); bits 600 cycles apart; NULL gap after bit 32 = 4.0 bit times. No errors reported. Low speed builds on both targets.

Gaps:
- G-RZ2 (language; port): no line for return-to-zero bipolar on two pins (HI on a, LO on b, NULL both low). TX worked around with a 2-lane line at half-bit and 4-bit-per-bit items, which needs an item per ARINC bit (32 items/word, 349 est. program words for one word format); the DSL forbids a concatenation part narrower than a bit time on lanes, so `b @: ~b @: 00` is rejected and a mux2 of constants is used. RX has no frame form at all: a software loop of waits and pin reads (and the DSL frame features: crc, fields, ~else_ are unused). Smallest language fix: a coding `Rz_bipolar` for a 2-pin tx/rx pair (or generally a per-bit symbol table over k pins: `Timing.symbols ~pins:[a;b] ~zero:[(01,h);(00,h)] ~one:[(10,h);(00,h)]`, a multi-pin `pulses`), whose reader starts each bit on the first pin to rise. Port: the line-coding LUT covers TX if its output is 2 pins (level for a and b from data bit and half-bit phase: a = bit & phase0, b = ~bit & phase0) — only if a lane partner can take the LUT's second output; RX needs "start the bit on the rise of a OR b" (an edge net that ORs two pins) plus reading pin a: an OR-of-nets edge select in the port (nets exist; OR does not).
- G-PARITY-LANES (language): no 1-bit crc on a 2-lane line (a crc's width must be whole bit times), so odd parity is 8 software ops. Fix: allow parity (width 1) over the coded bits (it is over data bits, not lane bits). With an Rz_bipolar coding (1 lane) this disappears.
- G-BITREV (language): label reversal is either item order (TX, free) or 8 selects (RX). A per-field bit order (`field ~order:Msb_first`) would do both; the barrel ISA already has BREV.
- Other protocols that would use a multi-pin symbol line: DCC (H-bridge pair, though a copy ~inverted works there), 1553 (tx/tx_inhibit), RS-485 DE-timed lines.

# AS-Interface slave (data exchange, write parameter)

Files: asi.ml (asi_slave: rx_n ui 0, rx_p ui 1, tx_n uo 0, tx_p uo 1; the two pulse signs as 2-pin `lanes`), asi_test.ml; asi_wa.ml / asi_wa_test.ml (the barrel workaround attempt: 4 shared open-drain lanes on uio 0..3, a pulse = low).
Base: r4-heldout4 0f6ae74 (dsl-v4 d640727).
Feature probed: alternating pulse modulation (signed pulses on two pins) of Manchester II at 6 us a bit; master request 14 bits / slave response 7 bits; even parity; the slave pause.

How it is written: a half-bit (3 us) cell is one bit time of a 2-lane `period` line, (negative, positive). The receive syncs on the start pulse (`~on_edge:(rises rx_n)`), reads 27 cells (54 bits) 1 us into each, then checks in software: the cells the 14 decoded bits imply (middle pulses, the extra pulse between equal bits, signs) equal the cells read (Manchester + alternation + missing/extra pulses), ST = 0, EB = 1, parity even. The response is a table of the 16 possible 13-cell patterns (built at elaboration), sent with `send ~from:req ~at:(window 93 us 96 us)` from the request's start pulse (slave pause 1.5..2 bit times). A quiet line for 9 us (`wait (stable ..)`) comes before each request (the master pause, and the timed step a fresh `~on_edge` needs).

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| asi: 2-pin lanes, `~on_edge`, software APM/Manchester check, response table, `~at:(window ..)` | as-is (interpreter; the pulse = a logic signal per sign) | pass / **refused**: lanes not the chip's lane group (4 pins on uio 0..3) | - | - / not compiled | interpreter: standard (6 us bits, response at 93 us) |
| asi_wa: 4 lanes on uio 0..3 shared rx/tx, open drain, active low | workaround | pass / **refused**: the send after the decode is 3241 cycles late at the most slots | - | - / not compiled ("lanes on an with an open-drain lane: the chip's lanes are push-pull") | none on barrel |

Package C image: `image asi_board: REFUSED: asi_slave: not compiled (barrel: lanes [rx_n; rx_p] must be the chip's lane group: 4 pins, the last listed (the leader) on uio 0, the others on uio 1, 2, 3 (here chip ports 15,16))`; asi_wa: `REFUSED: ... lanes on an with an open-drain lane: the chip's lanes are push-pull`.

Bench (interpreter, both variants): data exchange to our address 11 (outputs 0x5 pushed, inputs 0xA answered), to address 12 (no answer), write parameter 0x3 (echoed, pushed with bit 4 set), a parity error (no answer), a missing pulse (no answer), the master 0.5 % slow and 0.5 % fast (answered). Each answer: start pulse 5580 cycles (93 us) after the request's, negative; every pulse on the 180-cycle grid; signs alternate; end pulse positive 36 us after the start; each pulse 180 cycles; I3..I0 right; parity even. PASS (0 failures).

e2e (RTL, CHIP_PKG=C): SKIP (image refused).

## Gaps

1. **Two-pin lanes off the lane group** (hardware feature). The chip has one lane group: 4 push-pull lanes on uio 0..3 (barrel_lower r3-f). Two signals that move together (APM's two signs; any differential or dual-rail pair) cannot be a line elsewhere, nor open drain, nor share the group with another line. Smallest fix: a 2-lane mode on any adjacent port pair (the port already shifts n bits per bit time for 4), or a port "pulse sign" mode: one data bit per half-bit, a change edge driving a pulse on pin A or B by its direction (APM as a port coding). Classification: hardware feature.
2. **A signed-pulse (APM) coding** (language). Written as 2-lane cells plus a software check; the direct form is a coding on a pin pair: `Coding.apm` (Manchester whose edges are pulses on [~pos]/[~neg] pins, the reader checking alternation and the pulse grid), which would also make the Manchester check and the 54-bit compare disappear. Classification: language.
3. **The software decode is slow on the barrel** (hardware capacity / compiler). asi_wa's compare of the 54 cells read against the 54 implied (gathered from 108 bits) leaves the answer 3241 cycles late at the most slots (the slave pause allows ~800). A check of the bits and parity only would be ~30 ops, at the price of the alternation check. Classification: hardware capacity (op rate), only with gap 1's workaround.
4. **An anchor on a receive the other side starts takes no exact placement on the barrel** (hardware feature, the checker's rule: "an exact start needs the port's start stamp: hardware ask 6"). Workaround: a window of 1.5..2 bit times (the spec's slave pause range allows it). Classification: hardware feature (port start stamp), minor here.
5. **A transfer after one on its line continues the grid, so `~at`/`~on_edge` need a dummy timed step between** (language, minor): the forever loop needs a step before the `~on_edge` receive (the quiet wait does it), and asi_wa's send right after the receive on its line needs `hold (cycles 1)`. Smallest fix: an anchored or `~on_edge` transfer starts fresh by definition. Classification: language, minor.
6. **Spec caveat.** IEC 62026-2 was not at hand: the frame layouts, the bit coding's pulse placement and the slave pause (1..2 bit times) are from secondary sources (Lenze manual, Renesas/ZMDI A2SI data sheet rules) and memory; the pulse shape (sin^2 in reality) is modelled as a logic pulse per sign.

Classification: interpreter as-is (with the logic-signal model of the pulses); barrel: not expressible (lane hardware).

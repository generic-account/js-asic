# ISO/IEC 7816-3 smart card reader, T = 0

Base: origin/r4-heldout4 0f6ae74 (dsl-v4 d640727).

Files: iso7816.ml (card_clock: CLK on uo 0; reader: RST uo 1, VCC uo 2, I/O open drain uio 0; one session transaction: activation, ATR with TS convention detection, then T = 0 commands from host FIFOs forever), iso7816_test.ml (a behavioural card in the bench, timed in etu = 372 clocks).
Feature probed: card clock output; etu = 372 clocks; ATR; parity-error signal and character repetition; guard time. Spec caveat: ISO/IEC 7816-3:2006 from memory, clause numbers as recalled (see the source header).

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| board (chip form): CLK a repeated `send` of 1010 on an 8-cycle period line (3.75 MHz, never stretched); I/O characters `chars ~parity:Even` (direct, LSB first) or `chars ~parity:Odd` with the byte complemented on an MSB-first line (inverse); error signal by `drive io low` after the stop bit's read and a 1.5 etu hold; repetition on the card's signal by `wait (is io low) ~timeout:(etu/2)` after the send; guard times and the answer window's top end without anchors (holds after the transfer; `machine ~on:[stable (is io high) ...]`); WT not bounded | workaround | pass / **refused** ("receive on io: at the most slots: the first item after the transfer before on its port is 32 cycles late") | jsc: >8 (between transfers); image: 2 used | - / 380 | etu exactly 5952 cycles = 372 clocks; 100 % |
| board_anchored (direct form): the 400..40 000-clock answer window (`receive ~from:rr ~at:(window ..)`), WT (`~from:cs ~at:(window 0 9600 etu)`), the error signal's end and the guard times (`hold ~from:cs`) from anchors | as-is (interpreter) | pass / not declared (refused as declared: anchors over 2^15 cycles) | - | - / not compiled ("~at over 2^15 cycles from its anchor") | 100 % |

jsc (CHIP_PKG=C): card_clock 6 words, 1 slot (P=8, 128/20); reader 380 words, ">8 slots (between transfers)": a receive after 131-135 ops between "is 41 cycles late at 1 slot, 8 at 8 slots"; 3 ports, 3 watches, 1 ~on.
Image, package C: `image board: fits (words 402, data words 172, slots used 2)`: the image builder accepts what the checker and the jsc report refuse.

Bench (interpreter, 0 failures, all three runs):
- Direct convention: ATR 3B F3 11 00 02 80 31 FE 45 41 42 43 + TCK (TA1 TB1 TC1 = N 2, TD1 T=0, TD2 T=1, TA3 TB3, 3 historical, TCK checked); the card corrupts the parity of TC1: the reader's error signal at 10.501 etu, 1.501 etu long, and the card's repetition is taken. Commands: READ BINARY (case 2; NULL 60, then INS, 4 bytes, 90 00) and UPDATE BINARY (case 3; INS xor FF: one byte, then INS: two, 90 00). The card signals a parity error on the first INS: the reader repeats it (14 etu after the rejected one).
- Checked: CLK 16-cycle period, 8 high; VCC before CLK; RST 880 clocks after CLK (>= 400); ATR 1000 clocks after RST (400..40 000); every edge of the reader's characters on its 5952-cycle grid; guard times 12 + N etu between the reader's characters and 16 etu after the card's.
- Inverse convention (TS 3F; TB1, TC1 = N 5): the ATR, one READ BINARY, the same checks with N = 5.
- The anchored form: the direct-convention run, all checks.

e2e (RTL, CHIP_PKG=C): not run locally (stopped for the orchestrator's GCE sweep). The image fits (2 slots) although the checker refuses the reader, so e2e runs. Needs E2E_MAX_CYCLES=3500000 (the direct-convention session: ATR ~1.0M cycles, both commands to ~3.1M); board_anchored will SKIP (not compiled).

## Gaps

1. **Anchors are 16 bits on the barrel** (hardware capacity): 12 etu is 71 424 cycles, the answer window 640 000, WT 57 139 200; every anchored time is refused ("~at over 2^15 cycles from its anchor"; the checker refuses the process as it is declared). Workaround: holds after the transfer ("at least" times; the run only adds) and a `machine ~on` for the answer window. Smallest fix: 32-bit anchors. Classification: hardware capacity.
2. **WT 9600 etu is past the condition unit** (hardware capacity): `stable (is io high) ~for_:(9600 etu)` is refused: "56 held entries chained (at most 4095 x 256 cycles each); the condition unit has 4 with a counter". The chip form has no WT bound (the host's stop is the timeout). Smallest fix: a prescaler on the stable counters (or the 32-bit anchor of gap 1 for `~from ~at`). Classification: hardware capacity.
3. **The error signal cannot be read at 11 etu after a chars send** (language/interpreter timing): a chars send ends at its stop bit's end (11 etu), so `hold ~from:cs (e 11)` after it is a Timing_violation ("starts 1 cycle after its end"), and `branch (is io low)` right after it read I/O high while the card held it low from 10.5 etu. Workaround: `wait (is io low) ~timeout:(etu/2)` after the send. Smallest fix: `chars ~guard:` / a `by_receiver` error-signal item in the character (ISO 7816's 11th bit), or a defined read point after a send. Classification: language.
4. **Checker, compiler and image builder disagree on the reader** (checker bug): the barrel checker refuses the process (a receive's first item 32 cycles late at the most slots), the jsc report says >8 slots, the image builder fits it at 2 slots. The receive in question is a fresh `chars` receive (its start bit is the card's, at least 12 etu after the previous one), after 131-135 ops of ATR / procedure-byte dispatch. Smallest fix: one slot model (set 3 gap 2), and a chars receive's first item due at the earliest start the frame allows. Classification: checker (bug).
5. **RST and VCC fall when a transaction ends** (language; set 3 gap 16 `drive ~keep`): the whole session is one transaction, commands come through FIFOs (params cannot be written while it runs). Classification: language.
6. **`~at` windows take constants only**: the extra guard time N (TC1) is a `hold (cycles_of xg)` with N x 5952 worked out by shifts and adds. Classification: language (minor).
7. Inverse convention without `~inverted`: `line ~inverted` would invert the start and stop bits too (ISO 7816's inverse convention inverts data and parity only), so it is an MSB-first line with odd parity and the byte complemented. Classification: language (minor; a `chars ~data_inverted` would be direct).
8. A wait on I/O right before a fresh chars receive is a build error, so each receive in the loop is preceded by `hold (cycles 1)`. Classification: language (minor).

# Sony SIRC IR transmitter + receiver (de-facto SB-Projects description; no Sony standard)

Base: origin/r4-heldout4 0f6ae74 (dsl-v4 d640727).

Files: sirc.ml (sirc_tx: LED on uo 0 with the 40 kHz carrier; sirc_rx: IR receiver module output on ui 0, active low), sirc_test.ml (bench: the LED decoded by the spec's rules; the receiver fed by a receiver-module model of the LED).
Feature probed: the carrier on a pulse-width code; 12/15/20-bit frames told apart by length; the 45 ms frame period. Spec caveat: every value from the SB-Projects description, from memory (no official document exists).

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| board (chip form): NRZ period line of 500-cycle cells; a burst of kT is 24k carrier periods "100" (a constant item), a space 72 zero cells; per bit [burst; branch bit [burst]; space] (a send per bit continuing the grid); 45 ms by padding each frame with dark T units to 75 T on its own grid; receiver by burst lengths (`~elapsed`) and a 1.5 ms end-of-frame timeout | workaround | pass / pass | tx 1, rx 1 | tx 189 / 108, rx 167 / 100 | 100 % (carrier 40.000 kHz, duty 1/3; T exact; frame period exactly 2 700 000 cycles) |
| board_cells: the carrier as `Coding.cells ~n:3` (a line bit = one carrier period), 45 ms by an anchor (`send ~from:fs ~mark:fs ~at:(exactly (ms 45))`) | workaround (closest form) | pass / not declared (Coding.cells refused by the barrel checker as it is declared) | - | - / not compiled | 100 % (interpreter) |
| direct: `Timing.pulses` with a carrier modifier on the mark segments | no (language) | - | - | - | - |

jsc (CHIP_PKG=C): sirc_tx 108 words 1 slot (P=500 period, 4000/20 cycles), sirc_rx 100 words 1 slot; board 2 threads, 2 ports. board_cells: "barrel: not lowered yet: Coding.cells".
Image, package C: `image board: fits (words 215, data words 56, slots used 2)`; `image board_cells: REFUSED: sirc_tx_cells: not compiled (Coding.cells)`.

Bench (interpreter, 0 failures; barrel checker on board, 0 failures): 12-bit code 0x095 (TV power) x3 as a held key, then a 15-bit and a 20-bit code. The LED decoded: every carrier period 1500 cycles with 500 high in every burst; header 4T, bits T / 2T, spaces T exact; frames 12:95 12:95 12:95 15:522a 20:b7d3d; frame starts 2 700 000 cycles (45 ms) apart. Receiver: 0x000095 x3, 0x40522a, 0x8b7d3d (kind @ 00 @ code), none of another length. The cells form: the same frame, carrier and timing, and the same receiver result.

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=1450000, local): board **FAIL at the cap only**: `host start sirc_tx.transmit #1: want nothing, got -` ("the RTL cut at 1450000 before the bench's results"), i.e. the bench's second transmission starts after the cut; 960 RTL pin changes before it with no pin difference reported (the first 12-bit frame and the start of its 45 ms gap match). board_cells **SKIP** (Coding.cells not compiled). The full bench needs E2E_MAX_CYCLES=10300000 (3 held frames, the 15- and 20-bit frames, the receiver's end timeout): left to the orchestrator's GCE sweep.

## Gaps

1. **No carrier on a pulse-width code** (language). A mark segment of `Timing.pulses` cannot be modulated; the carrier is written as constant cells (NRZ 500-cycle cells: 72 a T) or as a cell coding of one carrier period a bit. Smallest fix: `Timing.pulses ~carrier:(period, high)` (the port's mark segments gated by a carrier counter), or a carrier option on `line`. Classification: language (+ a port carrier gate for a cheap lowering).
2. **Anchors are 16 bits on the barrel** (hardware capacity): `~at` over 2^15 cycles from its anchor is refused ("an anchor is 16 bits (at most 32704)"); 45 ms is 2 700 000 cycles. Workaround: pad the frame to 75 T on its own grid. Smallest fix: anchors of 32 bits (or a prescaled anchor timer). Classification: hardware capacity.
3. **Coding.cells is not lowered** (compiler; the port has no cell table, asks 4/8), and the barrel checker raises on it as the process is declared, which aborts a module's other programs too (the cells board is declared lazily on the neutral target only). Classification: compiler.
4. A fresh anchored send after a grid needs `hold (cycles 1)` first (`~at` is for a transfer that does not continue the grid; set 3's G-AT-CONT). Classification: language (minor).

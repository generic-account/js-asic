# POCSAG pager decoder at 512/1200 bit/s (ITU-R M.584-2, Annex 1)

Base: r4-heldout4 0f6ae74 (dsl-v4 d640727), merged into r4-heldout4-b.

Files: pocsag.ml (pocsag_tx, the partner: the 576-bit preamble, up to 2 batches of the host's 16 codewords, BCH(31,21) and even parity by nested `crc` items; pocsag_rx, the pager: the sync hunt, per codeword the syndrome by long division in a `loop`, the parity by XOR folds, single-error correction by a `table` of the 31 single-error syndromes, the address filter by frame position, the message codewords to the host until an address or idle codeword or a missing sync codeword), pocsag_test.ml (bench, with a reference encoder). Pins: pg_out uo 0, pg_in ui 0. Boards: pocsag_tx_board, pocsag_rx_board, pocsag_loop_board.

The bit time is the param `div` (1200 bit/s = 50000 cycles, 512 = 117187, -4 ppm); the lines' `~min` (the speed the build checks) is 4000 cycles. M.584 values from memory (spec caveat in pocsag.ml).

Feature probed: the 576-bit preamble, the sync codeword search, batches of 16 codewords, the BCH(31,21) syndrome + even parity.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| transmitter | workaround: the batches are one send with the 2nd batch behind an in-frame test (no frame repeat; a run between two sends is late on the barrel at any bit time) | pass / not reached (the module's decoder refusal stops the barrel build; compiler: 1 slot as one frame, >8 slots "3 cycles late" as a per-batch send loop) | 1 | - / 634 (4 batches: 1254, over the SRAM) | 100 % (fits 4000-cycle bits, 15 kbit/s) |
| decoder | workaround: the 32-bit sync is a 16-bit hunt + a 16-bit expect (hunt patterns are 16 bits at most); BCH and parity checks in steps (`crc ~ok` gives no syndrome) | pass / **refused**: "the first item after the transfer before on its port is 63 / 2959 cycles late" (the codeword receives, which continue the grid, with the decode between) | >8 (compiler, "between transfers") | - / 261 | engine 100 %; barrel none at any bit time |

Image, package C: `image pocsag_tx_board: fits (words 649, data words 80, slots used 1)`; `image pocsag_rx_board: fits (words 263, data words 96, slots used 1)` and `image pocsag_loop_board: fits (words 912, data words 176, slots used 2)` although the compiler gives pocsag_rx >8 slots (see gap 4).

Bench (interpreter, 0 failures):
- Reference: the idle and sync codewords are BCH codewords with even parity (the encoder from memory agrees with both constants).
- (1) Transmitter looped to the decoder at 4000 cycles a bit, 2 batches: the 1664 wire bits equal the reference (preamble, sync, BCH, parity), every edge on the bit grid; another pager's address and message in frame 0 are filtered out; our address (RIC 1234567, frame 7) with function 3, its message across the batch boundary (3 codewords), ended by an idle codeword; our address again in batch 2 frame 7, ended by idle.
- (2) Behavioural sender with errors: an address bit, a check bit, the parity bit and the flag bit corrected (status 1), a double error reported (status 2, sent on as received), an idle codeword with an error recognised after correction.
- (3) The transmitter's preamble at 1200 bit/s (40 bits, edges 50000 cycles apart) and 512 bit/s (16 bits, 117187). POCSAG_SLOW=1 adds the loop at 1200 bit/s (56 M cycles; not run for this report).
- The decode run (syndrome, parity, 31-entry search) costs ~1500 cycles on the engine: at 1000 cycles a bit the interpreter reports the receive late (Timing_violation), so the engine needs >= ~2000 cycles a bit (30 kbit/s), well above the standard's 2400 bit/s.

e2e (RTL, CHIP_PKG=C, the short bench: the transmitter's first 64 bits at 4000 cycles a bit; the decoder is refused): see the last section.

## Gaps

1. **Compiler: no work between two receives (or sends) that continue a grid** (set 3 gap 1). Each codeword's decode must run between its receive and the next codeword's, which continues the grid; on the barrel the next receive's first item must be at the port before the last read of the one before, so even 6 ops are late ("63 cycles late" with the hunt's expect, "2959" after the decode; ">8 slots between transfers" in jsc). The same rule makes a batch loop of sends late by 3 cycles at every bit time. Smallest fix: issue the next transfer's first port item ahead of the run (the port holds one item), or let a receive deposit its last word to a buffer so the run has a bit time. Classification: compiler.
2. **Language: a `~hunt` pattern is at most 16 bits** (`Limits.hunt_bits`); POCSAG's sync is 32. Workaround: hunt the high half, `expect` the low half, re-hunt on a mismatch. Smallest fix: `hunt_bits` 32 (two hunt words). Classification: language.
3. **Language: `crc` gives only `~ok`, not the syndrome.** Correction needs the remainder; it is worked out in a 21-pass `loop`. Smallest fix: `crc ~ok ~rem:var` (store the register after the check bits). Classification: language.
4. **Compiler/image bug: barrel_image accepts pocsag_rx** ("fits, slots used 1") although the compiler's timing analysis gives it more than 8 slots and the checker refuses it; e2e would run a program known to miss its timing. Smallest fix: the image refuses an instance whose compiled slots are None. Classification: compiler (bug).
5. **Language: no frame-level repeat** (set 3 gap 17): a transmission of n batches is one frame with each batch spelled out behind a test; 4 batches are 1254 program words (over the 1024-word SRAM), so 2 here. Smallest fix: `repeat n items` in a frame (a counted loop of items). Classification: language.
6. **Language (minor): no bit-sync on the preamble.** The receiver's grid starts where the hunt's receive starts (fresh, from the run's end), and `~resync` (CAN-style) is the only drift follower; the bench's sender is exact. A DPLL on the preamble's reversals (or `~resync` on any edge) would be the faithful form. Classification: language.

Classification: transmitter **workaround** (one frame per transmission); decoder **workaround** in the language, **not expressible on the barrel** (gap 1).

## e2e result (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=300000, short bench: the transmitter's first 64 bits)

**PASS** (pocsag_tx_board, 264000 cycles, 70 pin changes). The decoder was not run on the RTL (refused; its image "fits" only through gap 4).

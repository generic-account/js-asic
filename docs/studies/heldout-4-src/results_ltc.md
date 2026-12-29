# SMPTE LTC reader at 0.1x-10x play speed, forward and backward (SMPTE ST 12-1, clause 9)

Base: r4-heldout4 0f6ae74 (dsl-v4 d640727), merged into r4-heldout4-b.

Files: ltc.ml (ltc_reader: an edge-timed biphase-mark decoder, a 3/4-bit threshold that follows the speed bit by bit, two 80-bit shift registers (one per bit order), the sync word at the end of one (forward) or the start of the other (backward), a frame pushed once 80 bits have come since the last sync word, with the direction and the last bit's length; ltc_generator, the partner: 30 fps frames from the host, bit 27 set for an even number of 0s), ltc_test.ml (bench). Pins: ltc_in on ui 0, ltc_out on uo 0. Boards: ltc_read_board (the reader), ltc_loop_board (generator + reader).

30 fps: 2400 bit/s = 25000 cycles a bit; 10x = 2500, 0.1x = 250000. ST 12-1 values from memory (spec caveat in ltc.ml).

Feature probed: biphase mark at a varying speed (0.1x-10x), the 80-bit frame, the sync word, reverse direction.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| reader (edge-timed, `wait ~elapsed` on `rises \|: falls`) | workaround: decoding is done in steps; `Coding.biphase_mark` reads on a fixed grid and cannot follow a speed change | pass / pass | 1 | 503 / 197 | 0.1x-10x at 30 fps (2500-250000 cycles a bit) and a ramp inside a frame, both directions; `min_gap (us 20)` (the half bit at 10x) is checked |
| generator, direct (`Coding.biphase_mark`) | as-is | pass / **refused** ("no barrel lowering: Coding.cells"); the interpreter loop bench passed with it | - | - | 1x |
| generator, as written (NRZI on half-bit cells, a byte's 16 cells by a 256-entry table) | workaround | pass / pass | 1 | 468 / 232 | 1x (12500-cycle cells) |

Image, package C: `image ltc_read_board: fits (words 197, data words 56, slots used 1)`; `image ltc_loop_board: fits (words 438, data words 361, slots used 2)`.

Bench (interpreter: 0 failures; barrel checker build h3build/ltc/c: 0 failures):
- (1) Generator looped to the reader, 1x, 4 frames: every wire interval is 12500 or 25000 cycles; the reference decode gives the 320 bits (frames, sync words, bit 27) exactly; each frame has an even number of 0s; the reader gives frames 2 and 3, forward, 25000 cycles a bit.
- (2) Behavioural source (8 lead-in 0s, the sync word of the frame before, the frames, 8 trailing 0s): 10x forward and backward, 2x backward (3 frames), a ramp 1x -> 10x over 3 frames, a ramp 10x -> 1x backward over 2 frames, 1x, and (LTC_SLOW=1) 0.1x: every frame's 64 bits, its direction, and its last bit's length (to 4 cycles of the source's) are right.
- The reader needs one whole 0 bit to lock its threshold, and a frame is complete only at the edge that ends its last bit (the next frame's first edge), as any edge-timed reader.

e2e (RTL, CHIP_PKG=C, the short bench: 10x forward and backward): see the last section (run after loconet's).

## Gaps

1. **Language: cell codings do not resync** (set 3 gap 15). `Coding.biphase_mark` reads each cell at a fixed grid from the receive's start, so even 0.25 % of speed error loses it; LTC's whole point is a reader that follows 0.1x-10x shuttle. Smallest fix: an edge-timed reading of `biphase_mark` (each bit's length from the transition at its start, a half/whole threshold from the last bit), or `~resync` on cell codings. Classification: language.
2. **Compiler: no barrel lowering of cell codings** (`Coding.cells`, `biphase_mark`), so the direct generator is refused; NRZI half-bit cells + a 256-entry table is the workaround (232 words). Smallest fix: lower `Coding.cells` sends as NRZ cells from a table (the cells per bit are a constant table of the coding state), the reader as above. Classification: compiler.
3. **Checker: a refused process stops the whole OCaml module** (the `let%process` raises at module init under the barrel target), so with the direct generator in ltc.ml even the reader cannot be checked for the barrel. Smallest fix: record a refused process's problem and raise only at `program`/`jsc` (or per board). Classification: checker.
4. **Checker: the words estimate is 2.0-2.6x the compiled count** (503 / 197 reader, 468 / 232 generator; set 3 gap 6). Harmless here. Classification: checker.

Classification: reader **workaround** (edge timing in steps instead of the line coding; everything else, the sync word in both orders, the 80-bit frame and the speed range, is expressed directly); generator as-is in the language, workaround on the barrel.

## e2e result (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=900000, short bench: 10x forward and backward)

**FAIL**, first difference `host pop ltc_reader.info #0: want 9c4, got 8a4`: the frames (bits 0..63, both directions) agree; the reported bit length is 2212 (forward) / 2296 (backward) on the RTL against 2500. The bit length is `~elapsed` summed over the bit's intervals, so the RTL's `~elapsed` comes out ~100-150 cycles short per interval: it seems to count from the end of the run after the wait before (the decode, ~15-20 ops at 8 cycles), not from that wait's end as proto.mli says (diagnosis: compiler, bug: `wait ~elapsed` after a run). Decoding survives it because the threshold is relative.

5. **Compiler (bug): `~elapsed` excludes the run between two waits on the RTL** (above). Classification: compiler.

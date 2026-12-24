# PDM microphone receiver (digital MEMS mic data sheets: CLK from host, 1 bit/clock, L on rise / R on fall, shared DATA)

Files: pdm.ml (raw, mono CIC, stereo), pdm_rawonly.ml (raw alone, for the engine target), pdm_probe.ml + pdm_probe.files (the mono loop unrolled once: checker probe), pdm_test.ml (bench). Run: `bash .hub/tmp/run.sh pdm barrel`, `bash .hub/tmp/btest_pq.sh pdm` (bench under the barrel target; pdm.ml's CIC does not build for the engine). Sweep: `bash .hub/tmp/pdm_sweep.sh 10 6 5`, `bash .hub/tmp/pdm_sweep2.sh 10 8 6 5` (`PDM_HALF` = half period in cycles).

CLK = 10 + 10 cycles = **3.000 MHz**. 3.072 MHz is 19.53 cycles, so it can't be made exactly. 3.000 MHz is inside the mics' 1.0-3.3 MHz range. Exact 3.072 MHz needs M9 (fractional timer) or a 61.44 MHz board clock.

The decimation filter runs in the thread: a popcount of each 16-bit word (SWAR, 8 ops), which is sinc1 of 16; then a 3rd-order CIC of 4 at the word rate. The output is 16-bit two's-complement PCM at 46.875 kHz (it would be 48 kHz at 3.072 MHz). A classic sinc^4 of 64 at the bit rate needs about 4 adds per bit, which is more than the 5 ops a bit gives at 2 slots, so that filter was not attempted.

| variant | expressible | engine checker | barrel checker | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| raw: PDM words to the host (host decimates) | yes | pass | pass | 1 | 7 / 4 | 3.0 MHz (std 3.072, -2.3%); port-bound, 2 ops per 16 bits |
| mono, CIC in the thread | with workaround (a pipelined loop the language can't state; see G1) | **fail**: "receive continues a grid; costs 45 cycles, due in 7" | pass, but unsound (G1) | checker 1; actually **2** (hand count: 43 ops a word, 344 cycles at 1 slot > 320) | 121 / 40 | at 2 slots up to ~5.5 MHz (P ≥ 10.75); at 1 slot ≤ 2.79 MHz (pauses at 3.0) |
| stereo, 2 threads (R: clocked_by Fall on the CLK pin) | language yes; **chip no** (G4) | fail (as mono) | pass (wrongly: both threads use the DATA pin's one port) | 2 × 2 | 2 × 121 / 2 × 40 | not realizable on tport; with M5 it would be 1 thread (masked popcounts, ~70 ops per 32 bits, ~2 slots) |
| probe: mono loop unrolled once | — | — | pass, "306 cycles to spare" at P=10 and 1 slot, where 41 ops × 8 = 328 > 160 | compiler: 1 at P≥12, 2 at P=10 | 237 / 78 | compiler events `i16/2 i16/41` |

Bench (interpreter, barrel target; step costs are the engine's). A model of two mics: first-order sigma-delta of a sine, L 1 kHz and R 3 kHz. DATA is driven by L while CLK is low and by R while it is high, each reacting `hold` cycles after the edge on the wire.
- raw: every word matches the bits sent (MSB first).
- mono: PCM is bit-exact against an OCaml reference of the same filter. Hold 2 and 4 pass.
- stereo: L and R are both bit-exact at hold 2 and 4.
- hold 1 (data changes the cycle after the edge): both channels misread the neighbour's bit (expected; see G3).
- The interpreter pauses CLK 80 times (half periods of 36 and 49 cycles), once per word, because it runs the engine's 45-cycle run before the next word. The barrel's repeating RX word would not pause at 2 slots.

## Gaps

- **G1 Pipelined receive loop (language semantics + checker soundness).** The rolled `receive; work; goto` loop has these problems:
  - proto.mli's "Due" rule makes it a build error: the run must fit in the bit gap, and here 45 cycles don't fit in 7.
  - The barrel checker never charges the work after the receive. A machine back-edge into a grid that continues is not modelled as a steady loop, and the report says "tightest: -".
  - Unrolled by hand, the checker still finds 306 cycles to spare at P=10, where the work can't fit.
  - The compiler's -v marks 320/332 as "fit yes" at 1 slot on our clock, because it accepts pauses.

  It runs on barrel because the port repeats RX words.
  - **Fix:** in the checker, treat a goto cycle through a grid-continuing transfer as a steady loop, with work per pass ≤ bits × P. In the language, say that a continuing grid's run may overlap the next word ("work per word"), instead of the engine's per-bit room.
  - **Layer:** language/compiler.
  - **LUT:** no.
  - **M1-M10:** M1 (run intervals) only in part; the steady-loop rule is new.
  - **Also in:** any per-word DSP or checksum on a continuous stream: PDM, and probably USB FS (1), PROFIBUS (2) and RFFE (13) where a frame is several receives.
- **G2 No "must not pause" on a clock we drive (language/checker).** On a `clocked` line a late item silently stretches CLK, and the checker accepts it. For PDM (and any clock that sets a sample rate) a pause is a spec violation and an audio-rate error.
  - **Fix:** `Timing.clocked ~free_running:true`, which makes any pause a build error. Small.
  - **Layer:** language/checker.
  - **LUT:** no.
  - **M1-M10:** new.
  - **Also in:** none of the other 15 needs it; I2S MCLK-style uses outside the set would.
- **G3 Read point fixed at our clock's sample edge (language/compiler).** DATA is read about 2 cycles (33 ns) after the CLK edge reaches the pin. A mic whose DATA hold or tHZ is under ~33 ns, or a stereo partner that starts driving sooner, is misread (bench: hold 1 fails). The port can already time the data port with its own a/b and start it on the clock port's cycle (tport §1, "clocked (our clock)"), so the read could come before the edge.
  - **Fix:** `Timing.clocked ~read:(time before the sample edge)`.
  - **Layer:** language/compiler only.
  - **LUT:** no.
  - **M1-M10:** new.
  - **Also in:** Microwire (12, DO read), RFFE (13, read at 26 MHz), cJTAG (11, TDO on TMSC).
- **G4 One pin's port can't serve two threads (checker soundness + language).** Stereo needs a read on both CLK edges on one DATA pin. Two processes express it and pass the checker, but tport has one port per pin, and the checker counts ports per instance, not per physical pin.
  - **Fix:** a chip check that a pin is the rx/tx of at most one thread's timed line, plus M5 (`~sample:Both`, one thread; the L/R bits interleave, popcount `w & 0x5555` and `(w >> 1) & 0x5555`).
  - **Layer:** checker + language (M5). The port already reads on both edges.
  - **LUT:** no.
  - **M1-M10:** M5 covers it; the checker rule is new.
  - **Also in:** cJTAG (11, both-edge TMSC), RFFE (13) if read on both edges.
- **G5 Exact 3.072 MHz (port).** The rate is 19.53 cycles.
  - **Fix:** M9 (fractional b), or the board clock at 61.44 MHz.
  - **Layer:** port hardware (frozen) or the board.
  - **LUT:** no.
  - **M1-M10:** M9.
  - **Also in:** none needs it strictly; IO-Link 230.4k (5) and MDB/KNX 9600 (15, 3) are fine at ±0.2%.

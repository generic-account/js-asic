# APA102 / SK9822 LED strip driver

Files: apa102.ml (apa102_driver: a start frame of 32 zeros; one send per LED, `111` + the host word of 5-bit brightness and B G R; for SK9822 a 32-zero reset frame; an end frame of 16-bit words of 1s or 0s, at least 32 bits and at least n/2 bits), apa102_test.ml (a behavioural strip: DI read at each CI rise, parsed as LEDs do, end-of-frame clocks counted).

The APA102 data sheet gives no maximum clock. Here it is 10 MHz: 3 cycles a phase (`APA102_HALF`).

| variant | expressible | checker engine / barrel | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|
| dsl-v4 | as-is (one send per LED: no repetition inside a frame) | **fail** at 10 MHz ("a send continues a bit grid; ... costs 4 cycles; the bit is due in 3"), passes from 3.75 MHz (8-cycle phases) / pass at 10 MHz, our clock pauses | 2 (pauses); jsc ">8 (our clock: runs, below top speed)" | 86 / 42 | barrel: 10 MHz bit clock, a 22-cycle pause per LED frame (about 9.0 MHz average); interpreter 9.85 MHz average. The strip is clocked, so pauses are harmless |
| lang-ext | not written: `loop` takes no transfers, so the per-LED send stays | | | | |

Bench (interpreter, 0 failures):
- 4 LEDs APA102 with an end frame of 1s: start frame 0, frames `E00001FF E72804FE EE5007FD F5780AFC`, 32 end clocks.
- 4 LEDs SK9822 with end 0s: as above, then a 32-zero reset frame and 32 end clocks.
- 100 LEDs SK9822: all 100 frames, then 64 end clocks (need 50).

CI runs at a 6-cycle period, 6..11 with the pauses.

e2e (RTL, with `JS_ASIC_TARGET=barrel`, since the engine checker rejects 10 MHz): **SKIP**, `image: apa102_driver: slots > 8`. The compiler wants more than 8 slots to keep the clock running between LED sends, and has no pausing fallback in the image. The checker accepts 2 slots with pauses.

Gaps:
- **G-REPEAT-FRAME** (language): a frame cannot repeat items n times. The 111 header comes before every 29-bit host word, so it is one send per LED, with a run between that pauses our clock (engine: a build error at 10 MHz). The host could push 32-bit words with the header itself, which would allow one `stream ~words:n`, but then the chip no longer makes the LED frame. Smallest fix: a `stream ~prefix:c` (a constant before each word), or a frame-level `repeat n [items]`. lang-ext: no (`loop` is steps only, no transfers).
- **G-END-COUNT**: the n/2 end clocks are made as k 16-bit words (k = n/32 + 1, at least 2), so up to 15 extra clocks; harmless. A run-time `~bits` up to 16 bits on a 16-bit pad would make it exact for n <= 32 only.

Classification: dsl-v4 **as-is** on barrel, **workaround** for the engine target (it needs 8-cycle phases). lang-ext: same.

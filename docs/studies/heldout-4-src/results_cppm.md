# RC PPM (CPPM) decoder + 8-channel servo PWM generator (no published standard; RC conventions, spec caveat in cppm.ml)

Base: r4-heldout4 0f6ae74 (origin/dsl-v4 d640727).

Files: cppm.ml (cppm_decoder: PPM ui 0; servo_gen / servo_gen6: s0..s7 on uo 0..7; 8 `let%shared` channel words from decoder to generator), cppm_test.ml.
Feature probed: run-time pulse widths of 1-2 ms measured edge to edge, a sync gap > 3 ms, and 8 servo outputs at 50 Hz driven from the measured values.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| decoder: back-to-back `wait (rises ppm) ~elapsed:t` (18 bits), `t >= 180000` = sync, else store into shared `ch_i` (a branch per index) and push | as-is | pass / pass | 1 | 315 / 84 | exact: every channel to the cycle |
| generator: `drive s_i high; hold (cycles_of ~min:(us 900) (ch_i - 9))` in sequence, 50 Hz | workaround (width offset by the run cost, bench-calibrated; 50 Hz by a `stable` timer, anchors too short) | pass / pass at 6 servos | 1 | 244 / 118 (6 servos) | widths exact (interpreter), period 1 200 000 cycles exactly |
| 8 servos on 8 pins | as-is in the language; **refused on package C** ("8 pins used as ports ... package C has 6 ports (pin mux)"; jsc: "pin s7 is on a host SPI pin (no port)") | pass / refused | - | - | - |

Package-C image: `image cppm_board6: fits (words 222, data words 64, slots used 2)`; `image cppm_board: REFUSED: servo_gen: not compiled (pin s7 is on a host SPI pin (no port))`.

Bench (interpreter; 8 servos on the neutral target, 6 on the barrel checker; 0 failures): a behavioural transmitter sends frames A A B B, 15.5 ms each: 8 channels between leading edges of 400 us pulses, then a sync gap of more than 3 ms. A = 1000 1500 2000 1100 1200 1300 1400 1900 us; B = 1900 1000 1250 1750 2000 1001 1600 1450 us. Frames 2-4 are pushed exactly (index, us x 60); frame 1 has no sync gap before it, so it is not taken. Each servo pulse equals the value decoded before it starts: 19 pulses (8 servos) or 15 (6 servos), every one exact. The pulses come one after another: s(i+1) rises in the cycle s(i) falls. The s0 period is 1 200 000 cycles (20 ms).

e2e (RTL, CHIP_PKG=C, CPPM_SERVOS=6, E2E_MAX_CYCLES=2600000): not finished at hand-back (the run was stopped; the orchestrator reruns the RTL column).

## Gaps

1. **Package C has 6 port pins; 8 servo outputs need 8** (hardware capacity). The 8-servo board passes the language and the interpreter. The barrel target refuses it at the program, and jsc says s7 "is on a host SPI pin (no port)". Smallest fix: 2 more port pins in the package's pin mux, or a pin that `drive`s without a timed port (a plain GPIO output is enough for a servo pulse). Classification: hardware capacity.
2. **Anchors are 16 bits (at most 32704 cycles, 545 us)** (language limit, not stated in proto.mli's Anchors section). The 50 Hz frame as `hold ~mark:frame` / `hold ~from:frame (ms 20)` is refused ("an anchor is 16 bits"). Workaround: a `stable` 1-bit timer restarted by a store, as set 3's SNES poll; it is exact here after a 3-cycle bench calibration. Smallest fix: anchors of 32 bits (2 register words), or at least document the limit. Classification: language (limit).
3. **A pulse of run-time width costs its run** (language). `drive; hold (cycles_of w); drive` is w plus the run after the hold: 9 cycles here (the next drives and the next width's mux and setup), 1 after the last. The width is corrected by a bench-measured constant, so a target whose runs cost otherwise (the RTL) is off by the difference. `hold ~from` takes only a constant. Smallest fix: `hold ~from:a (cycles_of x)` (a run-time offset from an anchor), or a `pulse pin level (cycles_of w)` step. Classification: language.
4. **Shared words are written by a branch per index** (language; minor). `let%shared` has no array form, so the decoder stores into ch_i through 8 branches (part of the decoder's 315-word estimate). A shared array would do it in one store. Classification: language, minor.

Classification: decoder **as-is**; generator **workaround** (run-cost calibration, stable timer); 8 outputs refused on package C (hardware capacity), 6 fit.

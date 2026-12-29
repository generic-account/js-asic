# HX711 load-cell ADC reader (Avia HX711 data sheet: Serial Interface, Table 3, Fig. 2 timing, Reset and Power-Down)

Base: r4-heldout4 0f6ae74 (origin/dsl-v4 d640727).

Files: hx711.ml (hx711_reader: PD_SCK uo 0, DOUT ui 0; read_one, stream_all, power_down), hx711_test.ml (bench with a behavioural HX711).
Feature probed: 24 clocked bits after DOUT ready, then 1-3 more pulses whose total (25/26/27) selects the next conversion's channel and gain; power-down by PD_SCK high > 60 us.

| variant | expressible | checker engine / barrel | slots | words (checker est / compiled) | speed vs standard |
|---|---|---|---|---|---|
| `wait (is dout low); hold (ns 100); receive (clocked ~sample:Fall ~idle:low, 1 us / 1 us) [ field value (24); skip extra ]`; power-down: `drive sck high; hold (us 61); pop wake` (rest drives the clock low: the wake-up) | as-is | pass / pass | 1 | 74 / 51 | 100 %: written at the typical T3 = T4 = 1 us; at the fastest (0.2 us / 0.2 us, P = 24) the barrel checker needs 2 slots and the compiler 1 (24/28 window, fits); bench values pass there too |

Package-C image: `image hx711_board: fits (words 59, data words 48, slots used 1)`.

Engine needs: 3 register words, 1 flag, 1 watch, 2 ports, 1 clock.

Bench (interpreter and barrel checker, 0 failures):
- (1) Four reads with `extra` = 1, 2, 3, 1. Values 123456, 800000, 7FFFFF, FFFFFF (MSB first, 2's complement) all read. The model counts 25, 26, 27, 25 pulses (Table 3). Every PD_SCK high is 60 cycles and every low between pulses 60 (T3, T4). DOUT fall to first rise is 11 cycles (T1 >= 0.1 us = 6).
- (2) stream_all gives 4 samples and is stopped while waiting for DOUT. power_down holds PD_SCK high for 6002 cycles (> 3600 = 60 us), and the model enters power-down. A pushed `wake` ends the transaction, the rest level (low) wakes the model, and the next 25-pulse read returns its value.

e2e (RTL, CHIP_PKG=C, E2E_MAX_CYCLES=150000): FAIL (run on the earlier base f894300; not rerun on 0f6ae74 by hand-back). Case 1 (the 4 reads) **PASS**, 24347 cycles, 206 pin changes. Case 2: `FAIL uo0 #200 (cycle 26740): want 1 at 26740 (after hx711_reader.power_down's start at 26738 ...), got 1 at 32469; later-start latency ... excess max 5729/16`. Diagnosis (likely, not chased): the host's stop of `stream_all` came while it waited on `wait (is dout low)`. The RTL acted on it only after the model's next conversion came ready, about 2500 cycles later, plus one more 25-pulse read (3000 cycles). That makes 5729 cycles, and the RTL has 44 more pin changes. So a host stop during a pin `wait` is deferred on the RTL; the interpreter stops at once.

## Gaps

1. **The 25th-27th pulses are `skip extra`** (language; none). A clock-only count after the data is direct: no gap.
2. **Power-down is a transaction that holds the clock high until the host stops it** (language; minor). The rest level (low) wakes the chip, which is what the data sheet wants. The direct form would be a drive that outlives its transaction (a pin `~rest:high` for the clock); none is needed. Classification: language, minor.
3. **A host stop during a `wait` on a pin is deferred on the RTL** (hardware feature; a bug, from the e2e diagnosis above, to confirm). The interpreter cuts the wait off at once (proto.mli Time: the host's stop wins); the RTL ran the next conversion first. Smallest fix: the stop is checked in the wait's condition (as an `~on`).

Classification: dsl-v4 **as-is**.

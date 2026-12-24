# DCC (NMRA S-9.1 / S-9.2): command station TX + decoder RX

Files: dcc.ml (station, decoder, board with `copy ~inverted` for the second rail), dcc_test.ml.

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| station TX (pulses: 1 = 58+58 us, 0 = 100+100 us; preamble 14, start/separator 0s, XOR byte, end 1; idle packets FF 00 FF when no command) on uo 0, rail B = `copy ~inverted:true ~from:(uo 0) (uo 1)` | yes | pass | pass, 3476 cycles to spare | 1 | 91 / 80 | standard (exact 3480 / 6000 cycle halves) |
| decoder RX (pulses reader read at 79 us, `~hunt` 10 ones + 0, byte + separator per transfer, XOR check) | yes (no half-width check) | pass | pass, 11679 to spare | 1 | 74 / 42 | standard; either track polarity |

Bench (interpreter): station -> decoder on rail A and on the inverted rail B: first packet 03 3F 90 + error byte AC, status ok, then idle packets FF 00 FF ok; rails exactly complementary every edge; half periods on the wire exactly {3480, 6000} cycles.

Notes: the pulses reader returns the raw level at `~read`, so the symbols start low (a 1 is high at 79 us). With the polarity inverted the reader syncs on each bit's middle and still reads the right bits (equal halves).

Gaps:
- G-PULSE-WIDTH-CHECK (language; port has stamps): a decoder must reject halves outside 52..64 us (1) / 90..10000 us (0); the pulses reader takes any timing and never reports a violation (same gap DALI noted). Smallest fix: a `~tolerance` (min/max per segment) on `Timing.pulses` with an `~else_` on the receive, or receive edge timestamps (the port's stamp mode exists; the language has no item for it). LUT: no (it is timing, not level coding). Also: joybus, DALI, IR NEC, S/PDIF preamble timing.
- G-STRETCH (language): S-9.1 allows stretched zeros (up to 9900 us halves, analog-loco DC component). Symbol lengths are constants; a run-time zero length is not expressible on a pulses line. Fix: `cycles_of` allowed in a pulses segment. LUT: no. Also: none else in the set.
- RailCom cutout (S-9.3.2) not attempted (optional).

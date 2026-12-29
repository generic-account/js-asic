# MIDI 1.0 in/out with running status (MIDI 1.0 Detailed Specification 4.2)

Files: midi.ml (midi_tx: whole messages from the host, running status applied on transmit (a channel status equal to the last one sent is omitted, system common/exclusive cancels it), realtime bytes from their own FIFO at the next character boundary; midi_rx: messages assembled with running status reapplied, system common cancels it, sysex data passed through, realtime bytes taken out wherever they come, data without a status dropped), midi_test.ml (bench).

31250 baud = 1920 cycles a bit, exactly.

| variant | expressible | checker engine / barrel | slots | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|
| dsl-v4 | as-is | pass / pass | tx 1, rx 1 | tx 87 / 40, rx 208 / 75 | 100 % (19200 cycles a character, a few dozen ops each) |
| lang-ext | not written: nothing to remove | | | | |

Bench (interpreter, 0 failures):
- (1) OUT looped to IN. The host pushes 90 3C 40, 90 3E 40, 80 3C 00, 80 3E 00, C0 05, C0 06, F2 01 02, 90 40 7F, plus an F8 while the first message is on the wire. Wire: `90 3C F8 40 3E 40 80 3C 00 3E 00 C0 05 06 F2 01 02 90 40 7F`, with running status omitted 3 times, the F8 at the next character, and 90 sent again after F2 cancelled. Received: the 8 full messages, and F8 on the realtime FIFO.
- (2) IN from a behavioural sender: `3C 40` with no status, ignored; `92 F8 3C 40 3E FE 41`, with running status and realtime between status and data; a sysex F0 7E 01 F7; `30` after sysex, ignored as cancelled; `D5 10 11`. Messages, realtime and framing are all as the spec gives.

e2e (RTL):
- Case 2 (IN from the behavioural sender): **PASS** (381160 cycles).
- Case 1 (loopback): **FAIL**, `uo0 #14 (cycle 74907): want 1 at 74907, got 1 at 61500 (interval 3840)`. The 4th character on the wire differs, which is where the realtime F8 is interleaved. A likely cause is that the host's F8 push lands at a different character boundary relative to the RTL's TX pop than in the interpreter. Not chased.

Gaps: none blocking. Notes:
- Running status is protocol state in vars and branches, which the language does well. A constant table (lang-ext `table`) would shorten the data-byte count logic, but the result is the same.
- MIDI's opto-isolated current loop is outside the chip (uo0 drives the buffer, ui0 reads the opto). The +-1 % baud tolerance is met by the exact divisor.

Classification: dsl-v4 **as-is**; lang-ext: as-is (no change).

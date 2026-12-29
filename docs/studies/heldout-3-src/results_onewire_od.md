# 1-Wire overdrive master (Maxim AN126 Table 1, DS2431 overdrive commands)

Files: onewire_od.ml (master: standard reset + 3C Overdrive Skip ROM at standard speed, then the function bytes and read slots at overdrive; overdrive reset (H 70 us, I 8.5 us, J 40 us) + CC + bytes; standard reset back to standard speed), onewire_od_test.ml (bench: a behavioural device with both speeds, DS2431 AC limits).

| variant | expressible | engine checker | barrel checker | slots (checker / jsc) | words (checker est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| dsl-v4 (two `Timing.pulses` lines, one frame per speed, 2 us between the standard and overdrive frames) | with workaround | pass (std) | pass | 2 / 1 | 196 / 166 | 100% (overdrive: 1 us write-1 low, 2 us read sample) |

No lang-ext variant: lang-ext removes nothing here (the workarounds are barrel-model ones; lang-ext runs interp-only).

Bench (interpreter): 0 failures. Standard reset low 480 us (28801 cycles), 3C at standard (lows 60/6 us, slot 70 us); then BE at overdrive: lows 7.5 us (450) / 1 us (60), slots 10 us after a 0 and 8.5 us after a 1; 32 read slots: master low 1 us (60), a device 0 held to 3 us (180), master samples at 2 us; data 12 A5 00 FF read back. Overdrive reset: G 2.5 us, low 70 us (4201), presence 2.5 us after the release, first slot 118.6 us after the reset's fall (70 + 8.5 + 40 + costs); device logs `od reset, rom CC od, func BE od`. Standard reset returns the device to standard speed. No device: No_presence.

e2e (barrel RTL, open loop): the no-device bench PASS; the main bench FAIL at uio0 #2 (cycle 57608): the RTL runs ~25 cycles behind the interpreter (start + a 480 us hold 15 cycles longer), so its bus check after J (is dq low -> Bus_short) reads the interpreter's own first slot low on the shared net and fails Bus_short. An open-loop artefact of a check right at the edge of the other side's next drive, not a divergence of the RTL's own timing.

Gaps:
- **G-JUNCTION-FRESH** (checker/barrel model): a fresh transfer right after another on the same port (here the overdrive frame after the 3C frame, or a frame per part behind a `branch`) is found 60-90 cycles late at 8.5 us a bit (510 cycles); the barrel model counts the run's ops as delaying the next transfer's first port item. Workaround: one frame per speed (a 0-word stream sends nothing) and a 2 us hold (AN126 tREC od >= 1 us; 1 us still 22 cycles late). Smallest fix: model a fresh transfer's first item as queued during the run (or have the compiler queue it before the run's ops). lang-ext: no.
- **G-READSLOT** (language, minor): a read slot is a `by_receiver` 1 symbol: its length is the write-1 symbol (A + B = 8.5 us), and the reader moves on by the symbol it read (10 us after a 0), not AN126's A + E + F = 9 us. Within tSLOT od (6..16 us). Smallest fix: a third symbol for read slots (lang-ext `Timing.pulses ~others` + `syms`) or `by_receiver ~symbol`. lang-ext: partly (`~others`).
- Speed switching inside a transaction (3C at standard, then overdrive) is two lines on one pin: expressible as-is.

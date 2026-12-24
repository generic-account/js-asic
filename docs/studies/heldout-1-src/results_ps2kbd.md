# PS/2 keyboard: device + host

Files: ps2kbd.ml (device `keyboard_device`, host `ps2_host`, one board sharing two open-drain pins), ps2kbd_test.ml. Overlap: dsl/fanout/ps2.ml already has a device (the design was tuned on it); this device is written fresh and simpler; the host side is new.

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| device: our clock 30/30 us (16.7 kHz, the top), send start/8 LSB/odd parity/stop with data changing mid-high; host request-to-send seen as CLK high & DATA low, clock in 8+parity+stop, by_receiver ACK; inhibit by `~on stable(CLK low 50 us)`; answers FA/EE/FE | yes | pass | pass, 1775 cycles to spare | 1 | 106 / 68 | standard (16.7 kHz; 10 kHz by t_low/t_high) |
| host: clocked_by the device's clock (fall to read, rise for the device to read); RTS = CLK low 110 us, DATA low, CLK released; waits for the device's first fall, sends 8+parity+stop, reads ACK (by_receiver); waits for the answer byte before the next command; 15 ms / 20 ms timeouts | with workaround (see first gap) | pass | pass, 3528 to spare | 1 | 101 / 63 | standard |

Bench (interpreter): host sends ED 02 EE; device receives all three, answers FA FA EE; device sends 1C F0 1C; host receives all six with parity and stop good; CLK low phases 1800 cycles (30 us) and the host's 115 us inhibits.

Gaps:
- G-PRE-CLOCK-BIT (language): the host's start bit is driven before the device's clock exists (the device's first rise reads D0). A fresh `clocked_by` send changes its first bit at once unless it sees a recent change edge, so a plain `send` after the RTS released DATA immediately (found in the bench). Workaround: `drive data low` for the start bit, then `wait (falls clk)` before the send so D0 goes out t_hold after the device's first fall. Costs nothing measurable but relies on a subtle fresh-start rule. Fix: let a fresh clocked_by send say "first change at the next change edge" (`~first:`Next_edge`), or allow a frame item before the first clock edge. LUT: no. Also: I3C/SMBus target sides, SWD-like turnarounds.
- Host must wait for the device's answer before its next byte (otherwise its RTS inhibits the FA and the device overwrites it): protocol logic, expressible (a wait with timeout); noted because the first version lost answers.
- None of the port features is missing: open drain, our clock, clocked_by, readback not needed.

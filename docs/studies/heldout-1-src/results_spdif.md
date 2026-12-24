# S/PDIF (IEC 60958), 48 kHz

Files: spdif_tx.ml (chip-coded TX), spdif_txh.ml (host-coded TX), spdif_rx.ml, spdif.ml (boards), spdif_test.ml (bench).

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| TX, chip codes BMC | with workaround | pass at 10 cyc/half slot (needs ~sample:1 on a tx-only line so the 5-cycle run between subframes fits; host flags block start) | FAIL: 2-bit items 67 cycles late at 10 cyc; fits at 50 cyc/half (0.6 Mbit/s slots, 9.4 kHz = 20% of std); also ~1559 words > 1024 SRAM | - | 1559 / - | engine: 46.875 kHz at 60 MHz (2.3% slow; exact 48 kHz needs a 61.44 MHz chip clock); barrel 20% |
| TX, host codes BMC (pushes 64 NRZI half slots/subframe) | with workaround (host does line coding) | pass | pass, 88 cycles to spare | 1 | 25 / 22 | as above (integer period) |
| RX (Manchester reader on slot boundaries + stable for preamble + NRZ half-slot read) | with workaround | pass | pass (but see hazard) | 1 | 80 / 32 | full 48 kHz: bench passes with an exact 9.7656-cycle model transmitter |

Bench (interpreter): chip-coded TX -> RX 7/7 subframes, host-coded TX -> RX 4/4, exact-rate model -> RX 6/6 after lock (first flagged by parity).

Gaps:
- G-BMC (port/ISA; language): no biphase-mark line coding. TX worked around as NRZI over half slots with each bit expanded to a 2-bit (0,~b) item: fine on the engine, 5x too slow on the barrel (one 2-bit item per op) and 1.5k words. Smallest fix: a coding `Biphase_mark` (TX: toggle at every bit start, again mid-bit for a 1; RX: read the level XOR across the bit). In the port a 4-input line-coding LUT (data bit, previous level, half-bit phase, state) covers BMC TX exactly (level = phase0 ? ~prev : (bit ? ~prev : prev)); RX needs "XOR of the two half-bit reads", which a LUT on (read now, read before) also gives if the port can read at both half-bit points. Also wanted by: (DCC is not BMC) FlexRay no; Manchester-differential users (none in set).
- G-VIOLATION (language): a deliberate code violation (preamble) cannot be read on a coded line ("beyond the promise, what is read is unspecified"); worked around with a stable watch + an NRZ half-slot line + a timed start window. Same class of gap: 1553 sync, DCC none, FlexRay none.
- G-RATE (port/clock): periods are whole cycles; 3.072 Mbit/s is 19.53 cycles. Fix: fractional periods (a phase accumulator / alternating a,b counts) or clock the chip at 61.44 MHz. Also: none of the others need it at 60 MHz except SpaceWire (10 Mbit/s = 6 cycles fine).
- G-TIMED-START (language/checker): the RX is correct only because fixed step costs place a start inside a 10-cycle window and a run ends before a stable fires. The checker has no "this step must start before X" check, and on the barrel run lengths are op counts, so the same program is not timing-equivalent there (the barrel checker passes it without checking those windows).

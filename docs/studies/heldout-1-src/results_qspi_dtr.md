# QSPI NOR flash, Fast Read Quad I/O DTR (EDh, 1-4D-4D)

Files: qspi_dtr.ml (controller + rise reader + fall reader), qspi_dtr_test.ml (bench against a behavioural W25Q-style DTR flash). HALF env = SCK half period in cycles.

| variant | expressible | engine checker | barrel checker | slots | words (est / barrel-a) | speed vs standard |
|---|---|---|---|---|---|---|
| 3 engines: controller (SDR cmd, bit-banged DTR address/mode, SCK via skip), clocked_by Rise reader, clocked_by Fall reader; host merges nibbles | no as one controller; with workaround as 3 engines | pass at HALF=5 (6 MHz SCK, 12 MB/s) on a 3-std chip (the default chip has 2 engines); HALF<5 rejected by clocked_by's 3+t_hold < min_period/2-1 rule (applied to an rx-only line too) | readers fail at HALF=5 ("fits at 11 cycles a bit"); pass at HALF=6; controller's clock-only skip needs 20 cycles a clock (pauses, legal) | ctrl 2 (pauses), readers 1+1 | ctrl 692 / 519, readers 16 / 16 each | engine 6 MHz SCK vs 80 MHz DTR (7.5%); barrel ~3 MHz effective (4%); address phase ~16 cycles a half clock (bit-bang) |

Bench: command EDh, address+mode 0x012340FF seen by the flash; 16 data bytes read correctly after the host interleaves the two readers. Passes with the flash's output changing >= 1 cycle after the edge; fails if it changes in the edge's own cycle (real parts: tCLQX ~1.5 ns hold), see hazard.

Gaps:
- G-DDR (language/compiler only): no both-edges timing. A clocked line changes data once and reads at one edge; DTR moves a nibble on each edge, both directions. Smallest fix: `Timing.clocked ~sample:Both` (and `clocked_by ~sample:Both`): a bit time per clock phase, tx changing t_hold after each edge. The port already has it: tport ck mode with erise+efall samples on both edges of the clock net, and a timed data port started on the same cycle as the clock port with a = b = half period changes every half clock; lanes leader for 4 bits. So this is a language/checker/compiler change only. LUT: not needed. Also used by: SD UHS DDR50, eMMC DDR, HyperBus/Octal DTR, I3C HDR-DDR, (DCC/S-PDIF no).
- G-ONE-PORT-PER-PIN (barrel checker hazard): the workaround puts the controller and both readers on IO0..3 (and SCK, CS#); the checker sums ports (6+5+5 = 16 <= 24) but the chip has one port per pin, so the 3 processes cannot each own IO0..3's ports. The workaround would not run on the barrel silicon; the checker does not catch it.
- G-SKIP-ON-LANES (language doc): on a lanes line `skip n` counts wire bits (4 per bit time), not bit periods as proto.mli says ("n bit periods"). Found by the bench; cost 1 debugging round.
- G-SAMPLE-AT-EDGE (electrical): reading at the edge (synchronised clock and data in the same cycle) has 0 margin when the flash's output changes within the same 16.7 ns cycle; DTR controllers sample at a delay or with DQS. Fix: a read delay after the sample edge for clocked/clocked_by lines (tport ck has an "a cycles later" only for the change edge). Port hardware (small: reuse a for reads).
- G-RX-ONLY-CLOCKED_BY (language): clocked_by's "3 + t_hold < min_period/2 - 1" check is applied to receive-only lines, limiting a reader to >= 10-cycle clocks (6 MHz) for no reason (it guards our answer's round trip). Fix: apply it only to lines with ~tx.
- Engines: 3 processes need a chip of 3 engines (engine target) or 3 threads with 4 slots (barrel).

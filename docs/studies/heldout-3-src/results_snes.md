# SNES controller: console reader + controller

Files: snes.ml (snes_host: latch uo 0, clock uo 1, data ui 0; snes_pad: latch ui 1, clock ui 2, data uo 2; one board), snes_test.ml.
Feature probed: a 12 us latch pulse, then 16 reads on a clock we drive (6 us half periods, read at our own fall), polled at 60 Hz.

| variant | expressible | checker engine / barrel | slots | words (barrel est / barrel-a compiled) | speed vs standard |
|---|---|---|---|---|---|
| console reader: latch as a 1-bit `period` frame, `clocked ~sample:Fall ~idle:high` 6/6 us receive, `stable` 60 Hz timer | as-is | pass / pass | 1 | 31 / 22 | standard (latch 720, first fall 360 after it, 16 x 720; poll every 1 000 003 cycles) |
| controller: `clocked_by ~sample:Fall` send from the latch fall, `~on (rises latch)` restart | as-is | pass / pass | 1 | 40 / 19 | standard |

Engine needs: host rf_words 3, 1 stable (20 bits), 2 lines, 6 program words; pad rf_words 4, 1 ~on, 6 words. Board: 2 threads, 2 slots, 4 ports.

Bench (interpreter, both checkers): (1) the reader against a behavioural 4021 pad (written in the bench): 4 polls read 0019, 0A81, 0FFF, 0000; (2) reader against the chip's pad, the host pushing states between polls: 0019, 0A81, 0A81 (pad keeps its last state), 0F00. Every poll: latch high 720 cycles (12 us), first clock fall 360 after the latch fall, 16 falls 720 apart, low 360; poll period 1 000 003 cycles (16.667 ms + 50 ns); every DATA change within 10 cycles of a clock rise or the latch fall. PASS (0 failures).

e2e (RTL, E2E_MAX_CYCLES=1100000, 2 polls): FAIL `host pop snes_host.pads #0: want 19, got 33` (bench 1) and `want 19, got 32` (bench 2). The pin traces match (70 and 82 pin changes; the first failure is the host pop); the values are the buttons shifted up a bit: 0x33 = (0x19 << 1) | 1. So the RTL reads each bit at the bit's first edge (the clock's rise, the first one at the latch fall: before the pad's change), one bit early, not at the fall. A wrong read point on our clock's receive for `clocked ~sample:Fall ~idle:high` (SPI mode 2's shape) in the compiler/port; both checkers pass it and the interpreter reads at the fall. (An earlier run, on the drive/hold latch and a 400 k cap, failed first on a 187-cycle-late first latch rise in bench 2; the final source does not show it.)

## Gaps

1. **A level pulse of an exact length costs a run cycle** (language; minor). `drive latch high; hold (us 12); drive latch low` gives 721 cycles: the second drive's run adds 1. Written instead as a 1-bit frame on a `period ~sample:(cycles 719) (us 12)` line, which is exact (the read at 719 makes the steps after start at 720, when the latch falls). Smallest fix: `pulse pin level t` (a drive held exactly t, the next run starting as it ends), or lang-ext's anchors (`hold ~from`). lang-ext closes it: yes (anchors), not needed here.
2. **The 60 Hz poll is 3 cycles long** (language; minor). A `stable` timer restarted by a store as the poll starts: +3 cycles a period (0.0003 %), not drifting. lang-ext closes it: yes, `send ~from:poll ~mark:poll ~at:(exactly (cycles 1_000_000)) latch_line [...]`. Not needed (the console's own frame rate is 60.1 Hz).

3. **The RTL reads a `clocked ~sample:Fall ~idle:high` receive one bit early** (compiler / port; a bug, not a language gap). See e2e: pins right, each value read at the bit's first edge instead of its sample edge (0x19 read as 0x33). Neither checker models the read point against the RTL. Smallest fix: in the lowering of our-clock receives, take the read at the sample edge for a line whose first phase is high (Fall, idle high), as for the Rise/idle-low case. lang-ext: no.

Classification: dsl-v4 as-is (the RTL bug aside); lang-ext not needed (anchors would make the period exact).

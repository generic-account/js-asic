# The barrel target in the protocol checker

What `JS_ASIC_TARGET=barrel[:SRAM words]` checks. The default (`engine`, or the
variable unset) is unchanged. Code: `dsl/src/barrel_model.ml` (the cost model;
it depends only on the IR) and `module Barrel` in `dsl/src/proto.ml`. Bound
test: `xcheck/` (against `compile/barrel*.ml`). Neg cases: `dsl/neg/neg.ml`,
the `barrel:` lines.

## Rules

- Machine: 8 threads and an 8-entry slot table, with the issue rule of
  `BARREL_VARIANT` (A, the default: the interlock; B: a scoreboard; C: B
  with forwarding; docs/barrel-rtl.md "Slots and hazards"). The checker has
  op counts, not ops, so it costs every op at the rule's worst separation
  (`Barrel_model.issue_gap`): A an op every max(4, ceil(8/k)) cycles at k
  slots (8 at 1 slot, 4 at 2 or more), B and C every 3 rounded up to the
  slots (8 at 1, 4 at 2 and 4 slots, 3 at 3 or 8). An upper bound of the
  rule for any code; B and C come out the same here. The compiler applies
  the rule op by op (`Barrel_model.separation`, `issue`). An op reaches its
  port 4 cycles after issue.
- tport, per pin: an item of 16 bits or fewer, plus one waiting behind it.
  An item written to an idle port starts at w+2. The next item is due
  2 cycles before its first bit, and can only be written once the item
  before it is current.
- A receive's word must be read before the next word is deposited, at
  s+(last+n)·P+sample+1. A read sees its data at s+last·P+sample+3.
- On a line we clock, a late item makes the clock pause instead of
  failing. A line clocked by the other side (or a fixed period) fails
  instead.
- Pulse symbols: each later segment must be at least one issue gap.
- Hunt (`~hunt`): tport has no hunt mode, so it is modelled as a software
  loop of 16-bit reads.
- Between transfers (the junction check, both sides; compiler
  `Barrel_time.junction`, checker `Barrel_model.late_junction`): a
  transfer y that follows a transfer x0 on the same port with no wait
  between (a `wait`, an `~else_` failure or a transaction's start breaks
  the chain; a `hold` does not) must get its first item to the port
  2 cycles before x0's last bit ends, plus the hold's least cycles. From
  x0's last op, every op of the path to y's first item is charged at the
  issue rule: the ops after x0 (the bookkeeping, a loop's branch back, a
  machine state's goto: all paths through branches and machine states,
  the longest from each x0), y's line setup and y's ops before its first
  item. Waits on the port on the way: a PCFG waits until x0's port is
  idle (x0's end), an item op (a DRV, or the next item) until x0's last
  item is current (pulses: the start of its last segment). A send whose
  first 16 bits are several items starts on an ADDT/AT delay
  (`fix_lead`); y's first item is then due at the AT. The check runs at
  each slot count; a late junction on a line we clock pauses the clock,
  elsewhere the slot count fails. An instance whose transfers fit alone
  but whose junctions fail at 8 slots is reported "slots > 8 (between
  transfers)"; its image still builds, with an image gap, at the slots
  its transfers need alone (`alone_a`).
  - The checker has the IR only, so it bounds the lowering's setup: per
    transfer 1 op, plus 5 if the port's configuration is not known on
    the path (a different line, a run-time timing, pulses, a line we
    clock, or a machine state entered from elsewhere: the configuration
    `known` is kept per path and per state as the compiler pins it), plus
    5 per run-time bit time; a setup that may configure waits for idle.
    A send ends in a held item (DRV, `Jtxr`) unless it is a receive. A
    soft (bit-subroutine) transfer's ops between subroutine calls are a
    `Work` event (the compiler's `Ev_ops`); before this both sides
    dropped them.
  - The ADDT/AT term: the checker charges the AT delay unless the first
    item is 16 bits and the lowering keeps it whole (`split_first`: an
    MSB-first value wider than 16 bits and not a multiple may go short
    word first) or packs a byte stream in twos (`packs_first`).
- Per process: the slots needed at the line's `~min` (top) speed, the
  smallest k in 1..8 at which every check passes.
  - A miss at 8 slots is a build error, and the error gives the slowest bit
    time that fits.
  - If the next item depends on bits just read and no slot count gets it out
    in time, that is the separate "decision too fast" error.
- Per chip:
  - Σ slots ≤ 8, threads ≤ 8, and ports (one per pin, clock pins included)
    ≤ 24.
  - Program words ≤ SRAM words (default 1024). Each process name counts once.
  - Per thread: watches ≤ 8, soft flags ≤ 8, and `~on` entries ≤ 4.
- The fb FIFO and drive-while-busy checks still apply. The engine-only
  checks are off under barrel: the engine latency `in_time`/`due` checks and
  the CRC-unit cycle checks.

## Bound against the compiler

On the real machine (tport, one port per pin, the selected variant:
`Barrel_model.real`, which the compiler's `Barrel_time` simulates too),
xcheck requires the checker's estimate to be at least the compiler's for all 49
instances: slots per transfer and per instance, program words, ports,
watches, soft flags and `~on` entries, and the same transfers with the same
receive splits. It passes on A, B and C. (Transfers: as the lowering's
`branch_arms`, a send after a branch continues the line only if every arm
that falls through leaves the same transfer open, and an `~else_` handler
starts afresh; without that cec, jtag and onewire had more compiler
transfers than checker ones.)

## Where the models disagree

1. Issue spacing. The compiler schedules each op by the rule from its
   facts; the checker costs each op at the worst separation. Both take a
   thread's k slots as evenly spaced, ceil(8/k) apart (exact for k = 1, 2,
   4, 8).
2. Port buffer. The compiler models a 32-bit FIFO, where a send starts at
   16 bits queued. tport holds one item of ≤16 bits plus one ahead, and a
   receive word of a new size has to be queued ahead.
3. Ports. The compiler counts one per line. tport needs one per pin, clock
   pins included.
4. Hunt. The compiler assumes a port hunt mode (PSTART mode 3); tport has
   none. This costs about 13 words a hunt, which is why sd_host is
   1160 words against the compiler's 932.
5. Our clock. The compiler has a clock block. On tport the clock is a port
   item, which costs one op per word.
6. Pulses. The compiler uses DRV@T/TSMP. tport uses segment items.
7. A run-time-length `put_word` is costed by the checker as n bits.

Status after the ISA/port revision (docs/studies/barrel-isa-ab.md §7):
- 2 to 6 are resolved on the compiler side:
  - 2: the compiler simulates the real item-plus-one-ahead port;
  - 3: one port per pin, plus a clock port only where the class has
    no co;
  - 4: tport has hs (a pattern hunt) on uio, lead and ui, and the
    compiler uses it where the class has it, otherwise a software hunt;
  - 5: co clocks a data port's own clock pin;
  - 6: segment items, or the line-code table on uio and lead.
- 1 belongs to the issue-rule job.
- 1 stays: the checker has op counts only.
- After the merge with the issue rule: xcheck bounds against `M.real`, 0
  broken on A, B and C. What it took:
  - the checker hunts in the port (mode hs) where the compiler does
    (`hw_hunt_ok`, rule for rule; every class that reads a pin has hs),
    else a software hunt: eth_rx's checker estimate goes from 2 slots
    to 1;
  - our clock: the data port drives it (co, every driving class), so no
    clock port item per word;
  - a pin read by RDP (`is`) counts as a port, as the compiler counts it
    (wiegand: 0 against 1);
  - usb: a compiler bug, not the checker: a send's start delay (ADDT,
    AT) did not cover the soft writer's flush (16 ops a 16-bit word) or
    the constant bits flushed after it, so the first item was late at 1
    slot.
  - The line-code table is placement-dependent (uio and lead only), and
    the checker works on the unplaced process: it costs pulses as segment
    items, which bounds the table's cost too.
  - The receive split was already in the checker (the `steps` special
    case), with the same splits as the compiler's.

## Slots with the junction check

`xcheck -table` (checker) and `jsc -target barrel-a` (compiler) per
variant; "before": the compiler without the junction check (round2 base).
xcheck: 0 broken on A, B and C. Most looping instances now miss at any
slot count, for reasons the slot count cannot fix (the lowering
can):
- a PCFG at each transfer's start inside the loop (pulse lines, lines
  with a run-time bit time, lines we clock: the lowering does not pin
  their configuration), which waits for the port to go idle, so the next
  item cannot be queued ahead (ws2812, dshot, sent, cec, onewire, uart
  tx, lin, modbus);
- a send's trailing DRV (the held level), which takes the item-ahead slot;
- a receive's restart each pass (PABORT, then a new RX item), so the next
  word is not armed while the last one is read (uart and uart_proxy rx,
  spi targets, i2s, hdlc, jtag, qspi);
- after a continuing transfer, an ADDT/AT delay before the next first
  item (i2s audio_tx).
usb_ls goes from 2 to >8 on A (3 on B/C) for another reason: the ops
between its bit-subroutine calls (CALL/RET/BREV; `Ev_ops`/`Work`) were
dropped before. The checker stays above the compiler where it counts
more setup ops than the lowering emits: eth_tx 2 against 1, dmx512's
receiver >8/3/3 against 2.

| board | instance | checker A/B/C | compiler A/B/C before | compiler A/B/C now |
|---|---|---|---|---|
| spi_pair | spi_target#1 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| spi_pair | spi_target#2 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| i2c_pair | i2c_node#1 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| i2c_pair | i2c_node#2 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| uart_proxy | receiver | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| uart_proxy | glitcher | 1/1/1 | 1/1/1 | 1/1/1 |
| probe_and_can | swd_host | 2/3/3 | >8/8/4 | >8/>8/>8 |
| probe_and_can | can_node | >8/>8/>8 | >8/3/3 | >8/>8/>8 |
| ethernet | eth_tx | 2/2/2 | 1/1/1 | 1/1/1 |
| ethernet | eth_rx | 1/1/1 | 1/1/1 | 1/1/1 |
| uart | transmitter | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| uart | receiver | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| biss | encoder_master | 2/3/3 | >8/>8/>8 | >8/>8/>8 |
| can_fd | can_fd_node | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| cec | cec_device | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dali | controller | 1/1/1 | 1/1/1 | 1/1/1 |
| dali | monitor | 1/1/1 | 1/1/1 | 1/1/1 |
| dmx512 | transmitter | 1/1/1 | 1/1/1 | 1/1/1 |
| dmx512 | receiver | >8/3/3 | 1/1/1 | 2/2/2 |
| dshot | esc_driver#1 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot | esc_driver#2 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot | esc_driver#3 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot | esc_driver#4 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot_bidir | esc_driver_bidir#1 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot_bidir | esc_driver_bidir#2 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot_bidir | esc_driver_bidir#3 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| dshot_bidir | esc_driver_bidir#4 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| hdlc | hdlc_transmitter | >8/>8/>8 | 2/2/2 | >8/>8/>8 |
| hdlc | hdlc_receiver | >8/>8/>8 | 2/2/2 | >8/>8/>8 |
| i2s_slave | audio_rx | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| i2s_slave | audio_tx | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| i2s_master | audio_clocks | 2/3/3 | 1/1/1 | >8/>8/>8 |
| i2s_master | audio_rx | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| i2s_master | audio_tx | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| ir_nec | ir_tx | 1/1/1 | 1/1/1 | 1/1/1 |
| ir_nec | ir_rx | 1/1/1 | 1/1/1 | 1/1/1 |
| jtag | jtag_host | 2/3/3 | 1/1/1 | >8/>8/>8 |
| lin | lin_node | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| mdio | mdio_controller | 2/3/3 | >8/>8/>8 | >8/>8/>8 |
| modbus | master | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| onewire | onewire_master | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| ps2 | keyboard_device | 2/3/3 | 1/1/1 | >8/>8/>8 |
| qspi | flash_reader | 2/3/3 | 1/1/1 | >8/>8/>8 |
| sd | sd_host | 2/3/3 | >8/>8/>8 | >8/>8/>8 |
| sent | sent_transmitter | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| usb_ls | usb_device | >8/3/3 | 2/2/2 | >8/3/3 |
| wiegand | wiegand_reader | 1/1/1 | 1/1/1 | 1/1/1 |
| ws2812 | strip#1 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |
| ws2812 | strip#2 | >8/>8/>8 | 1/1/1 | >8/>8/>8 |

The table below predates the junction check.

## Per board, A / B / C

`xcheck -table` (the checker, the real machine: tport, the variant's
issue rule) and `jsc -target barrel-a` (the compiler, the rule op by op on
its code, its 32-bit-FIFO machine), with `BARREL_VARIANT=A`, `B`, `C`.
Slots: the fewest for the line's top speed (>8: none; "our clock pauses":
the line runs below top speed at the most slots that help, A 2, B/C 3).
Spare: the tightest check's cycles to spare at those slots. Speed: the
slowest transfer, reached / asked. The checker costs every op at the
worst separation, so its B and C columns are the same; the compiler's
show the difference.

| board | instance | checker slots A/B/C | compiler slots A/B/C | tightest check A (spare) | spare B/C | verdict (A) | slowest transfer reached / asked, Mbit/s A; B; C |
|---|---|---|---|---|---|---|---|
| spi_pair | spi_target#1 | 1/1/1 | 1/1/1 | receive on miso/mosi (their clock, 10 cycles a bit): word 2 (8 bits) (54) | 57/57 | pass | 6/6; 6/6; 6/6 |
| spi_pair | spi_target#2 | 1/1/1 | 1/1/1 | receive on miso/mosi (their clock, 10 cycles a bit): word 2 (8 bits) (54) | 57/57 | pass | 6/6; 6/6; 6/6 |
| i2c_pair | i2c_node#1 | 1/1/1 | 1/1/1 | send on sda (our clock, 150 cycles a bit): word 4 (8 bits) (35) | 42/42 | pass | 0.4/0.4; 0.4/0.4; 0.4/0.4 |
| i2c_pair | i2c_node#2 | 1/1/1 | 1/1/1 | send on sda (our clock, 150 cycles a bit): word 4 (8 bits) (35) | 42/42 | pass | 0.4/0.4; 0.4/0.4; 0.4/0.4 |
| uart_proxy | receiver | 1/1/1 | 1/1/1 | - | -/- | pass | 3.75/3.75; 3.75/3.75; 3.75/3.75 |
| uart_proxy | glitcher | 1/1/1 | 1/1/1 | - | -/- | pass | -; -; - |
| probe_and_can | swd_host | 2/3/3 | >8/8/4 | send on swdio (our clock, 15 cycles a bit): word 9 (16 bits) (-45) | -34/-34 | pass (our clock pauses) | 0.612/4; 0.779/4; 0.779/4 |
| probe_and_can | can_node | >8/3/3 | >8/3/3 | receive on can_tx/can_rx (period, 120 cycles a bit): word 119 (1 bits) (-7) | 0/0 | FAIL: decision, 1689 words | 0.414/0.5; 0.5/0.5; 0.5/0.5 |
| ethernet | eth_tx | 1/1/1 | 1/1/1 | send on td/rd (period, 6 cycles a bit): word 1 (16 bits) (45) | 45/45 | pass | 10/10; 10/10; 10/10 |
| ethernet | eth_rx | 2/2/2 | 1/1/1 | receive on td/rd (period, 6 cycles a bit): read 8 (16 bits) before the next word (16 bits) (130) | 144/144 | pass | 10/10; 10/10; 10/10 |
| uart | transmitter | 1/1/1 | 1/1/1 | - | -/- | pass | 3.75/3.75; 3.75/3.75; 3.75/3.75 |
| uart | receiver | 1/1/1 | 1/1/1 | - | -/- | pass | 3.75/3.75; 3.75/3.75; 3.75/3.75 |
| biss | encoder_master | 2/3/3 | 1/1/1 | receive on slo (our clock, 12 cycles a bit): receive word 1 (16 bits, after 1-bit words): its RX item (-36) | -24/-24 | pass (our clock pauses) | 1.25/5; 1.67/5; 1.67/5 |
| can_fd | can_fd_node | 1/1/1 | 1/1/1 | receive on can_tx/can_rx (period, 480 cycles a bit): word 110 (1 bits) (75) | 84/84 | FAIL: 1623 words | 0.125/0.125; 0.125/0.125; 0.125/0.125 |
| cec | cec_device | 1/1/1 | 1/1/1 | send on cec (pulses, 144000 cycles a bit): a pulse symbol's later segment (53996) | 53997/53997 | pass | 0.000417/0.000417; 0.000417/0.000417; 0.000417/0.000417 |
| dali | controller | 1/1/1 | 1/1/1 | receive on dali_tx/dali_rx (period, 50000 cycles a bit): receive word 1 (8 bits, after 1-bit words): its RX item (49988) | 49991/49991 | pass | 0.0012/0.0012; 0.0012/0.0012; 0.0012/0.0012 |
| dali | monitor | 1/1/1 | 1/1/1 | receive on dali_tx/dali_rx (period, 50000 cycles a bit): read 0 (16 bits) before the next word (16 bits) (1587495) | 1587497/1587497 | pass | 0.0012/0.0012; 0.0012/0.0012; 0.0012/0.0012 |
| dmx512 | transmitter | 1/1/1 | 1/1/1 | send on dmx_tx/dmx_rx (period, 240 cycles a bit): word 1 (11 bits) (2637) | 2637/2637 | pass | 0.25/0.25; 0.25/0.25; 0.25/0.25 |
| dmx512 | receiver | 1/1/1 | 1/1/1 | - | -/- | pass | 0.25/0.25; 0.25/0.25; 0.25/0.25 |
| dshot | esc_driver#1 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot | esc_driver#2 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot | esc_driver#3 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot | esc_driver#4 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot_bidir | esc_driver_bidir#1 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot_bidir | esc_driver_bidir#2 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot_bidir | esc_driver_bidir#3 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| dshot_bidir | esc_driver_bidir#4 | 1/1/1 | 1/1/1 | send on esc (pulses, 100 cycles a bit): a pulse symbol's later segment (21) | 22/22 | pass | 0.6/0.6; 0.6/0.6; 0.6/0.6 |
| hdlc | hdlc_transmitter | 2/2/2 | 2/2/2 | send on txd (their clock, 30 cycles a bit): word 7 (8 bits) (27) | 27/27 | pass | 2/2; 2/2; 2/2 |
| hdlc | hdlc_receiver | 2/2/2 | 1/1/1 | receive on rxd (their clock, 30 cycles a bit): read 0 (1 bits) before the next word (1 bits) (20) | 27/27 | pass | 2/2; 2/2; 2/2 |
| i2s_slave | audio_rx | 1/1/1 | 1/1/1 | receive on sd_in (their clock, 20 cycles a bit): read 1 (8 bits) before the next word (8 bits) (238) | 257/257 | pass | 3/3; 3/3; 3/3 |
| i2s_slave | audio_tx | 1/1/1 | 1/1/1 | send on sd_out (their clock, 20 cycles a bit): word 1 (16 bits) (312) | 314/314 | pass | 3/3; 3/3; 3/3 |
| i2s_master | audio_clocks | 1/1/1 | 1/1/1 | send on ws_out (our clock, 20 cycles a bit): word 1 (16 bits) (17) | 17/17 | pass | 3/3; 3/3; 3/3 |
| i2s_master | audio_rx | 1/1/1 | 1/1/1 | receive on sd_in (their clock, 20 cycles a bit): read 1 (8 bits) before the next word (8 bits) (238) | 257/257 | pass | 3/3; 3/3; 3/3 |
| i2s_master | audio_tx | 1/1/1 | 1/1/1 | send on sd_out (their clock, 20 cycles a bit): word 1 (16 bits) (312) | 314/314 | pass | 3/3; 3/3; 3/3 |
| ir_nec | ir_tx | 1/1/1 | 1/1/1 | send on ir_out (period, 526 cycles a bit): word 100 (16 bits) (1575) | 1575/1575 | pass | 0.114/0.114; 0.114/0.114; 0.114/0.114 |
| ir_nec | ir_rx | 1/1/1 | 1/1/1 | receive on ir_in (pulses, 67500 cycles a bit): read 0 (1 bits) before the next word (1 bits) (118104) | 118110/118110 | pass | 0.000889/0.000889; 0.000889/0.000889; 0.000889/0.000889 |
| jtag | jtag_host | 2/3/3 | 1/1/1 | send on tms (our clock, 8 cycles a bit): word 1 (1 bits) (5) | 5/5 | pass (our clock pauses) | 1.15/7.5; 1.54/7.5; 1.54/7.5 |
| lin | lin_node | 1/1/1 | 1/1/1 | send on lin_tx/lin_rx (period, 2500 cycles a bit): word 2 (10 bits) (24997) | 24997/24997 | FAIL: 2515 words | 0.024/0.024; 0.024/0.024; 0.024/0.024 |
| mdio | mdio_controller | 2/3/3 | >8/>8/8 | send on mdio (our clock, 24 cycles a bit): word 8 (16 bits) (-17) | -12/-12 | pass (our clock pauses) | 1.05/2.5; 1.28/2.5; 1.28/2.5 |
| modbus | master | 1/1/1 | 1/1/1 | send on tx/rx (period, 200 cycles a bit): word 1 (11 bits) (2197) | 2197/2197 | pass | 0.3/0.3; 0.3/0.3; 0.3/0.3 |
| onewire | onewire_master | 1/1/1 | 1/1/1 | send on dq (pulses, 510 cycles a bit): a pulse symbol's later segment (146) | 147/147 | pass | 0.118/0.118; 0.118/0.118; 0.118/0.118 |
| ps2 | keyboard_device | 1/1/1 | 1/1/1 | receive on data (our clock, 4800 cycles a bit): word 3 (1 bits) (2371) | 2376/2376 | pass | 0.0125/0.0125; 0.0125/0.0125; 0.0125/0.0125 |
| qspi | flash_reader | 2/3/3 | 1/1/1 | send on io0/io1 (our clock, 8 cycles a bit): word 6 (1 bits) (-28) | -19/-19 | pass (our clock pauses) | 1.88/7.5; 2.5/7.5; 2.5/7.5 |
| sd | sd_host | 2/3/3 | 1/1/1 | receive on cmd (our clock, 16 cycles a bit): receive word 10 (6 bits, after 1-bit words): its RX item (-59) | -43/-43 | FAIL: 1160 words | 1.22/3.75; 1.58/3.75; 1.58/3.75 |
| sent | sent_transmitter | 2/2/2 | 1/1/1 | send on sent_tx (period, 180 cycles a bit): word 58 (12 bits) (105) | 168/168 | pass | 0.333/0.333; 0.333/0.333; 0.333/0.333 |
| usb_ls | usb_device | 2/2/2 | 2/2/2 | receive on dm (period, 40 cycles a bit): read 8 (1 bits) before the next word (1 bits) (34) | 44/44 | FAIL: 2160 words | 1.5/1.5; 1.5/1.5; 1.5/1.5 |
| wiegand | wiegand_reader | 1/1/1 | 1/1/1 | - | -/- | pass | -; -; - |
| ws2812 | strip#1 | 1/1/1 | 1/1/1 | send on dout (pulses, 75 cycles a bit): a pulse symbol's later segment (23) | 24/24 | pass | 0.8/0.8; 0.8/0.8; 0.8/0.8 |
| ws2812 | strip#2 | 1/1/1 | 1/1/1 | send on dout (pulses, 75 cycles a bit): a pulse symbol's later segment (23) | 24/24 | pass | 0.8/0.8; 0.8/0.8; 0.8/0.8 |

instances (of 49) at the protocol's top speed within 8 slots, checker: A 42, B 43, C 43
instances the compiler fits in <= 8 slots at top speed: A 46, B 48, C 49
compiler: sum of slots over fitting instances, A: 48
compiler: sum of slots over fitting instances, B: 59
compiler: sum of slots over fitting instances, C: 63

FAIL rows fail on program words (> 1024), not on time; can_node also on a
decision too fast under A.

# The barrel target in the protocol checker

What `JS_ASIC_TARGET=barrel[:SRAM words]` checks. The default (`engine`, or the
variable unset) is unchanged. Code: `dsl/src/barrel_model.ml` (the cost model;
it depends only on the IR) and `module Barrel` in `dsl/src/proto.ml`. Bound
test: `xcheck/` (against `compile/barrel*.ml`). Neg cases: `dsl/neg/neg.ml`,
the `barrel:` lines.

## Rules

- Machine: 8 threads and an 8-entry slot table. A thread with k slots issues
  every max(4, ceil(8/k)) cycles: the interlock makes it 8 cycles at 1 slot
  and 4 at 2 or more. An op reaches its port 4 cycles after issue.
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

On the compiler's own machine (32-bit FIFOs, no interlock), xcheck requires
the checker's estimate to be at least the compiler's for all 49 instances:
slots per transfer and per instance, program words, ports, watches, soft
flags and `~on` entries. It passes today.

## Where the models disagree

1. Interlock. The compiler uses gap = ceil(8/k). The RTL can't issue faster
   than every 4 cycles, so the compiler's counts above 2 slots can't be
   reached (can_node 3, mdio 8).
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

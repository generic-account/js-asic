# Protocol description DSL, v13

An OCaml library (with a 40-line ppx) for describing wire protocols. Each
description is built into an IR (`src/ir.ml`). The IR then feeds two
backends: a Hardcaml reference circuit, and microcode for the chip's
protocol engines. Neither backend exists yet.

- `src/proto.mli`: the whole language. Start here.
- `src/chip.ml`: the engine classes and their limits (plain data, also for `hw/`).
- `examples/`: UART, I2C (controller and target), an SPI target, a CAN node
  with fault confinement, an SWD host, 10BASE-T Ethernet, a glitch
  generator, and `boards.ml`, the programs that place them on the chip.
- `neg/neg.ml`: mistakes that are rejected at build time, with their messages.

```sh
eval $(opam env --switch=js-asic --set-switch)
dune test --root .   # builds every program, prints summaries and the negative cases
```

## The chip it targets

- A Tiny Tapeout ASIC (IHP 130 nm, about 1.2 mm², 60 MHz) with pins
  `ui[0..7]` (input), `uo[0..7]` (output) and `uio[0..7]` (bidirectional),
  driven by a host microcontroller.
- It has a few **engines**. Each is a sequencer running microcode
  from SRAM, with a shifter, a CRC/LFSR unit, timers, a 16-bit ALU, a line
  coder and FIFOs. There is no CPU. Engines come in classes of different
  sizes (`src/chip.ml`, the one source of their limits); a program builds
  for a chip of 2 `std` engines unless it gives `chip ~engines`.
- A process runs on one engine. Timing is exact: every step has a stated
  cost in cycles (about one per operation per 16 bits, what a microcode
  engine with a 16-bit ALU takes), the checker counts them, and both
  backends keep to them. Whole transactions run on-chip: the host only loads programs, sets params and
  moves FIFO data.
- Engines can share a pin: open-drain drivers as a wired AND, push-pull
  ones (on a uio pin) as one enabled driver at a time. An output pin can
  copy another pin, and an engine driving it overrides the copy.

## Decisions the owner has made

- **Declarations:** declare with `let%kind`, then use; widths are written
  `bits n`; no string names.
- **Expressions:** Hardcaml's own `Comb` (via `Comb.Make`), keeping
  Hardcaml's meaning. Timed steps deliberately avoid Hardcaml's `Always`
  names. Rule: same name ⇒ same semantics.
- **`let%process`:** one engine, running concurrently. A
  **`let%transaction`** is a host-callable entry point, and one runs at a
  time per process.
- **Pin sharing:** follows the kind the processes declare for the pin
  (open-drain: wired AND; push-pull: the enabled driver, uio only, a bus
  conflict sets a host flag); mixing kinds is a build error. A program can
  `copy` one pin onto another (`chip ~copies:[ copy (uo 0) ~from:(ui 0) ]`).
- **Frame items, by what the reader does:** `field x` is data (stored into
  a var; a param or expression there is a build error, so match with
  `branch` after receiving); `expect c ~else_:[..]` is a fixed value the
  reader checks; `reserved c` is a fixed value the reader ignores.
- **`~else_`:** one label, always taking a list of steps, and one rule:
  an item's `~else_` runs only on the side that reads it; the transfer
  ends at that bit, and the steps must end in `fail` or `goto`.
  No defaults on `send` / `receive`, and no `check`: write `branch bad [ .. ]`.
- **Control flow:** `machine start ~on:[ (cond, State) ] (function State ->
  [ ..; goto Next ] | ..)` over an ordinary OCaml variant. `goto` is the
  only loop; `~on` jumps from any state at any bit (I2C START/STOP, SPI
  chip select).
- **Errors:** `fail Err` ends the transaction and reports `Err` to the
  host. To recover instead, `goto` a state (there is no `catch`). Errors
  and states are constant constructors; the IR holds their index.
- **Starting:** `receive` starts now (write `wait (falls rx)` before it);
  Ethernet uses `receive ~hunt:pattern`.
- **CRC and parity:** outcomes are values (`~ok:var`, stored by the side
  that reads it), checked explicitly, because CAN signals a CRC error only
  after the ACK delimiter. Parity is a 1-bit `crc`.
- **One frame description serves both `send` and `receive`;** parts that
  differ by side are function arguments.
- **Arbitration** (CAN, I2C addresses) is the `arbitration ~won:var` item: the loser
  reads the rest of the frame as a receiver, so such a frame must also be
  a valid received frame (a sent `stream` names with `~into` the to-host
  FIFO the loser pushes to).
- **Grouping:** `seq [..]` names a group of items or steps.

## Goals

Minimal and regular. A small vocabulary that composes, few special cases,
no repetition, and as much checking as practical. Errors should come from
OCaml's types where that's cheap, and from the build otherwise. The owner
is new to OCaml: the code should read like a spec.

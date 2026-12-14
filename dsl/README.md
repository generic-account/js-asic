# Protocol description DSL, v4

An OCaml library (with a 40-line ppx) for describing wire protocols. Each
description is built into an IR (`src/ir.ml`). The IR then feeds two
backends: a Hardcaml reference circuit, and microcode for the chip's
protocol engines. Neither backend exists yet.

- `src/proto.mli`: the whole language. Start here.
- `examples/`: UART, I2C (controller and target), SPI target, a CAN node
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
- It has a few identical **engines**. Each is a sequencer running microcode
  from SRAM, with a shifter, a CRC/LFSR unit, timers, a 16-bit ALU, a line
  coder and FIFOs. There is no CPU.
- A process runs on one engine. Timing is deterministic, and whole
  transactions run on-chip: the host only loads programs, sets params and
  moves FIFO data.
- Each drivable pin combines up to 4 signals through small lookup tables
  (value, enable, conflict), so engines can share a pin.

## Decisions the owner has made

- **Declarations:** declare with `let%kind`, then use; widths are written
  `bits n`; no string names.
- **Expressions:** Hardcaml's own `Comb` (via `Comb.Make`), keeping
  Hardcaml's meaning. Timed steps deliberately avoid Hardcaml's `Always`
  names. Rule: same name ⇒ same semantics.
- **`let%process`:** one engine, running concurrently. A
  **`let%transaction`** is a host-callable entry point, and one runs at a
  time per process.
- **Pin sharing:** decided at the program level (`~share`); open-drain pins
  default to wired-AND. Two drivers without a `~share` is a build error.
- **Receiving:** in a received frame, `field x` *stores* into a var. Only
  constants are *checked*. A param or expression there is a build error:
  match explicitly with `branch` after receiving.
- **`~else_`:** one label, always taking a list of steps; an error is the
  step `fail Err`.
- **Default for failed constant checks:** a failed constant check runs the
  field's own `~else_`, or otherwise the `~else_` of the `receive`.
- **Errors:** `catch [steps] ~on_error:(function ...)` around any group of
  steps. An uncaught `fail` ends the transaction and reports to the host.
- **CRC and parity:** outcomes are values (`~ok:var`), checked explicitly,
  because CAN signals a CRC error only after the ACK delimiter.
- **One frame description serves both `send` and `receive`.**

## Goals

Minimal and regular. A small vocabulary that composes, few special cases,
no repetition, and as much checking as practical. Errors should come from
OCaml's types where that's cheap, and from the build otherwise. The owner
is new to OCaml: the code should read like a spec.

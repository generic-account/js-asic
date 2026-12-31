# Protocol description DSL, v13

An OCaml library (with a 40-line ppx) for describing wire protocols. Each
description is built into an IR (`src/ir.ml`). The IR then feeds the
reference interpreter (`interp/`) and the barrel compiler (`compile/`).

- `src/proto.mli`: the whole language. Start here.
- `src/limits.ml`: the language's fixed limits (the same for every target).
- `src/barrel_model.ml`: the barrel target's cost model (`Proto.target := Barrel _`).
- `examples/`: UART, I2C (controller and target), an SPI target, a CAN node
  with fault confinement, an SWD host, 10BASE-T Ethernet, a glitch
  generator, and `boards.ml`, the programs that place them on the chip.
- `neg/neg.ml`: mistakes that are rejected at build time, with their messages.

```sh
eval $(opam env --switch=js-asic --set-switch)
dune test --root .   # builds every program, prints summaries and the negative cases
```

## Adding a protocol on the core (W10a: a protocol is its program)

The core (`core/`, docs/arch.md) is where protocols are written now; the
old DSL above goes at W10c. A protocol is its program and one registry
line, nothing else:

1. **The program**: `core/boards/<protocol>.ml`, a `Lib.proc` per role
   (`Jscore.Core.process`). Its pins, with their directions (`` `In ``,
   `` `Out ``, `` `Od ``, `` `Io ``), are the board's: no pin list anywhere
   else. Params are `Lib.param`, results `Lib.result` (the host's
   interface: the e2e writes and reads these names; a `Lib.var` is the
   program's own, so a reg the host reads is a `result`), channels
   `Lib.chan` (16-bit words). A lane group (a coder's `lanes`) is placed
   at uio 0..3. Put a param's range in the program
   (`Lib.require r ~lo ~hi code`): the schedule check, cc and the
   generated e2e bench all read it.
2. **The registry line**: `core/boards/registry.ml`, in `all`:
   `plain "<protocol>" [ M.role1; M.role2 ]` (or `progs` with a Clock_in
   clock pin's shortest period, `[ ("sck", 10) ]`, the one hint no program
   can state). The registry name is `<protocol>.<process name>`.

That enrols every program, with no further edit, in:
- **corec** and **certify** (`make certify`): each program alone, as a
  board (`Registry.solo`), compiled with its certificate;
- **the e2e grid** (`tools/rev/e2e.sh`, `e2e/gen.ml`): the cell
  `gen:<registry name>` runs the program on the RTL against the core
  interpreter, its peer the same protocol's program whose pins
  complement it (by pin name; a bus node pairs with itself; a peer on a
  clock the program drives is closed loop), its params random in their
  `require` ranges, its channels filled with random words, each
  transaction started in turn, the peer's line jittered (seeded,
  `E2E_SEED`). Run one: `e2e_run.exe gen:<registry name>`.

**Boards of several programs** (a pair on one chip): `Registry.multi`,
`board "<name>" [ "<p>.<a>"; "<p>.<b>" ] ~ties:[ [ (inst, pin); (inst, pin) ] ]`.
Placement is `Jscore.Board.place` (each pin on the next free chip pin of
its direction's bank); a tie joins instance pins outside the chip (a bus,
a shared clock). Instances are named by their process (`name#2` for a
second copy).

**A specific scenario** (an error case the generated bench does not
reach): a kept scenario, `e2e/scenarios/<test>.scn` (data: the format is
at the top of `e2e/play.ml`), with a device model in
`e2e/peers/peers.ml` only where the library has no program for the other
side (a flash, a card, a TAP). Today's 124 were recorded from the old
benches (W10a: each chip's pin levels and host calls, replayed bit for
bit; a closed net's peer or twin named): `e2e_run.exe e2e/scenarios/<test>.scn`.

## The chip it targets

- A Tiny Tapeout ASIC (IHP 130 nm, about 1.2 mm², 60 MHz) with pins
  `ui[0..7]` (input), `uo[0..7]` (output) and `uio[0..7]` (bidirectional),
  driven by a host microcontroller.
- It runs each placed process as an **engine**: on the barrel chip
  (docs/barrel-rtl.md), a thread of an 8-thread barrel with timed ports.
  There is no CPU. Without a target (the default) a build checks the
  language's rules only; the barrel target (`Proto.target`, set before
  any declaration: tools/rev/check.sh) adds the barrel chip's
  resource and deadline checks (proto.mli: Targets).
- A process runs on one engine. Timing is exact: every step has a stated
  cost in cycles (about one per operation per 16 bits), the checker
  counts them, and the interpreter keeps to them. Whole transactions run on-chip: the host only loads programs, sets params and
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

# Protocol description: the core

Protocols are OCaml programs in the core language (`core/core.ml`,
docs/arch.md): ports with coders, timed waits, frames of words and
segments, host params, results and channels. One executable definition:
the reference interpreter (`core/core_interp.ml`) runs it, the core
compiler (`compile/core/`, corec) builds the barrel chip's image from it,
and the e2e compares the two. `trace/` is the trace format and its
comparator.

```sh
eval $(opam env --switch=js-asic --set-switch)
dune build && dune test
```

## Adding a protocol (a protocol is its program)

A protocol is its program and one registry line, nothing else:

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
side (a flash, a card, a TAP). They were recorded from the old DSL's
benches (each chip's pin levels and host calls, replayed bit for bit;
a closed net's peer or twin named; docs/old-dsl-removal.md): `e2e_run.exe e2e/scenarios/<test>.scn`.

## The chip it targets

- A Tiny Tapeout ASIC (IHP 130 nm, 8x4 tiles, 60 MHz) with pins
  `ui[0..7]` (input), `uo[0..7]` (output) and `uio[0..7]` (bidirectional),
  driven by a host microcontroller.
- It runs each placed process as a thread of an 8-thread barrel with
  timed ports (docs/barrel-rtl.md). There is no CPU. Whole transactions
  run on-chip: the host only loads images, sets params and moves FIFO
  data. corec checks each program against the chip's resources and
  deadlines (the schedule check) and certifies it (docs/verification.md).
- Processes can share a pin: open-drain drivers as a wired AND, push-pull
  ones (on a uio pin) as one enabled driver at a time.

## Goals

Minimal and regular. A small vocabulary that composes, few special cases,
no repetition, and as much checking as practical. Errors should come from
OCaml's types where that's cheap, and from the build otherwise. The owner
is new to OCaml: the code should read like a spec.

(* bchip's reset in Cyclesim (docs/reviews/chip.md finding 1).

   On silicon (and in an event simulator) bchip's reset is rst_n through
   a two-flop synchroniser with asynchronous assert (bchip.ml: [reset]),
   the asynchronous reset of every flop and latch. Hardcaml's Cyclesim
   does not simulate an asynchronous reset signal at all: a register's
   reset is applied only by [Cyclesim.reset] (tools/chipcheck/rst shows a
   counter running through a held rst_n). So a test that only drives
   rst_n never resets the chip.

   [cycle] is one clock cycle of the chip with the pad rst_n as the
   silicon sees it:
   - rst_n low: every register is at its reset value at once
     (asynchronous assert) and through the edge;
   - the two edges after rst_n goes high still hold every register (the
     synchroniser's flops fill; [reset] falls after the second), the
     third is the first free edge.
   Every flop of bchip has the reset net as its reset and nothing else
   reads it (tools/chipcheck/cdc.py: one reset source), so resetting all
   registers is exact. The SRAMs keep their contents, as on silicon.
   (The synchroniser's own registers are reset too, so the [reset] node
   reads 1 in Cyclesim afterwards; nothing in the sim build uses it.) *)
open! Base
open Hardcaml

(* edges still held after the release *)
let release_edges = 2

type t = { mutable held : int }

let create () = { held = 0 }

(* in reset in this cycle (rst_n low, or a held edge after it) *)
let in_reset t ~rst_n = (not rst_n) || t.held > 0

let cycle ?(before_edge = fun () -> ()) t sim ~rst_n =
  if not rst_n then (
    Cyclesim.reset sim;
    t.held <- release_edges);
  Cyclesim.cycle_check sim;
  Cyclesim.cycle_before_clock_edge sim;
  before_edge ();
  Cyclesim.cycle_at_clock_edge sim;
  Cyclesim.cycle_after_clock_edge sim;
  if not rst_n
  then Cyclesim.reset sim
  else if t.held > 0
  then (
    Cyclesim.reset sim;
    t.held <- t.held - 1)
;;

(* the free cycles the tests run after a reset before their cycle 0: 6,
   so the slot counter stands where it did when the tests' reset was not
   simulated (6 free cycles then), and cycle-exact expectations keep their
   slot phase *)
let free_after = 6

(* A reset pulse as a host or board gives it, with rst_n the chip's input:
   [before] cycles high (at power-up: Cyclesim's zero state, which is every
   register's reset value), [low] cycles low, then high for the held edges
   and [after] free cycles. [during ()] runs after every cycle in reset
   (low or held): the test's check of the reset state. *)
let pulse ?(before = 1) ?(low = 2) ?(after = free_after) ?(during = fun () -> ()) t sim (rst_n : Bits.t ref) =
  let step v =
    rst_n := if v then Bits.vdd else Bits.gnd;
    let r = in_reset t ~rst_n:v in
    cycle t sim ~rst_n:v;
    if r then during ()
  in
  for _ = 1 to before do step true done;
  for _ = 1 to low do step false done;
  for _ = 1 to release_edges + after do step true done
;;

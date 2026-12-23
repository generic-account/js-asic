(* Storage for words written now and then (the config tables, the RF).
   A [bank] is one write-data source; a [word] of it takes [f data] at the
   clock edge after a cycle with its enable high, and holds otherwise: an
   enabled flop, in every kind. The kinds differ in cells only:

   Flops    an enabled flop per bit (Yosys: dfrbpq + a mux2 hold).
   Gated    a plain flop per bit, clocked by one sg13g2_lgcp_1 per enable.
   Latches  an sg13g2_dlhrq_1 per bit (RESET_B tied high), opened by one
            sg13g2_lgcp_1 per enable; the bank's data is flopped first (one
            flop per data bit, shared by every word).

   Write protocol (Gated, Latches): lgcp's latch holds GATE while CLK is
   high, so GCLK = CLK & GATE(t) is one clean high phase from edge t+1, and
   GATE needs a flop's setup / hold at the rising edge (STA: the cell's
   clock-gating check) but no glitch-freedom. A latch's D is f of the data
   flops, which load at that same edge t+1 and next change at edge t+2: D
   settles while the latch is open and is stable around its closing (the
   falling edge): setup T/2 - (clk->q + f), hold T/2. Readers see the value
   from edge t+1 + clk->q + D->Q, as from a flop.

   Only Flops simulates (Cyclesim has no instantiations, latches or gated
   clocks): tests and proofs build Flops, the behavioural model of all
   three. *)
open! Base
open Hardcaml
open Signal

type kind =
  | Flops
  | Gated
  | Latches

let kind_of_string = function
  | "flops" -> Flops
  | "gated" -> Gated
  | "latches" -> Latches
  | s -> Isa.err "Storage: kind %s (flops, gated, latches)" s

type bank =
  { kind : kind
  ; clock : Signal.t
  ; data : Signal.t (* as the words see it *)
  ; mutable gates : (Signal.t * Signal.t) list (* enable, its GCLK *)
  }

let bank ?(kind = Flops) ~clock data =
  let data = match kind with Latches -> reg (Reg_spec.create ~clock ()) data | Flops | Gated -> data in
  { kind; clock; data; gates = [] }

let cell name inputs out = Map.find_exn (Instantiation.create () ~name ~inputs ~outputs:[ out, 1 ]) out

(* one clock gate per enable signal *)
let gclk b enable =
  match List.Assoc.find b.gates enable ~equal:phys_equal with
  | Some g -> g
  | None ->
    let g = cell "sg13g2_lgcp_1" [ "CLK", b.clock; "GATE", enable ] "GCLK" in
    b.gates <- (enable, g) :: b.gates;
    g

let word b ~enable f =
  let d = f b.data in
  match b.kind with
  | Flops -> reg (Reg_spec.create ~clock:b.clock ()) ~enable d
  | Gated -> reg (Reg_spec.create ~clock:(gclk b enable) ()) d
  | Latches ->
    let g = gclk b enable in
    concat_lsb (List.map (bits_lsb d) ~f:(fun d -> cell "sg13g2_dlhrq_1" [ "D", d; "GATE", g; "RESET_B", vdd ] "Q"))

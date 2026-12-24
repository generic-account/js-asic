(* lang-ext (timing): its build errors, each with a near-identical case that builds. *)
open Protodsl.Proto
open Neg_util

let%pin t_rx = input
let%pin t_tx = output
let%pin t_q = output
let%pin t_e = min_gap (cycles 40) input
let%pin t_sck = output
let%var t_v = bits 8 and t_ok = bits 1 and t_two = bits 2
let%anchor t_a = anchor
let%anchor t_b = anchor

let uart = line ~tx:t_tx ~rx:t_rx ~bit_order:Lsb_first (Timing.period (cycles 20))
let raw = line ~tx:t_tx ~rx:t_rx (Timing.period (cycles 20))
let spi = line ~tx:t_tx ~rx:t_rx (Timing.clocked ~sample:Rise t_sck ~t_low:(cycles 6) ~t_high:(cycles 6))
let ch = chars ~stop:1 ~ok:t_ok [ field t_v ]
let incr8 = t_v := t_v +: of_int ~width:8 1
let run k = List.init k (fun _ -> incr8)

let cases () =
  (* a run alone past the anchored step's time *)
  expect_error "hold ~from: the run is longer" (fun () ->
      proc "hf" ([ hold ~mark:t_a (cycles 1) ] @ run 10 @ [ hold ~from:t_a (cycles 5); drive t_q high ]));
  builds "hold ~from: room for the run" (fun () ->
      proc "hf" ([ hold ~mark:t_a (cycles 1) ] @ run 10 @ [ hold ~from:t_a (cycles 60); drive t_q high ]));
  expect_error "wait ~from: the run is longer" (fun () ->
      proc "wf" ([ hold ~mark:t_a (cycles 1) ] @ run 10 @ [ wait ~from:t_a ~timeout:(cycles 5) (is t_rx high) ]));
  builds "wait ~from: room for the run" (fun () ->
      proc "wf" ([ hold ~mark:t_a (cycles 1) ] @ run 10 @ [ wait ~from:t_a ~timeout:(cycles 60) (is t_rx high) ]));
  expect_error "send ~at: the run passes hi" (fun () ->
      proc "sa" ([ hold (cycles 1) ] @ run 10 @ [ send ~at:(window (cycles 0) (cycles 4)) uart [ ch ] ]));
  builds "send ~at: hi past the run" (fun () ->
      proc "sa" ([ hold (cycles 1) ] @ run 10 @ [ send ~at:(window (cycles 0) (cycles 100)) uart [ ch ] ]));
  (* ~from *)
  expect_error "send ~from without ~at" (fun () -> proc "sf" [ hold ~mark:t_a (cycles 1); send ~from:t_a uart [ ch ] ]);
  builds "send ~from with ~at" (fun () ->
      proc "sf" [ hold ~mark:t_a (cycles 1); send ~from:t_a ~at:(exactly (cycles 50)) uart [ ch ] ]);
  expect_error "~from: never marked" (fun () -> proc "nm" [ hold (cycles 1); hold ~from:t_b (cycles 50) ]);
  builds "~from: marked before" (fun () -> proc "nm" [ hold ~mark:t_b (cycles 1); hold ~from:t_b (cycles 50) ]);
  expect_error "~from: marked on one branch only" (fun () ->
      proc "mb" [ branch t_ok [ hold ~mark:t_a (cycles 1) ] ~else_:[ hold (cycles 1) ]; hold ~from:t_a (cycles 50) ]);
  builds "~from: marked on both branches" (fun () ->
      proc "mb" [ branch t_ok [ hold ~mark:t_a (cycles 1) ] ~else_:[ hold ~mark:t_a (cycles 2) ]; hold ~from:t_a (cycles 50) ]);
  expect_error "~from: marked after" (fun () -> proc "ma" [ hold (cycles 1); hold ~from:t_a (cycles 50); hold ~mark:t_a (cycles 1) ]);
  builds "~from: a slot loop (marked before the loop)" (fun () ->
      proc "sl"
        [ hold ~mark:t_a (cycles 1);
          forever [ send ~from:t_a ~mark:t_a ~at:(exactly (cycles 300)) uart [ ch ]; hold (cycles 1) ] ]);
  expect_error "~mark:previous" (fun () -> proc "mp" [ hold ~mark:previous (cycles 1) ]);
  builds "~from:previous" (fun () -> proc "mp" [ hold (cycles 1); hold ~from:previous (cycles 5) ]);
  expect_error "hold ~from: a run-time time" (fun () ->
      proc "rt" [ hold ~mark:t_a (cycles 1); hold ~from:t_a (cycles_of ~min:(cycles 40) t_v) ]);
  builds "hold: a run-time time" (fun () -> proc "rt" [ hold ~mark:t_a (cycles 1); hold (cycles_of ~min:(cycles 40) t_v) ]);
  expect_error "wait ~from without ~timeout" (fun () -> proc "wt" [ hold ~mark:t_a (cycles 1); wait ~from:t_a (is t_rx high) ]);
  builds "wait ~from with ~timeout" (fun () ->
      proc "wt" [ hold ~mark:t_a (cycles 1); wait ~from:t_a ~timeout:(cycles 50) (is t_rx high) ]);
  (* windows *)
  expect_error "window: hi before lo" (fun () -> proc "wl" [ hold (cycles 1); send ~at:(window (cycles 50) (cycles 40)) uart [ ch ] ]);
  builds "window: lo = hi" (fun () -> proc "wl" [ hold (cycles 1); send ~at:(window (cycles 50) (cycles 50)) uart [ ch ] ]);
  expect_error "window: a run-time end" (fun () ->
      proc "wr" [ hold (cycles 1); send ~at:(window (cycles 50) (cycles_of ~min:(cycles 60) t_v)) uart [ ch ] ]);
  expect_error "~at: continues a grid" (fun () -> proc "cg" [ send uart [ ch ]; incr8; send ~at:(exactly (cycles 50)) uart [ ch ] ]);
  builds "~at: fresh after a hold" (fun () ->
      proc "cg" [ send uart [ ch ]; incr8; hold (cycles 1); send ~at:(exactly (cycles 50)) uart [ ch ] ]);
  expect_error "receive ~at, theirs: no ~else_" (fun () ->
      proc "rt" [ hold (cycles 1); receive ~at:(window (cycles 10) (cycles 50)) uart [ ch ] ]);
  builds "receive ~at, theirs: ~else_" (fun () ->
      proc "rt" [ hold (cycles 1); receive ~at:(window (cycles 10) (cycles 50)) ~else_:[ drive t_q high ] uart [ ch ] ]);
  expect_error "receive ~at, ours: an ~else_" (fun () ->
      proc "ro" [ hold (cycles 1); receive ~at:(window (cycles 10) (cycles 50)) ~else_:[ drive t_q high ] raw [ field t_v ] ]);
  builds "receive ~at, ours: no ~else_" (fun () ->
      proc "ro" [ hold (cycles 1); receive ~at:(window (cycles 10) (cycles 50)) raw [ field t_v ] ]);
  (* ~on_edge *)
  expect_error "~on_edge: chars" (fun () -> proc "oc" [ receive ~on_edge:(falls t_rx) uart [ ch ] ]);
  builds "~on_edge: a raw frame" (fun () -> proc "oc" [ receive ~on_edge:(falls t_rx) raw [ field t_v ] ]);
  expect_error "~on_edge: a clocked line" (fun () -> proc "ok" [ receive ~on_edge:(falls t_rx) spi [ field t_v ] ]);
  expect_error "~on_edge: with ~hunt" (fun () ->
      proc "oh" [ receive ~on_edge:(falls t_rx) ~hunt:(of_int ~width:4 0xA) raw [ field t_v ] ]);
  expect_error "~on_edge: 2 bits" (fun () -> proc "o2" [ receive ~on_edge:t_two raw [ field t_v ] ]);
  expect_error "~on_edge: continues a grid" (fun () ->
      proc "og" [ receive raw [ field t_v ]; incr8; receive ~on_edge:(falls t_rx) raw [ field t_v ] ]);
  builds "~on_edge: fresh after a hold" (fun () ->
      proc "og" [ receive raw [ field t_v ]; incr8; hold (cycles 1); receive ~on_edge:(falls t_rx) raw [ field t_v ] ]);
  (* min_gap (rule 3): back at the wait within the gap *)
  expect_error "min_gap: the loop is longer" (fun () -> proc "mg" [ forever ([ wait (falls t_e) ] @ run 30) ]);
  builds "min_gap: the loop fits" (fun () -> proc "mg" [ forever [ wait (falls t_e); incr8 ] ]);
  builds "no min_gap: any loop" (fun () -> proc "mg" [ forever ([ wait (falls t_rx) ] @ run 30) ])

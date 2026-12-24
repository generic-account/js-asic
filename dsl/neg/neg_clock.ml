(* lang-ext (clock): its build errors, each with a near-identical case that builds. *)
open Protodsl.Proto
open Neg_util

let%pin c_clk = output and c_od = open_drain and c_out = output and c_in = input and c_io = inout and c_de = output
let%param c_p = bits 8

let ours ?(sample = Rise) ?t_hold ?read clk = Timing.clocked ~sample ~t_low:(cycles 10) ~t_high:(cycles 10) ?t_hold ?read clk
let theirs ?preload ?release_at_edge () = Timing.clocked_by ?preload ?release_at_edge ~sample:Rise ~min_period:(cycles 40) c_in
let p20 = Timing.period (cycles 20)

let pulses () =
  Timing.pulses ~zero:[ (high, cycles 10); (released, cycles 20) ] ~one:[ (high, cycles 20); (released, cycles 10) ] ()

let cases () =
  (* ~read lies inside the bit (its two phases, 20 cycles) *)
  expect_error "clocked ~read past the bit" (fun () -> line ~rx:c_in (ours ~read:(cycles 20) c_clk));
  builds "clocked ~read inside the bit" (fun () -> line ~rx:c_in (ours ~read:(cycles 19) c_clk));
  (* Both: a bit a phase, on a clock whose phases are ours *)
  expect_error "Both on an open-drain clock" (fun () -> line ~tx:c_out (ours ~sample:Both c_od));
  builds "Both on an output clock" (fun () -> line ~tx:c_out (ours ~sample:Both c_clk));
  expect_error "Both ~read seen after the phase" (fun () -> line ~rx:c_in (ours ~sample:Both ~read:(cycles 8) c_clk));
  builds "Both ~read seen inside it" (fun () -> line ~rx:c_in (ours ~sample:Both ~read:(cycles 7) c_clk));
  expect_error "Both t_hold of a whole phase" (fun () -> line ~tx:c_out (ours ~sample:Both ~t_hold:(cycles 10) c_clk));
  builds "Both t_hold inside a phase" (fun () -> line ~tx:c_out (ours ~sample:Both ~t_hold:(cycles 3) c_clk));
  (* park releases tx *)
  expect_error "park on an output" (fun () -> proc "pk" [ send (line ~tx:c_out p20) [ field c_p; park gnd ] ]);
  builds "park on an inout" (fun () -> proc "pk" [ send (line ~tx:c_io p20) [ field c_p; park gnd ] ]);
  builds "park on an open-drain pin" (fun () -> proc "pk" [ send (line ~tx:c_od p20) [ field c_p; park gnd ] ]);
  expect_error "park on a pulses line" (fun () -> proc "pk" [ send (line ~tx:c_io (pulses ())) [ field c_p; park gnd ] ]);
  builds "a pulses line without park" (fun () -> proc "pk" [ send (line ~tx:c_io (pulses ())) [ field c_p ] ]);
  (* ~de: a pin of its own, enabling a tx *)
  expect_error "~de is the tx" (fun () -> line ~tx:c_out ~de:c_out p20);
  expect_error "~de is the clock" (fun () -> line ~tx:c_out ~de:c_clk (ours c_clk));
  expect_error "~de without a tx" (fun () -> line ~rx:c_in ~de:c_de p20);
  builds "~de a pin of its own" (fun () -> line ~tx:c_out ~rx:c_in ~de:c_de p20);
  (* clocked_by's send properties need a tx *)
  expect_error "~preload without a tx" (fun () -> line ~rx:c_io (theirs ~preload:true ()));
  builds "~preload with a tx" (fun () -> line ~tx:c_io (theirs ~preload:true ()));
  expect_error "~release_at_edge without a tx" (fun () -> line ~rx:c_io (theirs ~release_at_edge:true ()));
  builds "~release_at_edge with a tx" (fun () -> line ~tx:c_io ~rx:c_io (theirs ~release_at_edge:true ()))

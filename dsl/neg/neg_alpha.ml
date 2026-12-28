(* lang-ext (alpha): its build errors, each with a near-identical case that builds. *)
open Protodsl.Proto
open Neg_util

let%pin atx = output
let%pin arx = input
let%pin adq = open_drain
let%var av = bits 8 and a7 = bits 7 and a4 = bits 4 and a10 = bits 10 and a9 = bits 9 and ak = bits 2 and ak1 = bits 1 and aok = bits 1

let per k = Timing.period (cycles k)
let manch = Coding.cells ~n:2 (fun ~bit ~state:_ -> ([ not bit; bit ], 0))
let s0 = [ (high, cycles 8); (low, cycles 24) ]
let s1 = [ (high, cycles 24); (low, cycles 8) ]
let sync = [ (high, cycles 8); (low, cycles 248) ]
let alpha ?tol ?read () = Timing.pulses ~zero:s0 ~one:s1 ~others:[ sync ] ?tol ?read ()
let point = alpha ~read:(cycles 16) ()
let sender l items = proc "a_send" [ send l items ]
let reader l items = proc "a_recv" [ receive l items ]

let cases () =
  (* Coding.cells *)
  expect_error "cells: a 0 and a 1 alike" (fun () -> Coding.cells ~n:2 (fun ~bit:_ ~state:_ -> ([ true; false ], 0)));
  builds "cells: Manchester as cells" (fun () -> manch);
  expect_error "cells: wrong cell count" (fun () -> Coding.cells ~n:2 (fun ~bit ~state:_ -> ([ bit ], 0)));
  expect_error "cells: a state out of range" (fun () -> Coding.cells ~n:2 ~states:2 (fun ~bit ~state:_ -> ([ bit; not bit ], 2)));
  builds "cells: two states" (fun () -> Coding.biphase_mark);
  expect_error "cells: not a period line" (fun () -> line ~tx:atx ~coding:Coding.biphase_mark (Timing.pulses ~zero:s0 ~one:s1 ()));
  builds "cells: a period line" (fun () -> line ~tx:atx ~coding:Coding.biphase_mark (per 32));
  expect_error "cells: bit not a multiple of n" (fun () -> line ~tx:atx ~coding:Coding.biphase_mark (per 33));
  expect_error "cells: a cell under 2 cycles" (fun () -> line ~tx:atx ~coding:(Coding.cells ~n:4 (fun ~bit ~state:_ -> ([ bit; bit; not bit; true ], 0))) (per 4));
  expect_error "cells: with ~sample" (fun () -> line ~tx:atx ~coding:Coding.biphase_mark (Timing.period ~sample:(cycles 8) (cycles 32)));
  expect_error "chars on a cells line" (fun () ->
      reader (line ~rx:arx ~coding:Coding.biphase_mark (per 32)) [ chars ~stop:1 ~else_:[ fail 0 ] [ field av ] ]);
  builds "chars on an NRZ line" (fun () -> reader (line ~rx:arx (per 32)) [ chars ~stop:1 ~else_:[ fail 0 ] [ field av ] ]);
  (* raw cells *)
  expect_error "cells: not 0s and 1s" (fun () -> cells "01x");
  expect_error "cells on a pulses line" (fun () -> sender (line ~tx:atx (alpha ())) [ cells "0110" ]);
  builds "cells on a period line" (fun () -> sender (line ~tx:atx (per 20)) [ cells "0110" ]);
  expect_error "cells on a Manchester line" (fun () -> sender (line ~tx:atx ~coding:Manchester (per 20)) [ cells "0110" ]);
  expect_error "cells inside chars" (fun () -> sender (line ~tx:atx (per 20)) [ chars ~stop:1 [ cells "01100110"; field av ] ]);
  builds "cells before chars" (fun () -> sender (line ~tx:atx (per 20)) [ cells "01100110"; chars ~stop:1 [ field av ] ]);
  expect_error "cells inside stuffed" (fun () -> sender (line ~tx:atx (per 20)) [ stuffed ~after:5 [ cells "0110" ] ]);
  expect_error "cells: a read else_ that falls through" (fun () ->
      reader (line ~rx:arx (per 20)) [ cells ~else_:[ av := zero 8 ] "0110" ]);
  builds "cells: a read else_ that fails" (fun () -> reader (line ~rx:arx (per 20)) [ cells ~else_:[ fail 0 ] "0110" ]);
  (* chars ~data *)
  expect_error "chars ~data:4" (fun () -> chars ~data:4 ~stop:1 [ field a4 ]);
  expect_error "chars ~data:10" (fun () -> chars ~data:10 ~stop:1 [ field a10 ]);
  builds "chars ~data:9" (fun () -> sender (line ~tx:atx (per 20)) [ chars ~data:9 ~stop:1 [ field a9 ] ]);
  expect_error "chars ~data:9 of 8 bits" (fun () -> sender (line ~tx:atx (per 20)) [ chars ~data:9 ~stop:1 [ field av ] ]);
  builds "chars ~data:7 7E1, inverted" (fun () ->
      reader (line ~rx:arx ~inverted:true (per 20)) [ chars ~data:7 ~parity:`Even ~stop:1 ~ok:aok [ field a7 ] ]);
  (* alphabets *)
  expect_error "pulses: adjacent same levels" (fun () -> Timing.pulses ~zero:[ (high, cycles 8); (high, cycles 8) ] ~one:s1 ~tol:(cycles 2) ());
  expect_error "pulses: a symbol twice" (fun () -> Timing.pulses ~zero:s0 ~one:s1 ~others:[ s0 ] ());
  builds "pulses: three symbols" (fun () -> alpha ());
  expect_error "pulses: ~tol not under a segment" (fun () -> alpha ~tol:(cycles 8) ());
  builds "pulses: ~tol under every segment" (fun () -> alpha ~tol:(cycles 7) ());
  expect_error "pulses: ~tol and ~read" (fun () -> Timing.pulses ~zero:s0 ~one:s1 ~tol:(cycles 2) ~read:(cycles 12) ());
  expect_error "pulses: released on an output" (fun () ->
      line ~tx:atx (Timing.pulses ~zero:[ (low, cycles 8); (released, cycles 8) ] ~one:[ (high, cycles 16) ] ()));
  builds "pulses: released on open drain" (fun () ->
      line ~tx:adq (Timing.pulses ~zero:[ (low, cycles 8); (released, cycles 8) ] ~one:[ (released, cycles 16) ] ()));
  let knx = Timing.pulses ~zero:[ (low, cycles 20); (high, cycles 40) ] ~one:[ (high, cycles 60) ] ~read:(cycles 30) () in
  expect_error "pulses: point read, other starts" (fun () -> reader (line ~rx:arx knx) [ field av ]);
  builds "pulses: other starts, sent" (fun () -> sender (line ~tx:atx knx) [ field av ]);
  builds "pulses: other starts, read by ~tol" (fun () ->
      reader (line ~rx:arx (Timing.pulses ~zero:[ (low, cycles 20); (high, cycles 40) ] ~one:[ (high, cycles 60) ] ~tol:(cycles 6) ())) [ field av ]);
  expect_error "pulses ~tol: read by a send" (fun () ->
      proc "a_br" [ send (line ~tx:adq ~rx:adq (Timing.pulses ~zero:[ (low, cycles 20); (released, cycles 40) ] ~one:[ (released, cycles 60) ] ~tol:(cycles 6) ())) [ by_receiver [ field av ] ] ]);
  (* sym, syms *)
  expect_error "sym: not of the alphabet" (fun () -> sender (line ~tx:atx (alpha ())) [ sym [ (high, cycles 9); (low, cycles 24) ] ]);
  builds "sym: of the alphabet" (fun () -> sender (line ~tx:atx (alpha ())) [ sym sync ]);
  expect_error "sym: on a period line" (fun () -> sender (line ~tx:atx (per 20)) [ sym sync ]);
  expect_error "sym: read without ~tol" (fun () -> reader (line ~rx:arx point) [ sym ~else_:[ fail 0 ] sync ]);
  builds "sym: read with ~tol" (fun () -> reader (line ~rx:arx (alpha ~tol:(cycles 4) ())) [ sym ~else_:[ fail 0 ] sync ]);
  builds "sym: zero read without ~tol" (fun () -> reader (line ~rx:arx point) [ sym ~else_:[ fail 0 ] s0 ]);
  expect_error "syms: one symbol" (fun () -> syms ~into:ak [ s0 ]);
  expect_error "syms: ~into too narrow" (fun () -> syms ~into:ak1 [ s0; s1; sync ]);
  builds "syms: ~into of 2 bits" (fun () -> reader (line ~rx:arx (alpha ~tol:(cycles 4) ())) [ syms ~into:ak [ s0; s1; sync ] ]);
  (* coded *)
  expect_error "coded on an NRZ line" (fun () -> reader (line ~rx:arx (per 20)) [ coded ~else_:[ fail 0 ] [ field av ] ]);
  builds "coded on a cells line" (fun () -> reader (line ~rx:arx ~coding:Coding.biphase_mark (per 32)) [ coded ~else_:[ fail 0 ] [ field av ] ]);
  expect_error "coded on a point-read alphabet" (fun () -> reader (line ~rx:arx point) [ coded ~else_:[ fail 0 ] [ field av ] ]);
  builds "coded on a ~tol alphabet" (fun () -> reader (line ~rx:arx (alpha ~tol:(cycles 4) ())) [ coded ~else_:[ fail 0 ] [ field av ] ]);
  expect_error "coded: an else_ that falls through" (fun () ->
      reader (line ~rx:arx ~coding:Coding.biphase_mark (per 32)) [ coded ~else_:[ av := zero 8 ] [ field av ] ]);
  expect_error "coded over nothing" (fun () -> coded ~else_:[ fail 0 ] [])

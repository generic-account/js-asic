(* Mistakes the build rejects, and the messages it gives.
   OCaml's types already reject, before this runs: a frame item used as a
   step ([field v] outside send/receive), driving an input pin or reading an
   output pin, [high] on an open-drain pin, popping a to_host FIFO, and a
   [catch] handler that misses an error of the file's [type error]. *)
open Protodsl.Proto

let expect_error name f =
  match f () with
  | _ -> Printf.printf "%-34s NOT CAUGHT\n" name
  | exception Invalid_argument m -> Printf.printf "%-34s %s\n" name m
  | exception e -> Printf.printf "%-34s %s\n" name (Printexc.to_string e)

type error = |

let%pin rx = input
let%pin tx = output
let%pin bus = open_drain
let%param p = bits 8
let%var v = bits 8 and w = bits 8 and ok = bits 1
let line = Line.create ~tx ~rx ~start:Falling_edge (Timing.bit_period (us 1))
let proc name steps : error process = Declare.process name [ Declare.transaction "t" steps ]

let () =
  expect_error "param in a received frame" (fun () -> proc "a" [ receive line [ field p ] ]);
  expect_error "checked constant, no ~else_" (fun () -> proc "b" [ receive line [ field vdd ] ]);
  expect_error "assigning a param" (fun () -> proc "c" [ p := v ]);
  expect_error "width mismatch" (fun () -> proc "d" [ v := ok ]);
  expect_error "parity read without ~ok" (fun () -> proc "e" [ receive line [ parity Even [ field v ] ] ]);
  expect_error "multi-bit condition" (fun () -> proc "f" [ branch v [ v := w ] ]);
  expect_error "Hardcaml width check" (fun () -> proc "g" [ v := v +: ok ]);
  let sender = proc "sender" [ send line [ field v ] ] in
  let other = proc "other" [ send line [ field w ] ] in
  let user_of_v = proc "user_of_v" [ v := w ] in
  expect_error "pin not placed" (fun () -> place sender []);
  expect_error "open_drain on a uo pin" (fun () -> place (proc "od" [ drive bus low ]) [ bus => uo 0 ]);
  expect_error "two drivers, no ~share" (fun () ->
      Declare.program "x" (chip [ place sender [ tx => uo 0 ]; place other [ tx => uo 0 ] ]));
  expect_error "var used by two processes" (fun () ->
      Declare.program "y" (chip [ place sender [ tx => uo 0 ]; place user_of_v [] ]));
  expect_error "tri_state over 3 drivers" (fun () ->
      Declare.program "z"
        (chip ~share:[ (uo 0, tri_state) ]
           [ place sender [ tx => uo 0 ]; place sender [ tx => uo 0 ]; place sender [ tx => uo 0 ] ]))

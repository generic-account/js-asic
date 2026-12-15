(* Mistakes the build rejects, and the messages it gives. Exits non-zero if
   one is not caught.
   OCaml's types already reject, before this runs: a frame item used as a
   step, driving an input pin or reading an output pin, [high] on an
   open-drain pin, popping a to_host FIFO, a [catch] handler that misses
   an error, and a [goto] to another machine's state. *)
open Protodsl.Proto

let failures = ref 0

let expect_error name f =
  match f () with
  | _ ->
      incr failures;
      Printf.printf "%-36s NOT CAUGHT\n" name
  | exception Invalid_argument m -> Printf.printf "%-36s %s\n" name m
  | exception e -> Printf.printf "%-36s %s\n" name (Printexc.to_string e)

type state = A

let%pin rx = input
let%pin tx = output
let%pin bus = open_drain
let%pin clk = output
let%param p = bits 8
let%var v = bits 8 and w = bits 8 and ok = bits 1 and n = bits 2
let%from_host bytes_in = bits 8 and words_in = bits 16
let line_ = line ~tx ~rx (Timing.period (us 1))
let rx_only = line ~rx (Timing.period (us 1))
let proc name steps = Declare.process name [ Declare.transaction "t" steps ]

let () =
  (* items *)
  expect_error "param in a received frame" (fun () -> proc "a" [ receive line_ [ field p ] ]);
  expect_error "field on a constant" (fun () -> field vdd);
  expect_error "expect on a non-constant" (fun () -> expect v ~else_:[]);
  expect_error "~bytes on a non-byte field" (fun () -> field ok ~bytes:v);
  expect_error "hunt not first" (fun () -> proc "h" [ receive line_ [ field v; hunt vdd ] ]);
  expect_error "parity ~ok is a param" (fun () -> proc "e" [ receive line_ [ parity Even ~ok:(msb p) [ field v ] ] ]);
  expect_error "crc wider than 32" (fun () -> crc ~ok ~width:33 ~poly:1 []);
  expect_error "stuffed ~after:0" (fun () -> stuffed ~after:0 ~else_:[] []);
  expect_error "stream on a 16-bit FIFO" (fun () -> stream words_in (Bytes v) ~max_bytes:4);
  expect_error "stream ~count too narrow" (fun () -> stream bytes_in (Bytes v) ~max_bytes:8 ~count:n);
  expect_error "send without ~tx" (fun () -> proc "s" [ send rx_only [ field v ] ]);
  expect_error "by_receiver without ~tx" (fun () -> proc "r" [ receive rx_only [ by_receiver [ field v ] ] ]);
  (* steps *)
  expect_error "assigning a param" (fun () -> proc "c" [ p := v ]);
  expect_error "width mismatch" (fun () -> proc "d" [ v := ok ]);
  expect_error "pop width mismatch" (fun () -> pop words_in ~into:v);
  expect_error "multi-bit condition" (fun () -> proc "f" [ branch v [ v := w ] ]);
  expect_error "Hardcaml width check" (fun () -> proc "g" [ v := v +: ok ]);
  expect_error "wait ~else_ without ~timeout" (fun () -> wait ok ~else_:[ v := w ]);
  expect_error "goto outside a machine" (fun () -> proc "i" [ goto A ]);
  expect_error "stay without ~on" (fun () -> proc "j" [ machine A (function A -> [ stay ]) ]);
  (* timing *)
  expect_error "negative time" (fun () -> ns (-1));
  expect_error "zero bit period" (fun () -> Timing.period (cycles 0));
  expect_error "setup + hold > t_low" (fun () ->
      Timing.clocked clk ~t_low:(ns 10) ~t_high:(ns 10) ~t_setup:(ns 8) ~t_hold:(ns 8));
  expect_error "stretch on a push-pull clock" (fun () ->
      line ~tx ~stretch:(ms 1)
        (Timing.clocked clk ~t_low:(ns 10) ~t_high:(ns 10) ~t_setup:(ns 1) ~t_hold:(ns 1)));
  (* programs *)
  let sender = proc "sender" [ send line_ [ field v ] ] in
  let other = proc "other" [ send line_ [ field w ] ] in
  let user_of_v = proc "user_of_v" [ v := w ] in
  let popper k into = proc ("popper" ^ k) [ pop bytes_in ~into ] in
  expect_error "pin not placed" (fun () -> place sender []);
  expect_error "pin placed twice" (fun () -> place sender [ tx => uo 0; tx => uo 1 ]);
  expect_error "open_drain on a uo pin" (fun () -> place (proc "od" [ drive bus low ]) [ bus => uo 0 ]);
  expect_error "two drivers, no ~share" (fun () ->
      Declare.program "x" (chip [ place sender [ tx => uo 0 ]; place other [ tx => uo 0 ] ]));
  expect_error "var used by two processes" (fun () ->
      Declare.program "y" (chip [ place sender [ tx => uo 0 ]; place user_of_v [] ]));
  expect_error "FIFO used by two processes" (fun () ->
      Declare.program "y2" (chip [ place (popper "1" v) []; place (popper "2" w) [] ]));
  expect_error "tri_state over 3 drivers" (fun () ->
      Declare.program "z"
        (chip ~share:[ (uo 0, tri_state) ]
           [ place sender [ tx => uo 0 ]; place sender [ tx => uo 0 ]; place sender [ tx => uo 0 ] ]));
  expect_error "share on an input pin" (fun () ->
      Declare.program "s1" (chip ~share:[ (ui 0, tri_state) ] [ place sender [ tx => uo 0 ] ]));
  expect_error "share on an undriven pin" (fun () ->
      Declare.program "s2" (chip ~share:[ (uo 5, tri_state) ] [ place sender [ tx => uo 0 ] ]));
  expect_error "pin_in on an output" (fun () -> pin_in (uo 0));
  expect_error "share reads a var" (fun () ->
      Declare.program "s3"
        (chip ~share:[ (uo 0, custom (fun _ -> { value = msb v; enable = vdd; conflict = gnd })) ]
           [ place sender [ tx => uo 0 ] ]));
  if !failures > 0 then exit 1

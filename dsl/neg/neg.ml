(* Mistakes the build rejects, and the messages it gives. Exits non-zero if
   one is not caught.
   OCaml's types already reject, before this runs: a frame item used as a
   step, driving an input pin or reading an output pin (also through a
   coercion), [high] on an open-drain pin, popping a to_host FIFO, a [goto]
   outside a machine or to another machine's state, [fail] or [goto] as a
   frame item. *)
open Protodsl.Proto

let failures = ref 0

let expect_error name f =
  match f () with
  | _ ->
      incr failures;
      Printf.printf "%-36s NOT CAUGHT\n" name
  | exception Invalid_argument m -> Printf.printf "%-36s %s\n" name m
  | exception e -> Printf.printf "%-36s %s\n" name (Printexc.to_string e)


let%pin rx = input
let%pin tx = output
let%pin bus = open_drain
let%pin clk = output
let%param p = bits 8
let%var v = bits 8 and w = bits 8 and ok = bits 1 and n = bits 2
let%from_host bytes_in = bits 8 and words_in = bits 16
let%result r = bits 8
let%pin od_clk = open_drain
let%to_host bytes_out = bits 8
let line_ = line ~tx ~rx (Timing.period (us 1))
let rx_only = line ~rx (Timing.period (us 1))
let proc name steps = Declare.process name [ Declare.transaction "t" steps ]

let () =
  (* items *)
  expect_error "param in a received frame" (fun () -> proc "a" [ receive line_ [ field p ] ]);
  expect_error "field on a constant" (fun () -> field vdd);
  expect_error "expect on a non-constant" (fun () -> expect v ~else_:[]);
  expect_error "~bytes on a non-byte field" (fun () -> field ok ~bytes:v);
  expect_error "hunt on a non-constant" (fun () -> receive line_ ~hunt:v [ field w ]);
  expect_error "field of 0 bits" (fun () -> field empty);
  expect_error "crc ~ok is a param" (fun () -> proc "e" [ receive line_ [ crc ~width:1 ~poly:1 ~ok:(msb p) [ field v ] ] ]);
  expect_error "empty frame" (fun () -> send line_ []);
  expect_error "crc in a crc around stream_until" (fun () ->
      proc "cc"
        [ receive line_
            [ crc ~ok ~width:8 ~poly:7
                [ crc ~ok:(lsb v) ~width:8 ~poly:7 [ stream_until bytes_out ok ~count:n ] ] ] ]);
  expect_error "arbitration inside by_receiver" (fun () ->
      proc "ab" [ receive line_ [ by_receiver [ arbitration ~won:ok [ field p ] ] ] ]);
  expect_error "crc wider than 32" (fun () -> crc ~ok ~width:33 ~poly:1 []);
  expect_error "crc read without ~ok" (fun () -> proc "co" [ receive line_ [ crc ~width:8 ~poly:7 [ field v ] ] ]);
  expect_error "stuffed ~after:0" (fun () -> stuffed ~after:0 ~else_:[] [ field v ]);
  expect_error "stuffed over nothing" (fun () -> stuffed ~after:5 ~else_:[] []);
  expect_error "stuffed over a skip" (fun () -> stuffed ~after:5 ~else_:[] [ skip 2 ]);
  expect_error "stream on a 16-bit FIFO" (fun () -> stream words_in);
  expect_error "stuffed inside stuffed" (fun () -> stuffed ~after:5 ~else_:[] [ stuffed ~after:3 ~else_:[] [ field v ] ]);
  expect_error "stuffed over a by_receiver" (fun () -> stuffed ~after:5 ~else_:[] [ field v; by_receiver [ field w ] ]);
  expect_error "quanta send without ~rx" (fun () ->
      proc "q" [ send (line ~tx (Timing.quanta ~quantum:(ns 100) ~before:16 ~after:3 ~sjw:3)) [ field v ] ]);
  expect_error "hold (cycles 0)" (fun () -> hold (cycles 0));
  expect_error "two arbitrations" (fun () -> send line_ [ arbitration ~won:ok [ field v ]; arbitration ~won:ok [ field w ] ]);
  expect_error "0-bit ~bytes" (fun () -> stream bytes_in ~bytes:empty);
  expect_error "send without ~tx" (fun () -> proc "s" [ send rx_only [ field v ] ]);
  expect_error "by_receiver without ~tx" (fun () -> proc "r" [ receive rx_only [ by_receiver [ field v ] ] ]);
  expect_error "stream_until on send" (fun () ->
      proc "u" [ send line_ [ stream_until bytes_out ok ~count:n ] ]);
  expect_error "stream_until not last" (fun () ->
      proc "ul" [ receive line_ [ stream_until bytes_out ok ~count:n; field v ] ]);
  expect_error "steps too slow for the next bit" (fun () ->
      let fast = line ~tx ~rx (Timing.period (cycles 4)) in
      proc "g" [ receive fast [ field v ]; v := v +:. 1; w := w +:. 1; receive fast [ field w ] ]);
  expect_error "slow steps after a machine ends" (fun () ->
      let fast = line ~tx ~rx (Timing.period (cycles 4)) in
      proc "gm" [ receive fast [ field v ]; machine 0 (fun _ -> [ v := v +:. 1; w := w +:. 1 ]); receive fast [ field w ] ]);
  expect_error "slow steps in an ~else_" (fun () ->
      let fast = line ~tx ~rx (Timing.period (cycles 4)) in
      proc "ge"
        [ machine 0 (function
            | 0 -> [ receive fast [ expect vdd ~else_:[ v := v +:. 1; w := w +:. 1; goto 1 ] ]; goto 0 ]
            | _ -> [ send fast [ field v ] ]) ]);
  expect_error "a drive between grid transfers" (fun () ->
      proc "gd" [ send line_ [ field v ]; drive tx low; send line_ [ field w ] ]);
  expect_error "wait on arithmetic" (fun () -> wait (v ==:. 3));
  expect_error "watched condition, 5 inputs" (fun () ->
      let p5 = List.init 5 (fun i -> Declare.pin (Printf.sprintf "p%d" i) input) in
      wait (List.fold_left (fun c q -> c &: is q high) vdd p5));
  expect_error "7 stable timers" (fun () ->
      proc "tm" (List.init 7 (fun i -> wait (stable (is rx high) ~for_:(cycles (i + 1))))));
  expect_error "~depth on a var" (fun () -> Declare.var "d" (bits 8 ~depth:4));
  expect_error "stream past the FIFO's depth" (fun () -> stream bytes_in ~bytes:(of_int ~width:8 17));
  expect_error "stream with an arbitration" (fun () ->
      send line_ [ arbitration ~won:ok [ field v ]; stream bytes_in ]);
  expect_error "stream_until after a field" (fun () ->
      proc "uf" [ receive line_ [ field v; stream_until bytes_out ok ~count:n ] ]);
  expect_error "crc over a skip" (fun () -> crc ~ok ~width:8 ~poly:7 [ skip 1 ]);
  expect_error "~else_ without a jump" (fun () -> proc "tb" [ receive line_ [ field v; expect vdd ~else_:[ v := w ] ] ]);
  expect_error "arbitration frame not receivable" (fun () -> proc "ar" [ send line_ [ arbitration ~won:ok [ field p ] ] ]);
  (* steps *)
  expect_error "store into one var twice" (fun () -> (v @: v) := zero 16);
  expect_error "wait gnd without timeout" (fun () -> wait gnd);
  expect_error "machine state with an argument" (fun () -> machine (Some 1) (fun _ -> [ goto None ]));
  expect_error "~on state with an argument" (fun () ->
      machine None ~on:[ (ok, Some 1) ] (function None -> [ wait ok ] | Some _ -> []));
  expect_error "error with an argument" (fun () -> fail (Some 3));
  expect_error "error index over 255" (fun () -> fail 1000);
  expect_error "endless states" (fun () -> machine 0 (fun i -> [ goto (i + 1) ]));
  expect_error "a loop that takes no time" (fun () ->
      machine 0 (function 0 -> [ v := v +:. 1; branch (v ==:. 9) [ goto 1 ] ~else_:[ goto 0 ] ] | _ -> [ wait ok ]));
  expect_error "branch on a field read later" (fun () ->
      proc "late" [ receive line_ [ branch (v ==:. 0) [ field w ]; field v ] ]);
  expect_error "~bytes from a field read later" (fun () ->
      proc "lb" [ receive line_ [ field (v @: w) ~bytes:n; field n ] ]);
  expect_error "stream ~bytes read later" (fun () -> proc "ls" [ receive line_ [ stream bytes_out ~bytes:v; field v ] ]);
  expect_error "stable ~for_ read later" (fun () ->
      proc "lt" [ receive line_ [ branch (stable (is rx high) ~for_:(cycles_of v)) [ field w ]; field v ] ]);
  expect_error "stream_until tests its count" (fun () ->
      proc "lc" [ receive line_ [ stream_until bytes_out (n ==:. 2) ~count:n ] ]);
  expect_error "send tests a by_receiver field" (fun () ->
      proc "lr" [ send line_ [ branch (v ==:. 0) [ reserved vdd ]; by_receiver [ field v ] ] ]);
  expect_error "assigning a param" (fun () -> proc "c" [ p := v ]);
  expect_error "width mismatch" (fun () -> proc "d" [ v := ok ]);
  expect_error "pop width mismatch" (fun () -> pop words_in ~into:v);
  expect_error "multi-bit condition" (fun () -> proc "f" [ branch v [ v := w ] ]);
  expect_error "Hardcaml width check" (fun () -> proc "g" [ v := v +: ok ]);
  expect_error "wait ~else_ without ~timeout" (fun () -> wait ok ~else_:[ v := w ]);
  (* timing *)
  expect_error "negative time" (fun () -> ns (-1));
  expect_error "zero bit period" (fun () -> Timing.period (cycles 0));
  expect_error "t_hold not inside t_low" (fun () -> Timing.clocked clk ~t_low:(ns 100) ~t_high:(ns 100) ~t_hold:(ns 100));
  expect_error "bit period under 4 cycles" (fun () -> Timing.period (ns 50));
  expect_error "clock is also the data pin" (fun () ->
      line ~tx:clk (Timing.clocked clk ~t_low:(ns 100) ~t_high:(ns 100) ~t_hold:(ns 10)));
  expect_error "Manchester on a clocked line" (fun () -> line ~rx ~coding:Manchester (Timing.clocked_by ~sample:Rise bus));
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
  let bus_driver = proc "bd" [ drive bus low ] in
  expect_error "tri_state over 3 drivers" (fun () ->
      Declare.program "z"
        (chip ~share:[ (uio 0, tri_state) ]
           [ place bus_driver [ bus => uio 0 ]; place bus_driver [ bus => uio 0 ]; place bus_driver [ bus => uio 0 ] ]));
  expect_error "share on an input pin" (fun () ->
      Declare.program "s1" (chip ~share:[ (ui 0, tri_state) ] [ place sender [ tx => uo 0 ] ]));
  expect_error "share on an undriven pin" (fun () ->
      Declare.program "s2" (chip ~share:[ (uo 5, tri_state) ] [ place sender [ tx => uo 0 ] ]));
  expect_error "pin_in on an output" (fun () -> pin_in (uo 0));
  expect_error "two pins on one physical pin" (fun () ->
      place (proc "tp" [ drive tx high; drive clk low ]) [ tx => uo 0; clk => uo 0 ]);
  expect_error "one instance listed twice" (fun () ->
      let i = place sender [ tx => uo 0 ] in
      Declare.program "it" (chip [ i; i ]));
  expect_error "result used by two processes" (fun () ->
      Declare.program "rr" (chip [ place (proc "r1" [ r := w ]) []; place (proc "r2" [ r := v ]) [] ]));
  expect_error "share reads its own pin" (fun () ->
      Declare.program "loop"
        (chip ~share:[ (uio 0, custom (fun _ -> { value = ~:(pin_in (uio 0)); enable = vdd })) ]
           [ place bus_driver [ bus => uio 0 ] ]));
  expect_error "two shares read each other" (fun () ->
      let b2 = proc "b2" [ drive od_clk low ] in
      Declare.program "loop2"
        (chip
           ~share:
             [ (uio 0, custom (fun _ -> { value = ~:(pin_in (uio 1)); enable = vdd }));
               (uio 1, custom (fun _ -> { value = pin_in (uio 0); enable = vdd })) ]
           [ place bus_driver [ bus => uio 0 ]; place b2 [ od_clk => uio 1 ] ]));
  expect_error "tri_state on a uo pin" (fun () ->
      Declare.program "ts" (chip ~share:[ (uo 0, tri_state) ] [ place sender [ tx => uo 0 ] ]));
  expect_error "share given twice" (fun () ->
      Declare.program "s4"
        (chip ~share:[ (uio 0, tri_state); (uio 0, tri_state) ] [ place bus_driver [ bus => uio 0 ] ]));
  expect_error "share uses stable" (fun () ->
      Declare.program "s5"
        (chip ~share:[ (uo 0, custom (fun _ -> { value = stable (pin_in (ui 0)) ~for_:(ms 1); enable = vdd })) ]
           [ place sender [ tx => uo 0 ] ]));
  expect_error "share reads a var" (fun () ->
      Declare.program "s3"
        (chip ~share:[ (uo 0, custom (fun _ -> { value = msb v; enable = vdd })) ]
           [ place sender [ tx => uo 0 ] ]));
  if !failures > 0 then exit 1

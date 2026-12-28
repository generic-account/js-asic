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
let%pin io = inout
let%to_host bytes_out = bits 8
let%var long = bits 64 and huge = bits 33 and rf_46 = bits 736
let%param flag_p = bits 1
let%from_host quads_in = bits 32
let%from_host deep_in = bits 8 ~depth:64 (* a frame buffer *)
let%to_host quads_out = bits 32
let line_ = line ~tx ~rx (Timing.period (us 1))
let rises_rx = rises rx
let rx_only = line ~rx (Timing.period (us 1))
let proc name steps = Declare.process name [ Declare.transaction "t" steps ]

(* ---- The barrel target: each rule's error, with a near-identical case that builds ---- *)

let%pin in1 = input
let%pin in2 = input
let%pin in3 = input
let%pin in4 = input
let%var a16 = bits 16 and b16 = bits 16 and c16 = bits 16

let on_barrel ?(sram_words = default_sram_words) f =
  target.contents <- Barrel { sram_words };
  Fun.protect ~finally:(fun () -> target.contents <- Engine) f

let barrel_error ?sram_words name f = on_barrel ?sram_words (fun () -> expect_error name f)

let barrel_ok ?sram_words name f =
  on_barrel ?sram_words (fun () ->
      match f () with
      | _ -> Printf.printf "%-36s builds\n" name
      | exception Invalid_argument m ->
          incr failures;
          Printf.printf "%-36s REJECTED: %s\n" name m)

let period k = line ~tx ~rx (Timing.period (cycles k))

(* 64 stuffed bits, a soft putbits loop: about 8 ops a bit *)
let%var long2 = bits 64
let stuffer ?(x = long) k = proc (Printf.sprintf "stuffer_%d" k) [ send (period k) [ stuffed ~after:5 [ field x ] ] ]

(* [n] copies of a process on its own tx pin each *)
let copies n pr = List.init n (fun k -> place pr [ tx => uo k ])

let slots_of pr = match (Barrel.needs pr).slots with Some k -> string_of_int k | None -> ">8"

let barrel_cases () =
  (* a send's word late at 2 slots (an op every 4 cycles): 8 ops a stuffed bit, 20 cycles a bit *)
  barrel_error "barrel: a late port item" (fun () -> stuffer 20);
  barrel_ok "barrel: the same at 40 cycles a bit" (fun () -> stuffer 40);
  on_barrel (fun () -> Printf.printf "%-36s slots %s, %s\n" "barrel: 40 and 100 cycles a bit" (slots_of (stuffer 40)) (slots_of (stuffer 100)));
  (* 2 slots each: 5 threads need 10 of the 8 *)
  barrel_error "barrel: too many slots" (fun () -> Declare.program "slots10" (chip (copies 5 (stuffer 40))));
  barrel_ok "barrel: 4 threads of 2 slots" (fun () -> Declare.program "slots8" (chip (copies 4 (stuffer 40))));
  (* a branch on the byte just read picks the next bit we send: 10 cycles a bit *)
  let answer k = proc (Printf.sprintf "answer_%d" k) [ receive (period k) [ field v ]; branch (v ==: p) [ send (period k) [ field w ] ] ] in
  barrel_error "barrel: a decision too fast" (fun () -> answer 10);
  barrel_ok "barrel: the same decision, slower line" (fun () -> answer 200);
  (* a receive's word read after the next one is deposited: work between the reads *)
  let heavy = (long +: long) ==: (long ^: (long +: long)) in
  let reader c = proc "reader" [ receive (period 6) [ field a16; branch c []; field b16; field c16 ] ] in
  barrel_error "barrel: a receive read too late" (fun () -> reader heavy);
  barrel_ok "barrel: the same, a light test" (fun () -> reader (w ==: p));
  (* threads: 9 instances of a process, on the 8 *)
  let idle = proc "idle" [ hold (cycles 10) ] in
  barrel_error "barrel: too many threads" (fun () -> Declare.program "t9" (chip (List.init 9 (fun _ -> place idle []))));
  barrel_ok "barrel: 8 threads" (fun () -> Declare.program "t8" (chip (List.init 8 (fun _ -> place idle []))));
  (* ports: one a pin each thread uses; 7 threads of 4 pins *)
  let l pin = line ~rx:pin (Timing.period (cycles 60)) in
  (* four lines: a barrel process (the engine classes have at most 3) *)
  let listener () = proc "listener" [ receive (l in1) [ field v ]; receive (l in2) [ field v ]; receive (l in3) [ field v ]; receive (l in4) [ field v ] ] in
  let listeners n = let lp = listener () in List.init n (fun _ -> place lp [ in1 => ui 0; in2 => ui 1; in3 => ui 2; in4 => ui 3 ]) in
  barrel_error "barrel: too many ports" (fun () -> Declare.program "p28" (chip (listeners 7)));
  barrel_ok "barrel: 24 ports" (fun () -> Declare.program "p24" (chip (listeners 6)));
  (* program words, one copy per process, against the SRAM chosen *)
  let words = on_barrel (fun () -> (Barrel.needs (stuffer 40)).words) in
  barrel_error ~sram_words:(words - 1) "barrel: a process too big" (fun () -> stuffer 40);
  barrel_ok ~sram_words:words "barrel: a process at the SRAM's size" (fun () -> stuffer 40);
  let two a b = Declare.program "two" (chip [ place a [ tx => uo 0 ]; place b [ tx => uo 1 ] ]) in
  barrel_error ~sram_words:(words + 10) "barrel: a program too big" (fun () -> two (stuffer 40) (stuffer ~x:long2 100));
  barrel_ok ~sram_words:(words + 10) "barrel: one process twice: one copy" (fun () -> let s = stuffer 40 in two s s)

(* The 16-bit entries of FIFO memory a process using only [ch] needs. *)
let expect_entries name want ch =
  let got = (needs (proc name [ wait (has_data ch) ])).channel_entries in
  if got = want then Printf.printf "%-36s %d entries\n" name got
  else (
    incr failures;
    Printf.printf "%-36s NOT CAUGHT: %d entries, not %d\n" name got want)

let () =
  (* Pin groups and pulse timing. *)
  let pulse = [ high, cycles 2; low, cycles 3 ] in
  let pulses zero one read = Timing.pulses ~zero ~one ~read:(cycles read) () in
  expect_error "pulses symbols equal at read" (fun () ->
      Timing.pulses ~zero:[ (high, cycles 10); (low, cycles 10) ] ~one:[ (high, cycles 20); (low, cycles 5) ] ~read:(cycles 2) ());
  expect_error "empty zero" (fun () -> pulses [] pulse 1);
  expect_error "empty one" (fun () -> pulses pulse [] 1);
  (* symbols may start at other levels (lang-ext F2); a point reader may not *)
  expect_error "different pulse starts" (fun () -> proc "dps" [ receive (line ~rx (pulses pulse [ low, cycles 5 ] 1)) [ field v ] ]);
  expect_error "read at shorter symbol end" (fun () -> pulses pulse [ high, cycles 3 ] 3);
  expect_error "zero duration pulse" (fun () -> pulses pulse [ high, cycles 0; low, cycles 3 ] 1);
  expect_error "release output in pulse" (fun () -> line ~tx (pulses pulse [ high, cycles 3; released, cycles 2 ] 2));
  expect_error "release output at idle" (fun () -> line ~tx ~idle:released (Timing.period (us 1)));
  expect_error "empty lanes" (fun () -> lanes []);
  expect_error "drive lanes" (fun () -> drive (lanes [ tx; clk ]) low);
  expect_error "condition on lanes" (fun () -> is (lanes [ rx ]) low);
  expect_error "edge on lanes" (fun () -> rises (lanes [ rx ]));
  expect_error "clock on lanes" (fun () -> Timing.clocked_by ~sample:Rise ~min_period:(cycles 20) (lanes [ rx ]));
  expect_error "falling edge on lanes" (fun () -> falls (lanes [ rx ]));
  expect_error "clock is a lane" (fun () ->
      line ~tx:(lanes [ tx; clk ]) (Timing.clocked ~sample:Rise clk ~t_low:(cycles 4) ~t_high:(cycles 4) ~t_hold:(cycles 1)));
  (* Reader-only checks. *)
  expect_error "elapsed into a param" (fun () -> wait ~elapsed:p ok);
  expect_error "elapsed into an expression" (fun () -> wait ~elapsed:(v +: w) ok);
  expect_error "elapsed into one var twice" (fun () -> wait ~elapsed:(v @: v) ok);
  ignore (proc "elapsed" [ wait ~elapsed:r ok; wait ~elapsed:v ok ]);
  expect_error "stuffed read without handler" (fun () -> proc "sr" [ receive line_ [ stuffed ~after:5 [ field v ] ] ]);
  expect_error "chars read without handler" (fun () -> proc "cr" [ receive line_ [ chars ~stop:1 [ field v ] ] ]);
  (* A wait that can end on the start bit's fall takes it from a fresh chars receive. *)
  let char_in = receive line_ [ chars ~stop:1 ~ok [ field v ] ] in
  expect_error "chars after a wait for its fall" (fun () -> proc "cf" [ wait (falls rx |: ok); v := w; char_in ]);
  expect_error "chars after a wait for low, by goto" (fun () ->
      proc "cg" [ machine 0 (function 0 -> [ wait (~:(is rx high)); goto 1 ] | _ -> [ char_in ]) ]);
  ignore (proc "chars waiting for its own fall" [ wait (is rx high); v := w; char_in ]);
  (* A pin rests at its lines' one idle. *)
  let low_idle = line ~tx:io ~idle:low (Timing.period (us 1)) and rel_idle = line ~tx:io (Timing.period (us 1)) in
  expect_error "tx of lines with two idles" (fun () -> proc "ti" [ send low_idle [ field v ]; send rel_idle [ field v ] ]);
  ignore (proc "tx of lines with one idle" [ send rel_idle [ field v ]; send (line ~tx:io (Timing.period (us 2))) [ field v ] ]);
  expect_error "stuffed read after arbitration" (fun () ->
      proc "ar" [ send line_ [ arbitration ~won:ok [ stuffed ~after:5 [ field v ] ] ] ]);
  expect_error "chars read by sender" (fun () ->
      proc "ack" [ send line_ [ by_receiver [ chars ~stop:1 [ field v ] ] ] ]);
  expect_error "empty chars handler" (fun () ->
      proc "eh" [ receive line_ [ chars ~else_:[] ~stop:1 [ field v ] ] ]);
  expect_error "partial character" (fun () -> chars ~stop:1 [ field v; field ok ]);
  expect_error "partial character in branch" (fun () -> chars ~stop:1 [ branch ok [ field n ] ]);
  expect_error "no stop bit" (fun () -> chars ~stop:0 [ field v ]);
  expect_error "chars around stuffed" (fun () -> chars ~stop:1 [ stuffed ~after:5 [ field v ] ]);
  expect_error "stuffed around chars" (fun () -> stuffed ~after:5 [ chars ~stop:1 [ field v ] ]);
  expect_error "multi-bit stuff value" (fun () -> stuffed ~value:v ~after:5 [ field w ]);
  expect_error "empty skip count" (fun () -> skip empty);
  expect_error "skip count read later" (fun () -> proc "sk" [ receive line_ [ skip v; field v ] ]);
  expect_error "duplex without rx" (fun () ->
      proc "du" [ send (line ~tx (Timing.period (us 1))) [ field v ~into:w ] ]);
  expect_error "duplex into param" (fun () -> proc "dp" [ send line_ [ field v ~into:p ] ]);
  expect_error "duplex width mismatch" (fun () -> proc "dw" [ send line_ [ field v ~into:n ] ]);
  expect_error "duplex count read later" (fun () ->
      proc "dl" [ send line_ [ field v ~bits:w ~into:w ] ]);
  expect_error "multiply in field count" (fun () -> proc "mf" [ send line_ [ field v ~bits:(v *: w) ] ]);
  expect_error "forever without time" (fun () -> forever [ v := w ]);
  expect_error "code with an argument" (fun () -> code (Some 1) ~width:8);
  expect_error "code too narrow for its error" (fun () -> code 4 ~width:2);
  ignore (code 3 ~width:2);
  expect_error "chars over a run-time length" (fun () -> chars ~stop:1 [ field (v @: w) ~bits:n ]);
  expect_error "chars over a run-time skip" (fun () -> chars ~stop:1 [ field v; skip n ]);
  ignore (chars ~stop:1 [ field (v @: w) ~bits:(n @: zero 3); skip (n @: zero 3) ]);
  expect_error "chars, whole bytes of an odd field" (fun () -> chars ~stop:1 [ field (v @: n) ~bits:(n @: zero 3) ]);
  expect_error "receive into a param" (fun () -> proc "rp" [ receive line_ [ field v ~into:p ] ]);
  expect_error "non-constant stuff value" (fun () -> stuffed ~value:ok ~after:5 ~else_:[] [ field v ]);
  (* Grid continuation and setup costs. *)
  expect_error "drive a lane between sends" (fun () ->
      let l = line ~tx:(lanes [ tx; clk ]) (Timing.period (us 1)) in
      proc "lane" [ send l [ field v ]; drive clk low; send l [ field w ] ]);
  expect_error "nested counted stream not last" (fun () ->
      proc "tail" [ receive line_ [ stuffed ~after:5 ~else_:[ fail 0 ] [ stream bytes_out ~until:ok ~count:n ]; field v ] ]);
  let late timing =
    let l = line ~tx timing in
    proc "late" [ send l [ field v ]; pop bytes_in ~into:w; v := w; send l [ field v ] ]
  in
  expect_error "pop continues a grid" (fun () -> late (Timing.period (cycles_of ~min:(cycles 4) p)));
  expect_error "external clock minimum" (fun () -> late (Timing.clocked_by ~sample:Rise ~min_period:(cycles 6) ~t_hold:(cycles 1) rx));
  expect_error "multiply in hold" (fun () -> proc "mh" [ hold (cycles_of (v *: w)) ]);
  expect_error "multiply in timeout" (fun () -> proc "mt" [ wait ~timeout:(cycles_of (v *: w)) ok ]);
  expect_error "multiply in line timing" (fun () -> late (Timing.period (cycles_of (v *: w))));
  let driven = Timing.clocked ~sample:Fall clk ~t_low:(cycles 2) ~t_high:(cycles 3) ~t_hold:(cycles 2) in
  let clocked = line ~tx driven in
  let bit = send clocked [ field ok ] in
  (* the room is the phase from the read to the next first edge: t_low, 2 *)
  ignore (proc "exact" [ bit; v := w; bit ]);
  expect_error "driven clock over budget" (fun () -> proc "over" [ bit; v := w; v := w; bit ]);
  expect_error "drive clock between sends" (fun () -> proc "dc" [ bit; drive clk high; bit ]);
  expect_error "swapped hold outside high" (fun () ->
      Timing.clocked ~sample:Fall clk ~t_low:(cycles 4) ~t_high:(cycles 2) ~t_hold:(cycles 2));
  expect_error "short pulse budget" (fun () ->
      late (pulses [ high, cycles 1; low, cycles 4 ] [ high, cycles 4; low, cycles 1 ] 3));
  expect_error "line setup consumes slack" (fun () -> late (Timing.period (cycles_of ~min:(cycles 6) (v +: w))));
  (* What a frame works out costs as in a step, inside the bit before. *)
  let fast = line ~tx ~rx (Timing.period (cycles 4)) in
  ignore (proc "fits" [ send fast [ field (v +: w) ] ]);
  expect_error "sent field too slow for its bit" (fun () -> proc "sf" [ send fast [ field (v +: w +: v) ] ]);
  expect_error "frame branch too slow for its bit" (fun () ->
      proc "sb" [ send fast [ field v; branch (v ==: w) [ field w ] ] ]);
  expect_error "first sent field counts with the steps" (fun () ->
      proc "sl" [ send fast [ field v ]; v := w; send fast [ field (v +: w) ] ]);
  expect_error "field ~bits too slow for its bit" (fun () -> proc "sc" [ send fast [ field v ~bits:(n +: n +: n) ] ]);
  expect_error "skip count too slow for its bit" (fun () -> proc "sk2" [ receive fast [ field v; skip (n +: n +: n +: n +: n) ] ]);
  expect_error "multiply in a stable length" (fun () ->
      proc "ms" [ wait (stable (is rx high) ~for_:(cycles_of (v *: w))) ]);
  expect_error "stable length costs in a grid" (fun () ->
      proc "sg"
        [ receive fast [ field v ]; branch (stable (is rx high) ~for_:(cycles_of (v +: w +: v +: w))) [ fail 0 ]; receive fast [ field w ] ]);
  expect_error "multiply in a state only ~on reaches" (fun () ->
      proc "on" [ machine 0 ~on:[ (ok, 1) ] (function 0 -> [ wait ok ] | _ -> [ v := (v *: w).:[7, 0]; hold (cycles 1) ]) ]);
  let lsb_first = line ~tx ~rx ~bit_order:Lsb_first (Timing.period (cycles 4)) in
  ignore (proc "new grid" [ receive fast [ field v ]; v := v +:. 1; w := w +:. 1; receive lsb_first [ field w ] ]);
  let symbol_one = [ high, cycles 3; low, cycles 2 ] in
  let unread = line ~tx ~rx (Timing.pulses ~zero:pulse ~one:symbol_one ()) in
  ignore (proc "unread" [ send unread [ field v ] ]);
  expect_error "receive on pulses without ~read" (fun () -> proc "pr" [ receive unread [ field v ] ]);
  expect_error "by_receiver on pulses without ~read" (fun () ->
      proc "pb" [ send unread [ field v; by_receiver [ field w ] ] ]);
  expect_error "unread pulses still checked" (fun () ->
      (* the symbols first differ 2 cycles in, so 3 cycles are left *)
      proc "pu" [ send unread [ field v ]; v := v +:. 1; w := w +:. 1; v := w; send unread [ field v ] ]);
  let pair = line ~tx:(lanes [ tx; clk ]) ~coding:Nrzi ~idle:low (Timing.period (cycles 8)) in
  ignore (place (proc "pair" [ send pair [ field v ] ]) [ tx => uo 0; clk => uo 1 ]);
  let timeout = cycles_of (v +: w) in
  let t1 = Declare.transaction "one" [ v := w; hold timeout; branch ok [ fail 0 ] ~else_:[ fail 0 ] ] in
  let t2 = Declare.transaction "two" [ wait ~timeout ok; fail 0 ] in
  let process = Declare.process "counts" [ t1; t2 ] in
  let report = summary (Declare.program "counts" (chip [ place process [] ])) in
  let lines = String.split_on_char '\n' report in
  assert (List.mem "    longest run of steps: 2 cycles" lines);
  assert (List.mem "    costliest step: 1 cycles" lines);
  assert (List.exists (String.ends_with ~suffix:"errors reaching the host: 2") lines);
  ignore (proc "valid"
    [ wait ~elapsed:v (is rx low |: is rx high |: rises rx |: falls rx |: has_room bytes_out);
      send line_ [ chars ~stop:1 ~parity:`Odd [ field n; reserved (zero 6) ] ];
      drive clk high;
      send line_ [ field v ~into:w ];
      receive line_ [ field v ~into:r; stuffed ~value:vdd ~after:5 ~else_:[ fail 0 ]
        [ crc ~width:3 ~poly:1 ~ok [ field w; stream bytes_out ~until:(is rx low) ~count:n ] ] ];
      forever [ pop bytes_in ~into:v ] ]);
  (* items *)
  expect_error "param in a received frame" (fun () -> proc "a" [ receive line_ [ field p ] ]);
  expect_error "field on a constant" (fun () -> field vdd);
  expect_error "expect on a non-constant" (fun () -> expect v ~else_:[]);
  expect_error "empty field bit count" (fun () -> field ok ~bits:empty);
  expect_error "hunt on a non-constant" (fun () -> receive line_ ~hunt:v [ field w ]);
  expect_error "field of 0 bits" (fun () -> field empty);
  expect_error "crc ~ok is a param" (fun () -> proc "e" [ receive line_ [ crc ~width:1 ~poly:1 ~ok:(msb p) [ field v ] ] ]);
  expect_error "empty frame" (fun () -> send line_ []);
  expect_error "inner crc ~ok is a select" (fun () ->
      proc "cc"
        [ receive line_
            [ crc ~ok ~width:8 ~poly:7
                [ crc ~ok:(lsb v) ~width:1 ~poly:1 [ stream bytes_out ~until:ok ~count:n ] ] ] ]);
  expect_error "arbitration inside by_receiver" (fun () ->
      proc "ab" [ receive line_ [ by_receiver [ arbitration ~won:ok [ field p ] ] ] ]);
  expect_error "crc wider than 32" (fun () -> crc ~ok ~width:33 ~poly:1 []);
  expect_error "crc read without ~ok" (fun () -> proc "co" [ receive line_ [ crc ~width:8 ~poly:7 [ field v ] ] ]);
  expect_error "stuffed ~after:0" (fun () -> stuffed ~after:0 ~else_:[] [ field v ]);
  expect_error "stuffed over nothing" (fun () -> stuffed ~after:5 ~else_:[] []);
  expect_error "stuffed over a skip" (fun () -> stuffed ~after:5 ~else_:[] [ skip (of_int ~width:2 2) ]);
  ignore (proc "wide" [ send line_ [ stream words_in ] ]);
  expect_error "stuffed inside stuffed" (fun () -> stuffed ~after:5 ~else_:[] [ stuffed ~after:3 ~else_:[] [ field v ] ]);
  expect_error "stuffed over a by_receiver" (fun () -> stuffed ~after:5 ~else_:[] [ field v; by_receiver [ field w ] ]);
  expect_error "resync send without ~rx" (fun () ->
      proc "q" [ send (line ~tx (Timing.period ~resync:(cycles 6) (cycles 120))) [ field v ] ]);
  expect_error "hold (cycles 0)" (fun () -> hold (cycles 0));
  expect_error "two arbitrations" (fun () -> send line_ [ arbitration ~won:ok [ field v ]; arbitration ~won:ok [ field w ] ]);
  expect_error "0-bit ~words" (fun () -> stream bytes_in ~words:empty);
  expect_error "send without ~tx" (fun () -> proc "s" [ send rx_only [ field v ] ]);
  expect_error "by_receiver without ~tx" (fun () -> proc "r" [ receive rx_only [ by_receiver [ field v ] ] ]);
  expect_error "stream ~count on send" (fun () ->
      proc "u" [ send line_ [ stream bytes_out ~until:ok ~count:n ] ]);
  expect_error "counted stream not last" (fun () ->
      proc "ul" [ receive line_ [ stream bytes_out ~until:ok ~count:n; field v ] ]);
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
  expect_error "stream past the FIFO's depth" (fun () -> stream bytes_in ~words:(of_int ~width:8 17));
  (* A sent stream in a frame with an arbitration says where a loser pushes
     what it reads; only there. *)
  expect_error "stream with an arbitration, no ~into" (fun () ->
      send line_ [ arbitration ~won:ok [ field v ]; stream bytes_in ]);
  ignore (proc "stream ~into" [ send line_ [ arbitration ~won:ok [ field v ]; stream bytes_in ~into:bytes_out ] ]);
  ignore (proc "stream ~into, loss inside" [ send line_ [ arbitration ~won:ok [ stream bytes_in ~into:bytes_out ] ] ]);
  ignore (proc "arbitrated receive streams" [ receive line_ [ arbitration ~won:ok [ field v ]; stream bytes_out ] ]);
  expect_error "stream ~into without an arbitration" (fun () -> send line_ [ stream bytes_in ~into:bytes_out ]);
  expect_error "stream ~into, width" (fun () -> stream words_in ~into:bytes_out);
  expect_error "stream ~into on a to_host stream" (fun () -> stream bytes_out ~into:bytes_out);
  expect_error "stream ~into on a receive" (fun () ->
      proc "sr" [ receive line_ [ arbitration ~won:ok [ field v ]; stream bytes_in ~into:bytes_out ] ]);
  expect_error "stream ~into, ~count" (fun () ->
      proc "sc" [ send line_ [ arbitration ~won:ok [ field v ]; stream bytes_in ~into:bytes_out ~until:ok ~count:n ] ]);
  expect_error "stream ~into: the loser's push counts" (fun () ->
      Declare.program "si"
        (chip
           [ place (proc "s1" [ send line_ [ arbitration ~won:ok [ field v ]; stream bytes_in ~into:bytes_out ] ]) [ tx => uo 0; rx => ui 0 ];
             place (proc "s2" [ receive line_ [ field w; stream bytes_out ] ]) [ rx => ui 1 ] ]));
  ignore (proc "uf" [ receive line_ [ field v; stream bytes_out ~until:ok ~count:n ] ]);
  expect_error "crc over a skip" (fun () -> crc ~ok ~width:8 ~poly:7 [ skip vdd ]);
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
  expect_error "~bits from a field read later" (fun () ->
      proc "lb" [ receive line_ [ field (v @: w) ~bits:n; field n ] ]);
  expect_error "stream ~words read later" (fun () -> proc "ls" [ receive line_ [ stream bytes_out ~words:v; field v ] ]);
  expect_error "stable ~for_ read later" (fun () ->
      proc "lt" [ receive line_ [ branch (stable (is rx high) ~for_:(cycles_of v)) [ field w ]; field v ] ]);
  expect_error "stream ~until tests its count" (fun () ->
      proc "lc" [ receive line_ [ stream bytes_out ~until:(stable (is rx high) ~for_:(cycles_of n)) ~count:n ] ]);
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
  expect_error "t_hold not inside t_low" (fun () -> Timing.clocked ~sample:Rise clk ~t_low:(ns 100) ~t_high:(ns 100) ~t_hold:(ns 100));
  expect_error "bit period under 4 cycles" (fun () -> Timing.period (ns 50));
  expect_error "clock is also the data pin" (fun () ->
      line ~tx:clk (Timing.clocked ~sample:Rise clk ~t_low:(ns 100) ~t_high:(ns 100) ~t_hold:(ns 10)));
  expect_error "Manchester on a clocked line" (fun () -> line ~rx ~coding:Manchester (Timing.clocked_by ~sample:Rise ~min_period:(cycles 20) bus));
  (* programs *)
  let sender = proc "sender" [ send line_ [ field v ] ] in
  let other = proc "other" [ send line_ [ field w ] ] in
  let user_of_v = proc "user_of_v" [ v := w ] in
  let popper k into = proc ("popper" ^ k) [ pop bytes_in ~into ] in
  expect_error "pin not placed" (fun () -> place sender []);
  expect_error "pin placed twice" (fun () -> place sender [ tx => uo 0; tx => uo 1 ]);
  expect_error "open_drain on a uo pin" (fun () ->
      Declare.program "od" (chip [ place (proc "od" [ drive bus low ]) [ bus => uo 0 ] ]));
  expect_error "input on a uo pin" (fun () -> place (proc "in" [ wait (is rx high) ]) [ rx => uo 0 ]);
  expect_error "inout on a ui pin" (fun () -> place (proc "io" [ drive io low ]) [ io => ui 0 ]);
  expect_error "two outputs on one pin" (fun () ->
      Declare.program "x" (chip [ place sender [ tx => uo 0 ]; place other [ tx => uo 0 ] ]));
  expect_error "var used by two processes" (fun () ->
      Declare.program "y" (chip [ place sender [ tx => uo 0 ]; place user_of_v [] ]));
  expect_error "FIFO used by two processes" (fun () ->
      Declare.program "y2" (chip [ place (popper "1" v) []; place (popper "2" w) [] ]));
  let bus_driver = proc "bd" [ drive bus low ] in
  let io_driver = proc "iod" [ drive io high ] in
  ignore (Declare.program "od3" (chip ~engines:Chip.[ times 3 tiny ] (List.init 3 (fun _ -> place bus_driver [ bus => uio 0 ]))));
  ignore (Declare.program "io2" (chip [ place io_driver [ io => uio 0 ]; place io_driver [ io => uio 0 ] ]));
  expect_error "open-drain and push-pull on a pin" (fun () ->
      Declare.program "mix" (chip [ place bus_driver [ bus => uio 0 ]; place io_driver [ io => uio 0 ] ]));
  expect_error "an output shares a uio pin" (fun () ->
      Declare.program "out" (chip [ place sender [ tx => uio 0 ]; place io_driver [ io => uio 0 ] ]));
  expect_error "inouts share a uo pin" (fun () ->
      Declare.program "iouo"
        (chip ~copies:[ copy (uo 0) ~from:(ui 0) ] [ place io_driver [ io => uo 0 ]; place io_driver [ io => uo 0 ] ]));
  expect_error "two pins on one physical pin" (fun () ->
      place (proc "tp" [ drive tx high; drive clk low ]) [ tx => uo 0; clk => uo 0 ]);
  expect_error "one instance listed twice" (fun () ->
      let i = place sender [ tx => uo 0 ] in
      Declare.program "it" (chip [ i; i ]));
  expect_error "result used by two processes" (fun () ->
      Declare.program "rr" (chip [ place (proc "r1" [ r := w ]) []; place (proc "r2" [ r := v ]) [] ]));
  (* engines: a process fits some class; a program, its chip *)
  let rf_50 = Declare.var "rf_50" (bits 800) and rf_32 = Declare.var "rf_32" (bits 512) in
  expect_error "a process too big for every class" (fun () -> proc "rf50" [ rf_50 := rf_50 ]);
  let rf34 = proc "rf34" [ rf_32 := rf_32 ] (* 32 words, and the 2 temps: full only *) in
  expect_error "a program that doesn't fit its chip" (fun () -> Declare.program "nofit" (chip [ place rf34 [] ]));
  expect_error "3 engines on a chip of 2" (fun () -> Declare.program "three" (chip (List.init 3 (fun _ -> place bus_driver [ bus => uio 0 ]))));
  let on_full = Declare.program "fullchip" (chip ~engines:Chip.[ std; full ] [ place rf34 []; place sender [ tx => uo 0 ] ]) in
  assert ((ir on_full).placed = [ ("rf34", "full"); ("sender", "std") ]);
  let pinned = Declare.program "pinned" (chip ~engines:Chip.[ std; full ] [ place sender [ tx => uo 0 ]; place ~on:"full" other [ tx => uo 1 ] ]) in
  assert ((ir pinned).placed = [ ("sender", "std"); ("other", "full") ]);
  let first = Declare.program "first" (chip ~engines:Chip.[ std; full ] [ place sender [ tx => uo 0 ]; place ~on:"std" other [ tx => uo 1 ] ]) in
  assert ((ir first).placed = [ ("sender", "full"); ("other", "std") ]) (* the pinned one is placed first *);
  expect_error "place ~on a class the chip lacks" (fun () -> Declare.program "pt" (chip [ place ~on:"tiny" sender [ tx => uo 0 ] ]));
  expect_error "place ~on a class too small" (fun () ->
      Declare.program "ps" (chip ~engines:Chip.[ std; full ] [ place ~on:"std" rf34 [] ]));
  (* copies *)
  ignore (Declare.program "cp" (chip ~copies:[ copy (uo 0) ~from:(ui 0) ] [ place io_driver [ io => uo 0 ] ]));
  expect_error "copy onto a ui pin" (fun () -> Declare.program "c1" (chip ~copies:[ copy (ui 1) ~from:(ui 0) ] []));
  expect_error "copy from itself" (fun () -> Declare.program "c2" (chip ~copies:[ copy (uio 0) ~from:(uio 0) ] []));
  expect_error "copy given twice" (fun () ->
      Declare.program "c3" (chip ~copies:[ copy (uo 0) ~from:(ui 0); copy (uo 0) ~from:(ui 1) ] []));
  expect_error "copy from a copy" (fun () ->
      Declare.program "c4" (chip ~copies:[ copy (uo 0) ~from:(ui 0); copy (uo 1) ~from:(uo 0) ] []));
  expect_error "copy from an undriven uo pin" (fun () -> Declare.program "c5" (chip ~copies:[ copy (uo 1) ~from:(uo 0) ] []));
  expect_error "copy under an output" (fun () ->
      Declare.program "c6" (chip ~copies:[ copy (uo 0) ~from:(ui 0) ] [ place sender [ tx => uo 0 ] ]));
  expect_error "inout on a uo pin, no copy" (fun () -> Declare.program "c7" (chip [ place io_driver [ io => uo 0 ] ]));
  expect_error "inout read on a uo pin" (fun () ->
      place (proc "rd" [ drive io low; wait (is io high) ]) [ io => uo 0 ]);
  (* The timing model: runs, constants, and when a bit is due. *)
  expect_error "drive twice in a run" (fun () -> proc "d2" [ drive tx high; drive tx low; hold (us 1) ]);
  expect_error "clocked_by does not settle" (fun () -> Timing.clocked_by ~sample:Rise ~min_period:(cycles 6) rx);
  expect_error "clocked_by run-time t_hold" (fun () ->
      Timing.clocked_by ~sample:Rise ~min_period:(cycles 20) ~t_hold:(cycles_of n) rx);
  expect_error "clocked_by run-time min_period" (fun () ->
      Timing.clocked_by ~sample:Rise ~min_period:(cycles_of ~min:(cycles 20) v) rx);
  expect_error "clocked run-time t_hold" (fun () ->
      Timing.clocked ~sample:Rise clk ~t_low:(cycles 4) ~t_high:(cycles 4) ~t_hold:(cycles_of n));
  expect_error "pulses run-time read" (fun () ->
      Timing.pulses ~zero:pulse ~one:[ high, cycles 3; low, cycles 2 ] ~read:(cycles_of n) ());
  let unbounded = line ~tx (Timing.period (cycles_of v)) in
  expect_error "grid needs a ~min" (fun () -> proc "gn" [ send unbounded [ field v ]; v := w; send unbounded [ field v ] ]);
  expect_error "frame test needs a ~min" (fun () -> proc "fn" [ send unbounded [ field v; branch (msb w) [ field w ] ] ]);
  expect_error "by_receiver bit due at its change" (fun () ->
      (* ours: the high phase and t_hold, less the 3 a read is seen late: 2 *)
      let l = line ~tx ~rx (Timing.clocked ~sample:Rise clk ~t_low:(cycles 4) ~t_high:(cycles 4) ~t_hold:(cycles 1)) in
      proc "bc" [ receive l [ field v; by_receiver [ field (v +: w +: v +: w +: v +: w) ] ] ]);
  expect_error "clocked_by: ours due P/2 - 1 + t_hold" (fun () ->
      let l = line ~tx (Timing.clocked_by ~sample:Rise ~min_period:(cycles 20) rx) in
      proc "cb" [ send l [ field v; field (v +: w +: v +: w +: v +: w +: v +: w +: v +: w) ] ]);
  (* v15. Clocked lines: the sample edge, and the resting level apart. *)
  expect_error "mode 3 hold outside the low phase" (fun () ->
      Timing.clocked ~sample:Rise ~idle:high clk ~t_low:(cycles 2) ~t_high:(cycles 4) ~t_hold:(cycles 2));
  ignore (Timing.clocked ~sample:Fall ~idle:low clk ~t_low:(cycles 2) ~t_high:(cycles 4) ~t_hold:(cycles 2) (* mode 1 *));
  let mode3 = line ~tx (Timing.clocked ~sample:Rise ~idle:high clk ~t_low:(cycles 3) ~t_high:(cycles 2) ~t_hold:(cycles 2)) in
  let bit3 = send mode3 [ field ok ] in
  (* room: the high phase, 2 *)
  ignore (proc "mode3" [ bit3; v := w; bit3 ]);
  expect_error "mode 3 clock over budget" (fun () -> proc "m3" [ bit3; v := w; v := w; bit3 ]);
  (* Periods: a sample point and CAN's resync. *)
  expect_error "sample outside the bit" (fun () -> Timing.period ~sample:(cycles 120) (cycles 120));
  expect_error "sjw over the rest of the bit" (fun () -> Timing.period ~sample:(cycles 90) ~resync:(cycles 31) (cycles 120));
  expect_error "sjw of 0" (fun () -> Timing.period ~resync:(cycles 0) (cycles 120));
  expect_error "run-time sample point" (fun () -> Timing.period ~sample:(cycles_of n) (cycles 120));
  expect_error "sample point without a ~min" (fun () -> Timing.period ~sample:(cycles 3) (cycles_of v));
  expect_error "Manchester with a sample point" (fun () ->
      line ~tx ~coding:Manchester (Timing.period ~sample:(cycles 3) (cycles 8)));
  let resync = line ~tx ~rx (Timing.period ~sample:(cycles 6) ~resync:(cycles 2) (cycles 12)) in
  let plain = line ~tx ~rx (Timing.period ~sample:(cycles 6) (cycles 12)) in
  let four l = proc "four" [ send l [ field v ]; v := w; v := w; v := w; v := w; send l [ field v ] ] in
  ignore (four plain);
  expect_error "a resync shortens the room" (fun () -> four resync);
  (* FIFO fill levels. *)
  expect_error "has_data past the FIFO's depth" (fun () -> has_data bytes_in ~words:(of_int ~width:8 17));
  expect_error "has_room of 0 bits" (fun () -> has_room bytes_out ~words:empty);
  expect_error "has_data ~words read later" (fun () ->
      proc "hw" [ receive line_ [ branch (has_data bytes_in ~words:v) [ field w ]; field v ] ]);
  expect_error "multiply in has_data ~words" (fun () -> proc "hm" [ wait (has_data bytes_in ~words:(v *: w).:[7, 0]) ]);
  expect_error "has_data ~words costs in a frame" (fun () ->
      proc "hc" [ send fast [ field v; branch (has_data bytes_in ~words:(v +: w +: v)) [ field w ] ] ]);
  ignore (proc "fill" [ wait (has_data bytes_in ~words:v |: has_room bytes_out ~words:(of_int ~width:4 10)) ]);
  (* Streams: underrun and overrun, and counted streams. *)
  expect_error "stream ~else_ without a jump" (fun () -> proc "se" [ send line_ [ stream bytes_in ~else_:[ v := w ] ] ]);
  ignore (proc "runs" [ send line_ [ stream bytes_in ~else_:[ fail 0 ] ]; receive line_ [ stream bytes_out ~else_:[ fail 1 ] ] ]);
  expect_error "slow steps in a stream ~else_" (fun () ->
      proc "sg"
        [ machine 0 (function
            | 0 -> [ send fast [ stream bytes_in ~else_:[ v := v +:. 1; w := w +:. 1; goto 1 ] ]; goto 0 ]
            | _ -> [ send fast [ field v ] ]) ]);
  expect_error "a state only a stream ~else_ reaches" (fun () ->
      proc "sr"
        [ machine 0 (function
            | 0 -> [ send line_ [ stream bytes_in ~else_:[ goto 1 ] ]; goto 0 ]
            | _ -> [ v := (v *: w).:[7, 0]; hold (cycles 1) ]) ]);
  expect_error "stream ~until without ~count" (fun () -> stream bytes_out ~until:ok);
  expect_error "stream ~words and ~count" (fun () -> stream bytes_out ~words:v ~count:n);
  expect_error "stream ~until not watched" (fun () -> stream bytes_out ~until:(v ==:. 3) ~count:n);
  expect_error "sender counts a stream" (fun () -> proc "sc" [ send line_ [ stream bytes_in ~count:n ] ]);
  ignore (proc "open" [ receive line_ [ stuffed ~after:5 ~else_:[ fail 0 ] [ stream bytes_out ~count:n ] ] ]);
  (* A bounded hunt. *)
  expect_error "~within without ~hunt" (fun () -> receive line_ ~within:v [ field w ]);
  expect_error "hunt ~else_ without ~within" (fun () -> receive line_ ~hunt:vdd ~else_:[ fail 0 ] [ field w ]);
  expect_error "multiply in ~within" (fun () -> proc "wm" [ receive line_ ~hunt:vdd ~within:(v *: w) [] ]);
  expect_error "~within costs in a grid" (fun () ->
      proc "wg" [ receive fast [ field v ]; receive fast ~hunt:vdd ~within:(v +: w +: v +: w +: v) [] ]);
  expect_error "a state only a hunt ~else_ reaches" (fun () ->
      proc "wr"
        [ machine 0 (function
            | 0 -> [ receive line_ ~hunt:vdd ~within:v ~else_:[ goto 1 ] []; goto 0 ]
            | _ -> [ v := (v *: w).:[7, 0]; hold (cycles 1) ]) ]);
  ignore (proc "hunt" [ receive line_ ~hunt:(of_int ~width:2 1) ~within:v ~else_:[ w := v ] [ field w ]; v := w ]);
  (* Characters: their parity and stop bits into ~ok. *)
  expect_error "chars ~ok of 8 bits" (fun () -> chars ~ok:v ~stop:1 [ field w ]);
  expect_error "chars ~ok tested inside" (fun () ->
      proc "co" [ receive line_ [ chars ~ok ~stop:1 [ field v; branch ok [ field w ] ] ] ]);
  ignore (proc "chars ok" [ receive line_ [ chars ~ok ~parity:`Even ~stop:1 [ field v ] ]; send line_ [ chars ~ok ~stop:1 [ field v ] ] ]);
  (* An item inside a branch (or other group) that starts a character is
     not due; the next one, mid-character, is. *)
  (* 8 cycles a bit: a read back (monitored) at 4 is seen at 7 *)
  let six = line ~tx ~rx (Timing.period (cycles 6)) in
  let eight = line ~tx ~rx (Timing.period (cycles 8)) in
  let late_in_char group = proc "lc" [ send eight [ chars ~stop:1 [ group [ field n; field ((v +: w +: v +: w).:[5, 0]) ] ] ] ] in
  expect_error "chars: mid-character item in a branch" (fun () -> late_in_char (branch ok));
  expect_error "chars: mid-character item in monitored" (fun () -> late_in_char (monitored ~else_:[ fail 0 ]));
  ignore (proc "char start" [ send fast [ chars ~stop:1 [ branch ok [ field (v +: w +: v +: w) ] ] ] ]);
  (* The engine ISA study. [fast]: a sent bit is due 2 cycles after the
     read before it; [six]: 3. *)
  (* A concatenation costs 1 per piece; parts of 0s are free. *)
  expect_error "concat: one per piece" (fun () -> proc "cp" [ send fast [ field (v @: w) ] ]);
  expect_error "concat: a part across a word" (fun () -> proc "cw" [ send six [ field (v @: w @: v.:[3, 0]) ] ]);
  ignore (proc "concat zeros" [ send fast [ field (zero 8 @: v) ] ]);
  (* An n-way mux: n - 1, and 1 more unless its selector is a 1-bit var. *)
  expect_error "mux: selector not a 1-bit var" (fun () -> proc "ms" [ send six [ field (mux2 (msb v) v w) ] ]);
  ignore (proc "mux on a flag" [ send six [ field (mux2 ok v w) ]; send six [ field (mux2 (~:ok) v w) ] ]);
  (* A run-time shift: 1 per 16 bits. *)
  ignore (proc "log_shift" [ send six [ field (log_shift sll v n) ] ]);
  expect_error "log_shift of 64 bits" (fun () -> proc "ls" [ send six [ field (log_shift srl long n) ] ]);
  (* 2 cycles to see a pin, 1 for a drive to reach one. *)
  expect_error "clocked_by: 3 + t_hold" (fun () ->
      Timing.clocked_by ~sample:Rise ~min_period:(cycles 10) ~t_hold:(cycles 1) rx);
  ignore (Timing.clocked_by ~sample:Rise ~min_period:(cycles 10) rx);
  (* Reads are in pin time: one on this side's own edge is seen 3 cycles
     after the engine issues the edge, and a bit read back must be seen
     before the next bit's change. *)
  let readback l = proc "rb" [ send l [ monitored ~else_:[ fail 0 ] [ field v ] ] ] in
  expect_error "period: read back seen at the next change" (fun () -> readback six);
  ignore (readback eight (* read at 4, seen at 7 *));
  let clocked_rb ~t_high clock = line ~tx ~rx (Timing.clocked ~sample:Rise clock ~t_low:(cycles 3) ~t_high ~t_hold:(cycles 1)) in
  expect_error "clocked: read back seen at the next change" (fun () -> readback (clocked_rb ~t_high:(cycles 2) clk));
  ignore (readback (clocked_rb ~t_high:(cycles 3) clk));
  ignore (readback (clocked_rb ~t_high:(cycles 2) od_clk) (* read when the clock is seen high *));
  expect_error "clocked: open-drain clock read at our fall" (fun () ->
      readback (line ~tx ~rx (Timing.clocked ~sample:Fall od_clk ~t_low:(cycles 2) ~t_high:(cycles 3) ~t_hold:(cycles 1))));
  (* The work after a bit this side reads on its own clock starts 3 cycles
     later; the next bit, due at our clock's next first edge, has 3 cycles
     less (t_high 5 - 3 = 2). *)
  let ours_clock = line ~tx ~rx (Timing.clocked ~sample:Rise clk ~t_low:(cycles 4) ~t_high:(cycles 5) ~t_hold:(cycles 1)) in
  expect_error "clocked: answer worked out after a read" (fun () ->
      proc "ca" [ receive ours_clock [ field v; by_receiver [ field (w +: w +: w) ] ] ]);
  ignore (proc "clocked answer" [ receive ours_clock [ field v; by_receiver [ field (w +: w) ] ] ]);
  ignore (proc "clocked: not after a sent bit" [ send ours_clock [ field v; field (w +: w +: w) ] ]);
  expect_error "clocked: sent after a duplex bit" (fun () ->
      proc "cd" [ send ours_clock [ field v ~into:w; field (r +: r +: r) ] ]);
  expect_error "clocked: grid after a duplex send" (fun () ->
      proc "cg" [ send ours_clock [ field v ~into:w ]; v := w +: w; send ours_clock [ field v ] ]);
  ignore (proc "clocked: grid after a send" [ send ours_clock [ field v ]; v := w +: w; send ours_clock [ field v ] ]);
  (* the other side's clock: reads count from when the engine sees its edge *)
  let their_clock = line ~tx ~rx (Timing.clocked_by ~sample:Rise ~min_period:(cycles 12) bus) in
  ignore (proc "clocked_by answer" [ receive their_clock [ field v; by_receiver [ field (w +: w +: w) ] ] ]);
  (* a period send times its reads: a by_receiver bit read, then ours *)
  let p12 = line ~tx ~rx (Timing.period (cycles 12)) in
  expect_error "period: sent after an answer we read" (fun () ->
      proc "pr" [ send p12 [ by_receiver [ field v ]; field (w +: w +: w +: w) ] ]);
  ignore (proc "period: sent after an answer we read" [ send p12 [ by_receiver [ field v ]; field (w +: w) ] ]);
  ignore (proc "period: receive then answer" [ receive p12 [ field v; by_receiver [ field (w +: w +: w +: w) ] ] ]);
  let answered r = line ~tx ~rx (Timing.pulses ~zero:[ low, cycles 8; high, cycles 2 ] ~one:[ low, cycles 2; high, cycles 8 ] ~read:(cycles r) ()) in
  expect_error "pulses: by_receiver answer 3 cycles late" (fun () -> proc "pa" [ send (answered 4) [ field v; by_receiver [ field w ] ] ]);
  expect_error "pulses: answering 3 cycles late" (fun () -> proc "pb" [ receive (answered 4) [ field v; by_receiver [ field w ] ] ]);
  ignore (proc "pulses answer" [ send (answered 6) [ field v; by_receiver [ field w ] ] ]);
  (* FIFO depths count words; a process's FIFO memory counts 16-bit entries. *)
  expect_error "FIFO depth of no word" (fun () -> Declare.to_host "none" (bits 8 ~depth:0));
  expect_entries "16 bytes: a flop FIFO, one each" 16 (Declare.from_host "bytes16" (bits 8 ~depth:16));
  expect_entries "17 bytes: frame buffer, two each" 9 (Declare.from_host "bytes17" (bits 8 ~depth:17));
  expect_entries "17 9-bit words do not pack" 17 (Declare.from_host "nines17" (bits 9 ~depth:17));
  expect_entries "6 99-bit words: a frame buffer's" 42 (Declare.from_host "wide" (bits 99 ~depth:6));
  expect_error "2 257-bit words: a frame buffer's" (fun () -> Declare.from_host "w257" (bits 257 ~depth:2));
  expect_entries "2 99-bit words, 7 entries each" 14 (Declare.from_host "wide2" (bits 99 ~depth:2));
  expect_entries "17 16-bit words: a frame buffer's" 17 (Declare.from_host "w16" (bits 16 ~depth:17));
  expect_entries "99-bit default: 2 words" 14 (Declare.from_host "wide_default" (bits 99));
  expect_error "2050 bytes: past FULL's 1024 entries" (fun () ->
      proc "deep" [ wait (has_data (Declare.from_host "bytes2050" (bits 8 ~depth:2050))) ]);
  expect_error "has_room past 8 32-bit words" (fun () -> has_room quads_out ~words:(of_int ~width:4 9));
  expect_error "stream past 8 32-bit words" (fun () -> stream quads_in ~words:(of_int ~width:4 9));
  ignore (proc "quads" [ wait (has_room quads_out ~words:(of_int ~width:4 8)); send line_ [ stream quads_in ] ]);
  ignore (Declare.from_host "deep" (bits 8 ~depth:2048) (* checked where a process uses it *));
  (* One CRC wider than 1 bit at a time. *)
  expect_error "crc inside crc" (fun () -> crc ~ok ~width:8 ~poly:7 [ field v; crc ~ok ~width:5 ~poly:5 [ field w ] ]);
  expect_error "crc inside parity inside crc" (fun () ->
      crc ~ok ~width:8 ~poly:7 [ crc ~ok ~width:1 ~poly:1 [ crc ~ok ~width:5 ~poly:5 [ field w ] ] ]);
  ignore (proc "parity in crc" [ send line_ [ crc ~width:8 ~poly:7 [ field v; crc ~width:1 ~poly:1 [ field w ] ] ] ]);
  (* Engine limits: a process fits the largest class (Chip.full). *)
  expect_error "47 register words" (fun () -> proc "rw" [ rf_46 := ~:rf_46; v := v ]);
  ignore (proc "a 1-bit param is a flag" [ rf_46 := ~:rf_46; branch flag_p [ fail 0 ] ]);
  ignore (proc "46 register words, and 2 temps" [ rf_46 := ~:rf_46 ]);
  let flags k = List.init k (fun i -> Declare.var (Printf.sprintf "f%d" i) (bits 1)) in
  let set l = List.map (fun f -> f := vdd) l in
  expect_error "33 1-bit vars" (fun () -> proc "fl" (set (flags 33)));
  ignore (proc "32 1-bit vars" (set (flags 32)));
  let four = [ line_; fast; six; answered 6 ] in
  expect_error "4 lines" (fun () -> proc "li" (List.map (fun l -> send l [ field v ]) four));
  ignore (proc "3 lines" (List.map (fun l -> send l [ field v ]) (List.tl four)));
  let crcs k = List.init k (fun i -> send line_ [ crc ~width:8 ~poly:((2 * i) + 1) [ field v ] ]) in
  expect_error "3 CRC configurations" (fun () -> proc "cr" (crcs 3));
  ignore (proc "2 CRC configurations" (crcs 2 @ [ send line_ [ crc ~width:1 ~poly:1 [ field v ] ] ]));
  let slots k = List.map (fun f -> wait (f &: is rx high)) (flags k) in
  expect_error "5 compound conditions" (fun () -> proc "sl" (slots 5));
  ignore (proc "4 compound conditions" (slots 4 @ [ wait (~:ok); wait (is rx low) ]));
  let ons k = List.map (fun f -> (f, 0)) (flags k) in
  expect_error "7 ~on entries" (fun () -> proc "on" [ machine 0 ~on:(ons 7) (fun _ -> [ hold (cycles 1) ]) ]);
  let shared = machine 0 ~on:(ons 6) (fun _ -> [ hold (cycles 1) ]) in
  ignore (proc "6 ~on entries, shared" [ shared; v := w; shared ]);
  let stable_for t = proc "st" [ wait (stable ok ~for_:t) ] in
  expect_error "stable of 2^32 cycles" (fun () -> stable_for (cycles (1 lsl 32)));
  expect_error "stable of a 33-bit length" (fun () -> stable_for (cycles_of huge));
  ignore (stable_for (cycles_of huge.:[31, 0]));
  (* A watched condition's 1-bit inputs are vars, not params. *)
  expect_error "param in a watched condition" (fun () -> wait flag_p);
  (* A chars start bit we read is due at its fall. *)
  let unbounded_rx = line ~tx ~rx (Timing.period (cycles_of v)) in
  let chars_twice ~sending l =
    let char = [ chars ~ok ~stop:1 [ field v ] ] in
    let transfer = if sending then send l char else receive l char in
    proc "ct" [ transfer; w := v; n := w.:[1, 0]; transfer ]
  in
  expect_error "chars reader: start bit needs a ~min" (fun () -> chars_twice ~sending:false unbounded_rx);
  expect_error "chars reader: start bit due at its fall" (fun () -> chars_twice ~sending:false fast);
  ignore (chars_twice ~sending:true unbounded_rx);
  ignore (chars_twice ~sending:true fast);
  (* The engine instruction set (hw/src/isa.ml): costs and limits it adds. *)
  let expect_run ?(pins = []) name want steps =
    let report = summary (Declare.program name (chip [ place (proc name steps) pins ])) in
    let line = Printf.sprintf "    longest run of steps: %d cycles" want in
    if List.mem line (String.split_on_char '\n' report) then Printf.printf "%-36s %d cycles\n" name want
    else (
      incr failures;
      Printf.printf "%-36s NOT CAUGHT: not %d cycles\n%s" name want report)
  in
  (* R1: what a frame works out between two bits adds up, with 1 for each
     item word issued there after the first (a run-time count may be 0). *)
  ignore (proc "one test in a bit" [ send fast [ field v; branch ok [ field w ] ] ]);
  expect_error "two tests in one bit" (fun () -> proc "t2" [ send fast [ field v; branch ok [ field w ]; branch ok [ field w ] ] ]);
  expect_error "a test and the next ~bits" (fun () -> proc "tb" [ send fast [ field v; branch ok [ field w ~bits:(n +: n) ] ] ]);
  expect_error "a test, then an item with no bits" (fun () ->
      proc "te" [ send fast [ field v; branch ok [ reserved vdd ]; stream deep_in ~words:n; field w ] ]);
  ignore (proc "an item with no bits, queued" [ send fast [ field v; stream deep_in ~words:n; field w ] ]);
  expect_error "a crc after a stream of no words" (fun () ->
      proc "tc" [ send fast [ field v; branch ok [ reserved vdd ]; crc ~width:8 ~poly:7 [ stream deep_in ~words:n ] ] ]);
  (* R2: a test after a frame's last bit delays the run after it. *)
  ignore (proc "no trailing test" [ send six [ field v ]; v := w; v := w; send six [ field v ] ]);
  expect_error "a trailing test delays the run" (fun () ->
      proc "tt" [ send six [ field v; branch (v ==: w) [ field w ] ]; v := w; send six [ field v ] ]);
  expect_run ~pins:[ rx => ui 0 ] "trailing test, in the run after" 3 [ receive line_ [ field v; branch (v ==: p) [ field w ] ]; v := w; hold (cycles 1) ];
  expect_run ~pins:[ rx => ui 0 ] "trailing item of no bits, queued" 1 [ receive line_ [ field v; skip n ]; v := w; hold (cycles 1) ];
  expect_run ~pins:[ rx => ui 0 ] "trailing item of no bits, after work" 3 [ receive line_ [ field v; skip (n +: n) ]; v := w; hold (cycles 1) ];
  (* R3: a run-time stable length or ~words that is a var is copied (CP). *)
  expect_run "run-time stable length: copied" 0 [ wait (stable ok ~for_:(cycles_of v)) ];
  expect_run "constant stable length: loaded" 0 [ wait (stable ok ~for_:(cycles 9)) ];
  expect_run "run-time ~words: copied" 0 [ wait (has_data bytes_in ~words:v) ];
  expect_run "constant ~words: loaded" 0 [ wait (has_data bytes_in ~words:(of_int ~width:4 3)) ];
  expect_run "run-time stable in a branch" 1 [ branch (stable ok ~for_:(cycles_of v)) [ fail 0 ]; hold (cycles 1) ];
  (* R9: a mux2 on a 1-bit var takes a constant only for the var's 1. *)
  let c k = of_int ~width:8 k in
  expect_run "mux2 of constants, tested: a load" 4 [ branch (mux2 ok (c 1) (c 2) ==:. 1) [ fail 0 ]; hold (cycles 1) ];
  expect_run "mux2 of constants, 0 for the 0" 3 [ branch (mux2 ok (c 1) (zero 8) ==:. 1) [ fail 0 ]; hold (cycles 1) ];
  expect_run "mux2 on ~:, 0 for the var's 0" 3 [ branch (mux2 (~:ok) (zero 8) (c 2) ==:. 1) [ fail 0 ]; hold (cycles 1) ];
  expect_run "mux2 of a var and a constant" 3 [ branch (mux2 ok v (c 2) ==:. 1) [ fail 0 ]; hold (cycles 1) ];
  expect_run "mux2 of constants, stored: free" 2 [ v := mux2 ok (c 1) (c 2); hold (cycles 1) ];
  expect_run "mux2 of constants, pushed" 3 [ push bytes_out (mux2 ok (c 1) (c 2)); hold (cycles 1) ];
  ignore (proc "mux2 of constants, sent" [ send six [ field v; field (mux2 ok (c 1) (c 2)) ] ]);
  expect_error "mux2 of constants, sent: a load" (fun () -> proc "ms" [ send fast [ field v; field (mux2 ok (c 1) (c 2)) ] ]);
  (* R10: the engine's shift and mux. *)
  let dw = Declare.var "dw" (bits 32) and five = Declare.var "five" (bits 5) and h16 = Declare.var "h16" (bits 16) in
  expect_error "log_shift that rotates" (fun () -> log_shift rotl v n);
  expect_error "log_shift of 33 bits" (fun () -> log_shift srl huge n);
  expect_error "log_shift by 17 bits" (fun () -> log_shift srl v (huge.:[16, 0]));
  ignore (log_shift srl v h16);
  expect_run "log_shift, one word by a var" 2 [ v := log_shift srl v n; hold (cycles 1) ];
  expect_run "log_shift, one word by 5 bits" 2 [ v := log_shift srl v five; hold (cycles 1) ];
  (* FSHP reads the amount from the RF: a flag is copied there first *)
  expect_run "log_shift, two words by a var" 4 [ dw := log_shift sll dw n; hold (cycles 1) ];
  expect_run "log_shift, two words by a flag" 5 [ dw := log_shift sll dw ok; hold (cycles 1) ];
  expect_run "log_shift, two words, computed" 5 [ dw := log_shift sll dw (n +:. 1); hold (cycles 1) ];
  expect_error "mux on a 17-bit selector" (fun () -> proc "m17" [ v := mux huge.:[16, 0] [ v; w ] ]);
  ignore (proc "mux on a 16-bit selector" [ v := mux h16 [ v; w ] ]);
  expect_error "mux of 1-bit values on 2 bits" (fun () -> proc "m1" [ ok := mux n [ ok; ok; ok; ok ] ]);
  ignore (proc "mux2 of 1-bit values" [ ok := mux2 (msb v) ok (lsb w) ]);
  (* R11: a POP fills each register word from one FIFO entry. *)
  let w24 = Declare.from_host "w24" (bits 24) in
  expect_error "pop: a var across two entries" (fun () -> pop w24 ~into:(h16 @: v));
  ignore (proc "pop: vars inside entries" [ pop w24 ~into:(v @: h16) ]);
  ignore (proc "pop: a 1-bit var across" [ pop words_in ~into:(Declare.var "seven" (bits 7) @: ok @: w) ]);
  (* R12: a machine with ~on right after itself. *)
  let m = machine 0 ~on:[ (ok, 0) ] (fun _ -> [ hold (cycles 1) ]) in
  expect_error "machine with ~on after itself" (fun () -> proc "mm" [ m; m ]);
  expect_error "machine after itself, via a branch" (fun () -> proc "mb" [ branch ok [ m ]; m ]);
  expect_error "machine after itself, from inside" (fun () -> proc "mi" [ machine 0 (fun _ -> [ v := w; m ]); m ]);
  ignore (proc "machine, a step, itself" [ m; v := w; m ]);
  let plain = machine 0 (fun _ -> [ hold (cycles 1) ]) in
  ignore (proc "machine without ~on twice" [ plain; plain ]);
  (* A run-time line length is one register or a pair. *)
  expect_error "line length of 33 bits" (fun () ->
      line ~tx (Timing.clocked ~sample:Rise clk ~t_low:(cycles_of ~min:(cycles 4) huge) ~t_high:(cycles 4)));
  ignore (line ~tx (Timing.clocked ~sample:Rise clk ~t_low:(cycles_of ~min:(cycles 4) dw) ~t_high:(cycles_of ~min:(cycles 4) dw)));
  ignore (line ~tx (Timing.clocked ~sample:Rise clk ~t_low:(cycles_of ~min:(cycles 4) dw) ~t_high:(cycles_of ~min:(cycles 4) (~:dw))));
  (* R19: stream ~count into one register. *)
  expect_error "stream ~count of 33 bits" (fun () -> stream bytes_out ~until:ok ~count:huge);
  expect_error "stream ~count into a 1-bit var" (fun () -> stream bytes_out ~until:(is rx low) ~count:ok);
  expect_error "stream ~count into a concatenation" (fun () -> stream bytes_out ~until:ok ~count:(n @: v));
  (* R21: one threshold per FIFO in a process (isa.ml THR0 or TR). *)
  let k x = of_int ~width:4 x in
  expect_error "two constant thresholds" (fun () ->
      proc "th" [ wait (has_data bytes_in ~words:(k 2)); wait (has_data bytes_in ~words:(k 3)) ]);
  expect_error "a constant and a run-time threshold" (fun () ->
      proc "tr" [ wait (has_data bytes_in ~words:(k 2)); wait (has_data bytes_in ~words:v) ]);
  expect_error "two thresholds in one condition" (fun () -> proc "t1" [ wait (has_data bytes_in ~words:v |: has_data bytes_in ~words:w) ]);
  expect_error "two run-time thresholds" (fun () -> proc "t2" [ wait (has_data bytes_in ~words:v); wait (has_data bytes_in ~words:w) ]);
  ignore (proc "one run-time threshold, twice" [ wait (has_data bytes_in ~words:v); wait (has_data bytes_in ~words:v) ]);
  ignore (proc "1 word and a threshold" [ wait (has_data bytes_in |: has_data bytes_in ~words:(k 3)); wait (has_data bytes_in ~words:(k 3)) ]);
  (* R4: ~elapsed into one register, or an even register pair. *)
  let e20 = Declare.var "e20" (bits 20) and f20 = Declare.var "f20" (bits 20) in
  expect_error "elapsed into a concatenation" (fun () -> wait ~elapsed:(v @: w) ok);
  expect_error "elapsed into a 1-bit var" (fun () -> wait ~elapsed:ok rises_rx);
  ignore (proc "two wide ~elapsed vars (pairs)" [ wait ~elapsed:e20 ok; wait ~elapsed:f20 ok; wait ~elapsed:v ok ]);
  (* Engine resources (isa.ml). [crc ~reg] is gone (a type error). *)
  let need name field want pr =
    let got = List.assoc field (Chip.limits (needs pr)) in
    if got = want then Printf.printf "%-36s %s %d\n" name field got
    else (
      incr failures;
      Printf.printf "%-36s NOT CAUGHT: %s %d, not %d\n" name field got want)
  in
  (* x := e: e is worked out whole; if a word of x is read after it would
     be written, e is kept in temps (2 words) until stored. *)
  let q = List.init 6 (fun i -> Declare.var (Printf.sprintf "q%d" i) (bits 16)) in
  let first k = List.filteri (fun i _ -> i < k) q in
  let reverse k = concat_msb (first k) := concat_msb (List.rev (first k)) in
  expect_error "6 words reversed: 6 temps" (fun () -> proc "t6" [ reverse 6 ]);
  expect_error "4 words reversed: 4 temps" (fun () -> proc "t4" [ reverse 4 ]);
  ignore (proc "2 words reversed: 2 temps" [ reverse 2 ]);
  expect_error "4 words rotated: 4 temps" (fun () -> proc "tr" [ concat_msb (first 4) := concat_msb (List.tl (first 4) @ [ List.hd q ]) ]);
  expect_error "byte shift of 6 words: 6 temps" (fun () -> proc "ts" [ concat_msb q := (concat_msb q).:[87, 0] @: zero 8 ]);
  let fa = Declare.var "fa" (bits 1) and fb = Declare.var "fb" (bits 1) and fc = Declare.var "fc" (bits 1) in
  let a16 = Declare.var "a16" (bits 16) and b13 = Declare.var "b13" (bits 13) and b14 = Declare.var "b14" (bits 14) in
  ignore (proc "3 flags read after written: 2 words kept" [ concat_msb [ a16; fa; fb; fc; b13 ] := concat_msb [ fa; fb; fc; b13; a16 ] +:. 1 ]);
  ignore (proc "2 flags read after written" [ concat_msb [ a16; fa; fb; b14 ] := concat_msb [ fa; fb; b14; a16 ] +:. 1 ]);
  (* An op holds a computed operand whole: the 18-bit select of 2 words and
     the other side's word are 3 (lin's sync check before the fix). *)
  let span = Declare.var "span" (bits 21) and bc = Declare.var "bc" (bits 16) in
  expect_error "shifted 2-word compare operand: 3 temps" (fun () ->
      proc "tc" [ branch (span.:[20, 3] <: (zero 2 @: (bc -: (zero 3 @: bc.:[15, 3])))) [ span := zero 21 ] ]);
  ignore (proc "compare after dividing in place" [ span := uresize span.:[20, 3] 21; branch (span <: uresize (bc -: (zero 3 @: bc.:[15, 3])) 21) [ span := zero 21 ] ]);
  (* Also across an ~on. *)
  let watched_in on_words inner_words =
    proc "tw"
      [ machine 0 ~on:[ (has_data deep_in ~words:on_words, 1) ] (function
          | 0 -> [ wait (has_data deep_in ~words:inner_words); hold (cycles 1) ]
          | _ -> [ hold (cycles 1) ]) ]
  in
  expect_error "~on threshold, another inside" (fun () -> watched_in v w);
  ignore (watched_in v v);
  (* A stable length or threshold: a var is copied; an expression's ops write its own register. *)
  expect_run "stable length, a 32-bit var: copied" 0 [ wait (stable ok ~for_:(cycles_of dw)) ];
  expect_run "stable length computed: own register" 1 [ wait (stable ok ~for_:(cycles_of (v +: w))) ];
  expect_run "32-bit stable length by +:: 2" 2 [ wait (stable ok ~for_:(cycles_of (dw +: dw))) ];
  expect_run "32-bit stable length by &:: 2" 2 [ wait (stable ok ~for_:(cycles_of (dw &: dw))) ];
  expect_run "~words computed: own register" 1 [ wait (has_data deep_in ~words:(v +: w)) ];
  need "~words a var: no own word" "rf_words" 3 (proc "wv" [ wait (has_data deep_in ~words:v) ]);
  need "~words computed: its own word" "rf_words" 5 (proc "wc" [ wait (has_data deep_in ~words:(v +: w)) ]);
  (* ~: costs 1 where the value is read in place. *)
  expect_run "~: of a timed length: 1" 1 [ hold (cycles_of (~:v)) ];
  expect_run "a var as a timed length: 0" 0 [ hold (cycles_of v) ];
  (* Run-time line lengths: copies of registers, an expression in its own. *)
  let per x = line ~tx (Timing.period (cycles_of ~min:(cycles 4) x)) in
  need "line length a var: no own word" "rf_words" 4 (proc "lv" [ send (per w) [ field v ] ]);
  need "line length ~:: its own word" "rf_words" 5 (proc "le" [ send (per (~:w)) [ field v ] ]);
  let dw2 = Declare.var "dw2" (bits 32) in
  let dw3 = Declare.var "dw3" (bits 32) and dw4 = Declare.var "dw4" (bits 32) in
  let copies extra =
    [ send (per dw) [ field v ]; send (per dw2) [ field v ]; wait (stable ok ~for_:(cycles_of dw3)); wait (stable ok ~for_:(cycles_of dw4)) ] @ extra
  in
  expect_error "9 copy words: lengths, stables, ~words" (fun () -> proc "cp9" (copies [ wait (has_data bytes_in ~words:w) ]));
  ignore (proc "8 copy words" (copies []));
  let div = Declare.var "div" (bits 16) in
  let by_div = line ~tx ~rx (Timing.period (cycles_of ~min:(cycles 16) div)) in
  expect_error "line length read in its own frame" (fun () -> proc "lr" [ receive by_div [ field div ] ]);
  ignore (proc "line length read elsewhere" [ receive by_div [ field h16 ]; div := h16 ]);
  (* A flop FIFO streams any words (fifo.ml's cursor). *)
  ignore (proc "flop FIFO stream of n words" [ send line_ [ stream bytes_in ~words:n ] ]);
  ignore (proc "frame buffer stream of n words" [ send line_ [ stream deep_in ~words:n ] ]);
  ignore (proc "two streams from a flop FIFO" [ send line_ [ stream bytes_in; stream bytes_in ] ]);
  (* A frame buffer (channel.ml): a take or pop k cycles after the take before
     (k: a word's entries), busy at most 16 cycles running; words of 1 entry
     go back to back. *)
  let deep_out = Declare.to_host "deep_out" (bits 8 ~depth:64) and deep16 = Declare.from_host "deep16" (bits 16 ~depth:32) in
  ignore (proc "two pops of 1-entry words, 1 apart" [ pop deep_in ~into:v; pop deep_in ~into:w ]);
  ignore (proc "pop into two vars of 1-entry words" [ pop deep16 ~into:(v @: w) ]);
  ignore (proc "pop, then a stream from it" [ pop deep_in ~into:v; send line_ [ stream deep_in ] ]);
  ignore (proc "stream into it, then a push" [ receive line_ [ stream deep_out ]; push deep_out v ]);
  let deep32 = Declare.from_host "deep32" (bits 32 ~depth:16) in
  expect_error "two pops of 2-entry words, 1 apart" (fun () -> proc "p2" [ pop deep32 ~into:dw; pop deep32 ~into:dw2 ]);
  ignore (proc "two pops of 2-entry words, a step" [ pop deep32 ~into:dw; v := w; pop deep32 ~into:dw2 ]);
  let cut first =
    proc "pc"
      [ machine 0 ~on:[ (ok, 1) ] (function
          | 0 -> [ pop deep32 ~into:dw; hold (cycles 1) ]
          | _ -> first @ [ pop deep32 ~into:dw2; hold (cycles 1) ]) ]
  in
  expect_error "pop, cut, pop of 2 entries at once" (fun () -> cut []);
  ignore (cut [ v := w ]);
  let wide_out = Declare.to_host "wide_out" (bits 256 ~depth:4) and v256 = Declare.var "v256" (bits 256) in
  expect_error "two pushes of 16 entries: 32 busy" (fun () -> proc "pw" [ push wide_out v256; push wide_out v256 ]);
  ignore (proc "two pushes of 16 entries, a step" [ push wide_out v256; v := w; push wide_out v256 ]);
  let short = line ~tx (Timing.pulses ~zero:[ (high, cycles 1) ] ~one:[ (high, cycles 1); (low, cycles 1) ] ()) in
  let bits1 = Declare.from_host "bits1" (bits 1 ~depth:32) and bits2 = Declare.from_host "bits2" (bits 2 ~depth:32) in
  expect_error "frame buffer: words of 1 cycle" (fun () -> proc "fb1" [ send short [ stream bits1 ] ]);
  ignore (proc "frame buffer: words of 2 cycles" [ send short [ stream bits2 ] ]);
  (* A CRC steps once in 2 cycles. *)
  let ln k = Declare.pin (Printf.sprintf "ln%d" k) output in
  let quad = line ~tx:(lanes [ ln 0; ln 1; ln 2; ln 3 ]) (Timing.period (cycles 4)) in
  let dual = line ~tx:(lanes [ ln 4; ln 5 ]) (Timing.period (cycles 4)) in
  expect_error "crc on 4 lanes of 4 cycles" (fun () -> proc "cq" [ send quad [ crc ~width:8 ~poly:7 [ field v ] ] ]);
  ignore (proc "crc on 2 lanes of 4 cycles" [ send dual [ crc ~width:8 ~poly:7 [ field v ] ] ]);
  (* Engine tables: armed sets (on_entries + 1), contexts, transactions. *)
  let inner_m = machine 0 ~on:[ (ok, 0) ] (fun _ -> [ hold (cycles 1) ]) in
  let nest l = List.concat_map (fun f -> [ machine 0 ~on:[ (f, 0) ] (fun _ -> [ inner_m ]); v := w ]) l in
  expect_error "11 armed sets, 6 entries" (fun () -> proc "as" (nest (flags 5)));
  ignore (proc "7 armed sets, 4 entries" (nest (flags 3)));
  let stuffs k =
    List.init k (fun i ->
        let value = if i < 7 then None else Some vdd in
        send line_ [ stuffed ?value ~after:((i mod 7) + 1) [ field v ] ])
  in
  expect_error "9 contexts" (fun () -> proc "cx" (stuffs 9));
  ignore (proc "8 contexts" (stuffs 8));
  let ts k = Declare.process "tr" (List.init k (fun i -> Declare.transaction (Printf.sprintf "t%d" i) [ v := w ])) in
  expect_error "9 transactions" (fun () -> ts 9);
  ignore (ts 8);
  (* HUNT: a pattern of at most 16 bits; a constant bound up to 510, else a register. *)
  expect_error "hunt of 17 bits" (fun () -> receive line_ ~hunt:(ones 17) [ field v ]);
  ignore (receive line_ ~hunt:(ones 16) [ field v ]);
  expect_error "~within of 33 bits" (fun () -> receive line_ ~hunt:vdd ~within:huge ~else_:[ fail 0 ] [ field v ]);
  let within k = [ receive line_ ~hunt:vdd ~within:(of_int ~width:10 k) ~else_:[ fail 0 ] [ field v ] ] in
  expect_run ~pins:[ rx => ui 0 ] "~within 511: loaded" 1 (within 511);
  expect_run ~pins:[ rx => ui 0 ] "~within 510: in the item" 0 (within 510);
  need "~within 511: its own register" "rf_words" 4 (proc "w511" (within 511));
  need "~within 510: none" "rf_words" 3 (proc "w510" (within 510));
  (* Timing.pulses: the line slot's SYM, 2 constant levels a symbol, each under 2^20 cycles. *)
  let sym zero = Timing.pulses ~zero ~one:[ (high, cycles 1); (low, cycles 1) ] () in
  expect_error "pulse of 2^20 cycles" (fun () -> sym [ (high, cycles (1 lsl 20)); (low, cycles 1) ]);
  ignore (sym [ (high, cycles ((1 lsl 20) - 1)); (low, cycles 1) ]);
  expect_error "pulses: 3 levels a symbol" (fun () -> sym [ (high, cycles 1); (low, cycles 1); (high, cycles 1) ]);
  expect_error "pulses: a run-time pulse" (fun () -> sym [ (high, cycles_of v); (low, cycles 1) ]);
  (* 1-bit params and results are flags, not register words. *)
  expect_error "32 1-bit vars and a 1-bit param" (fun () -> proc "fp" (set (flags 32) @ [ branch flag_p [ fail 0 ] ]));
  need "17 flags: no register word" "rf_words" 2 (proc "f17" (set (flags 17)));
  need "17 flags and 2 temps" "flags" 19 (proc "f17b" (set (flags 17)));
  (* Line slot fields: LN, SJW, HOLD; ~min a constant (the floor). *)
  expect_error "lanes of 5 pins" (fun () -> lanes (List.init 5 ln));
  expect_error "~min run-time" (fun () -> cycles_of ~min:(cycles_of w) v);
  ignore (cycles_of ~min:(cycles 4) v);
  expect_error "stable length with ~min" (fun () -> stable ok ~for_:(cycles_of ~min:(cycles 4) v));
  ignore (stable ok ~for_:(cycles_of v));
  expect_error "resync of 256 cycles" (fun () -> Timing.period ~sample:(cycles 600) ~resync:(cycles 256) (cycles 1200));
  ignore (Timing.period ~sample:(cycles 600) ~resync:(cycles 255) (cycles 1200));
  let slow h = Timing.clocked ~sample:Rise clk ~t_low:(cycles 70000) ~t_high:(cycles 70000) ~t_hold:(cycles h) in
  expect_error "clocked t_hold of 2^16" (fun () -> slow 65536);
  ignore (slow 65535);
  let slow_by h = Timing.clocked_by ~sample:Rise ~min_period:(cycles 200000) ~t_hold:(cycles h) rx in
  expect_error "clocked_by t_hold of 2^16" (fun () -> slow_by 65536);
  ignore (slow_by 65535);
  (* Lanes: each item whole bit times; a process's groups the same pins in the same order, or none. *)
  expect_error "2 bits on 4 lanes" (fun () -> proc "l2" [ send quad [ field n ] ]);
  ignore (proc "8 bits on 4 lanes" [ send quad [ field v ] ]);
  expect_error "a 6-bit crc on 4 lanes" (fun () -> proc "lc" [ send quad [ crc ~width:6 ~poly:3 [ field v ] ] ]);
  let la = ln 6 and lb = ln 7 and lc = ln 8 in
  let on g = line ~tx:(lanes g) (Timing.period (cycles 8)) in
  expect_error "lanes in two orders" (fun () -> proc "lo" [ send (on [ la; lb ]) [ field v ]; send (on [ lb; la ]) [ field v ] ]);
  ignore (proc "lanes chained" [ send (on [ la; lb ]) [ field v ]; send (on [ lb; lc ]) [ field v ] ]);
  expect_error "lanes: a pin after two" (fun () -> proc "l2p" [ send (on [ la; lb ]) [ field v ]; send (on [ lc; lb ]) [ field v ] ]);
  ignore (proc "lanes the same" [ send (on [ la; lb ]) [ field v ]; send (on [ la; lb ]) [ field w ] ]);
  (* Counts the bit unit reads: one register, or a constant under 2^16. *)
  expect_error "field ~bits of 17 bits" (fun () -> field long ~bits:huge.:[16, 0]);
  ignore (field long ~bits:h16);
  expect_error "skip 2^16" (fun () -> skip (of_int ~width:17 65536));
  ignore (skip (of_int ~width:16 65535));
  expect_error "stream ~words of 17 bits" (fun () -> stream deep_in ~words:huge.:[16, 0]);
  ignore (stream deep_in ~words:h16);
  (* DATA INTO: each part read into its twin. *)
  expect_error "~into parts not lined up" (fun () -> field (v @: w) ~into:h16);
  ignore (field (v @: w) ~into:(w @: v));
  (* CRC, STF, CHR fields. *)
  expect_error "crc ~poly even, a stream ~count" (fun () -> crc ~ok ~width:8 ~poly:6 [ stream bytes_out ~until:ok ~count:n ]);
  ignore (crc ~ok ~width:8 ~poly:6 [ field v ]);
  expect_error "stuffed ~after:8" (fun () -> stuffed ~after:8 ~else_:[] [ field v ]);
  ignore (stuffed ~after:7 ~else_:[] [ field v ]);
  expect_error "chars ~stop:4" (fun () -> chars ~stop:4 [ field v ]);
  ignore (chars ~stop:3 [ field v ]);
  (* MUX PR >= k: k < 128. *)
  expect_error "mux of 129 cases" (fun () -> proc "m129" [ v := mux h16 (List.init 129 (fun _ -> w)) ]);
  ignore (proc "mux of 128 cases" [ v := mux h16 (List.init 128 (fun _ -> w)) ]);
  (* IMM MUX has no INV: a ~: arm opposite a constant is complemented first. *)
  expect_run "mux2, constant and a var" 2 [ v := mux2 ok (c 2) w; hold (cycles 1) ];
  expect_run "mux2, constant and a ~: var" 3 [ v := mux2 ok (c 2) (~:w); hold (cycles 1) ];
  (* An UNTIL header: 1 in the run before the receive. *)
  let counted = receive line_ [ stream bytes_out ~until:ok ~count:n ] in
  expect_run ~pins:[ rx => ui 0 ] "receive ~until: its header" 2 [ v := w; counted; hold (cycles 1) ];
  expect_run ~pins:[ rx => ui 0 ] "receive ~words: no header" 1 [ v := w; receive line_ [ stream bytes_out ]; hold (cycles 1) ];
  (* Temps: what an expression holds at once (2 words, 2 flags). *)
  let a32 = Declare.var "a32" (bits 32) and b32 = Declare.var "b32" (bits 32) and y32 = Declare.var "y32" (bits 32) in
  let a64 = Declare.var "a64" (bits 64) and b64 = Declare.var "b64" (bits 64) in
  let w16 = Declare.var "w16" (bits 16) and x16 = Declare.var "x16" (bits 16) in
  expect_error "temps: xors of 32-bit sums" (fun () -> proc "t4" [ a32 := (a32 +: b32 ^: (a32 +: y32)) &: (a32 +: b32 ^: (b32 +: y32)) ]);
  ignore (proc "temps: 2 words" [ y32 := a32 +: b32 ^: (a32 +: b32) ]);
  expect_error "temps: 3 words, 16 bits" (fun () -> proc "t3" [ w16 := (w16 +: x16 ^: (w16 +: h16)) &: (w16 +: x16 ^: (x16 +: h16)) ]);
  ignore (proc "temps: into a free destination" [ x16 := (w16 +: h16 ^: (w16 +: h16)) &: (h16 +: w16) ]);
  expect_error "temps: a sent 64-bit sum" (fun () -> proc "ts" [ send line_ [ field (a64 +: b64) ] ]);
  ignore (proc "temps: a sent 32-bit sum" [ send line_ [ field (a32 +: b32) ] ]);
  expect_error "temps: a pushed sum of sums" (fun () -> proc "tp" [ push quads_out (a32 +: b32 +: (a32 +: y32)) ]);
  ignore (proc "temps: a pushed sum" [ push quads_out (a32 +: b32 +: y32) ]);
  expect_error "temps: 3 flags in a branch" (fun () ->
      proc "tf" [ branch ((v ==: w) &: (w ==: p) |: ((v ==: p) &: (w ==: c 3))) [ fail 0 ] ]);
  ignore (proc "temps: 2 flags in a branch" [ branch ((v ==: w) &: (w ==: p) |: (v ==: p)) [ fail 0 ] ]);
  (* Program words: a piece of 3 words or more met again after a word that
     takes the CALL is called (one level; the call cases of compile/test). *)
  let piece = [ v := v +: w; w := w +: v; v := v ^: w; w := w ^: v ] in
  need "a piece met twice: one CALL" "program_words" 7 (proc "pc" ([ ok := gnd ] @ piece @ [ ok := vdd ] @ piece @ [ ok := gnd ]));
  need "a piece at the entry: its rest called" "program_words" 7 (proc "pe" (piece @ [ ok := vdd ] @ piece @ [ ok := gnd ]));
  need "a piece at an arm's start: not called" "program_words" 11 (proc "pa" (piece @ [ ok := vdd; branch ok piece ]));
  let piece_b = branch ok [ v := w ] :: List.tl piece in
  need "a piece after a join: not called" "program_words" 13 (proc "pb" (piece_b @ [ ok := vdd; branch ok piece_b ]));
  need "a billion-cycle hold: 15 TIMED words, DONE" "program_words" 16 (proc "bh" [ hold (cycles 1_000_000_000) ]);
  need "17 alternating bits: 2 CONST words, DONE" "program_words" 3 (proc "ab" [ send line_ [ reserved (of_int ~width:17 0x15555) ] ]);
  need "a drive and a goto: a word each" "program_words" 3 (proc "dg" [ machine 0 (function 0 -> [ drive tx low; hold (cycles 1); goto 0 ] | _ -> []) ]);
  (* Run-time counts and lengths are registers: not 1 bit (a flag). *)
  expect_error "skip of a flag" (fun () -> skip ok);
  ignore (skip n);
  expect_error "field ~bits a flag" (fun () -> field v ~bits:ok);
  expect_error "cycles_of a flag" (fun () -> cycles_of ok);
  expect_error "~words a flag" (fun () -> has_data bytes_in ~words:ok);
  expect_error "~within a flag" (fun () -> receive line_ ~hunt:vdd ~within:ok ~else_:[ fail 0 ] [ field v ]);
  ignore (has_data bytes_in ~words:n);
  (* A run-time threshold: at most 16 bits; one per FIFO also over two ~on guards. *)
  expect_error "~words of 17 bits" (fun () -> has_data deep_in ~words:huge.:[16, 0]);
  ignore (has_data deep_in ~words:h16);
  let guards a b = proc "sg" [ machine 0 ~on:[ (has_data deep_in ~words:a, 1); (has_data deep_in ~words:b &: ok, 1) ] (fun _ -> [ hold (cycles 1) ]) ] in
  expect_error "two thresholds in sibling guards" (fun () -> guards v w);
  ignore (guards v v);
  (* A constant ~bits goes in the first DATA piece (isa.ml N). *)
  let w300 = Declare.var "w300" (bits 300) in
  expect_error "constant ~bits 250 of 300 bits" (fun () -> field w300 ~bits:(of_int ~width:9 250));
  ignore (field w300 ~bits:(of_int ~width:9 239));
  ignore (field w300 ~bits:(of_int ~width:9 300));
  (* t_hold inside the first phase's shortest: a run-time one's ~min. *)
  expect_error "t_hold 4, run-time low of ~min 2" (fun () ->
      Timing.clocked ~sample:Rise clk ~t_low:(cycles_of ~min:(cycles 2) v) ~t_high:(cycles 4) ~t_hold:(cycles 4));
  ignore (Timing.clocked ~sample:Rise clk ~t_low:(cycles_of ~min:(cycles 5) v) ~t_high:(cycles 4) ~t_hold:(cycles 4));
  (* One parity at a time. *)
  expect_error "parity inside parity" (fun () -> crc ~width:1 ~poly:1 [ field v; crc ~width:1 ~poly:1 [ field w ] ]);
  ignore (crc ~width:1 ~poly:1 [ field v; crc ~width:8 ~poly:7 [ field w ] ]);
  (* After a loss a field is read into itself: no field ~into in an arbitration. *)
  expect_error "arbitration: a field ~into inside" (fun () -> arbitration ~won:ok [ field v ~into:w ]);
  ignore (arbitration ~won:ok [ field v ]);
  (* A stream pushes words of one entry. *)
  expect_error "a reader's stream of 32-bit words" (fun () -> stream quads_out);
  expect_error "stream ~into 32-bit words" (fun () -> stream quads_in ~into:quads_out);
  ignore (stream bytes_out);
  (* A flop FIFO holds 2 words or more; one word is a frame buffer. *)
  let one64 = Declare.from_host "one64" (bits 64 ~depth:1) and two64 = Declare.from_host "two64" (bits 64 ~depth:2) in
  expect_error "a 1-word FIFO is a frame buffer" (fun () -> proc "o1" [ pop one64 ~into:long; pop one64 ~into:long ]);
  ignore (proc "a 2-word FIFO is a flop FIFO" [ pop two64 ~into:long; pop two64 ~into:long ]);
  expect_error "300-bit default: a frame buffer's" (fun () -> Declare.from_host "w300f" (bits 300));
  expect_entries "132-bit default: 1 word, 9 entries" 9 (Declare.from_host "w132" (bits 132));
  (* Two stuffed (or chars, the second with ~ok) alike with no bit between run as one. *)
  let ones_ k = reserved (ones k) in
  expect_error "stuffed, empty arm, stuffed" (fun () ->
      send line_ [ stuffed ~after:5 [ ones_ 3 ]; branch ok [ reserved gnd ]; stuffed ~after:5 [ ones_ 2 ] ]);
  ignore (send line_ [ stuffed ~after:5 [ ones_ 3 ]; reserved gnd; stuffed ~after:5 [ ones_ 2 ] ]);
  ignore (send line_ [ stuffed ~after:5 [ ones_ 3 ]; stuffed ~after:4 [ ones_ 2 ] ]);
  expect_error "chars, then chars with ~ok" (fun () ->
      receive line_ [ chars ~stop:1 ~else_:[ fail 0 ] [ field v ]; chars ~stop:1 ~ok [ field w ] ]);
  ignore (receive line_ [ chars ~stop:1 ~ok [ field v ]; chars ~stop:1 ~else_:[ fail 0 ] [ field w ] ]);
  (* Lanes. *)
  let li k = Declare.pin (Printf.sprintf "li%d" k) input in
  expect_error "lanes: a pin twice" (fun () -> lanes [ la; la ]);
  expect_error "lanes: tx of 2, rx of 4" (fun () ->
      line ~tx:(lanes [ ln 10; ln 11 ]) ~rx:(lanes [ li 0; li 1; li 2; li 3 ]) (Timing.period (cycles 8)));
  ignore (line ~tx:(lanes [ ln 10; ln 11 ]) ~rx:(lanes [ li 0; li 1 ]) (Timing.period (cycles 8)));
  expect_error "4 flags on 4 lanes" (fun () -> proc "l4f" [ send quad [ field (concat_msb [ fa; fb; fc; ok ]) ] ]);
  ignore (proc "a 4-bit var on 4 lanes" [ send quad [ field (Declare.var "nib" (bits 4)) ] ]);
  let lanes3 = line ~tx:(lanes [ ln 16; ln 17; ln 18 ]) (Timing.period (cycles 8)) and w48 = Declare.var "w48" (bits 48) in
  expect_error "a 48-bit var on 3 lanes" (fun () -> proc "l3" [ send lanes3 [ field w48 ] ]);
  ignore (proc "a 48-bit var on 4 lanes" [ send quad [ field w48 ] ]);
  expect_error "2-bit stream words on 4 lanes" (fun () -> proc "l2s" [ send quad [ stream (Declare.from_host "twos" (bits 2)) ] ]);
  ignore (proc "byte stream words on 4 lanes" [ send quad [ stream bytes_in ] ]);
  expect_error "parity on lanes" (fun () -> proc "lp" [ send quad [ crc ~width:1 ~poly:1 [ field v ] ] ]);
  expect_error "stuffed on lanes" (fun () -> proc "ls" [ send quad [ stuffed ~after:5 [ field v ] ] ]);
  expect_error "chars on lanes" (fun () -> proc "lch" [ send quad [ chars ~stop:1 [ field v ] ] ]);
  let quad_rx = line ~rx:(lanes [ li 4; li 5; li 6; li 7 ]) (Timing.period (cycles 8)) in
  expect_error "hunt on lanes" (fun () -> proc "lh" [ receive quad_rx ~hunt:(ones 4) [ field v ] ]);
  ignore (proc "receive on lanes" [ receive quad_rx [ field v ] ]);
  (* Costs: an inverted skip in a frame, a shift by a flag, nested stables, mux constants. *)
  expect_error "a test, then an inverted skip" (fun () -> proc "is" [ send six [ field v; branch ok [ skip (~:n) ]; field w ] ]);
  ignore (proc "a test, then a skip" [ send six [ field v; branch ok [ skip n ]; field w ] ]);
  expect_run "log_shift, two words by a compare" 6 [ dw := log_shift sll dw (v ==: w); hold (cycles 1) ];
  expect_run "stable inside a stable: its length" 1 [ wait (stable (stable ok ~for_:(cycles_of (v +: w))) ~for_:(cycles 2)) ];
  let k32 = List.map (of_int ~width:32) in
  expect_run "mux of 32-bit constants: case 0 load" 8 [ push quads_out (mux h16 (k32 [ 0x10001; 0x20002; 0x30003 ])); hold (cycles 1) ];
  expect_run "mux, case 0's high word 0: none" 7 [ push quads_out (mux h16 (k32 [ 0x1; 0x20002; 0x30003 ])); hold (cycles 1) ];
  (* Temps: a sent sum with a computed count; a run-time length. *)
  let a17 = Declare.var "a17" (bits 17) and b17 = Declare.var "b17" (bits 17) in
  expect_error "temps: a 17-bit sum and its count" (fun () -> proc "tc" [ send line_ [ field (a17 +: b17) ~bits:(v +: w) ] ]);
  ignore (proc "temps: a 16-bit sum and its count" [ send line_ [ field (w16 +: x16) ~bits:(v +: w) ] ]);
  expect_error "temps: a hold of 3 words at once" (fun () ->
      proc "th3" [ hold (cycles_of ((w16 +: x16 ^: (w16 +: h16)) &: (w16 +: x16 ^: (x16 +: h16)))) ]);
  ignore (proc "temps: a hold of a sum" [ hold (cycles_of (w16 +: x16)) ]);
  (* Every counted stream has an UNTIL header. *)
  expect_run ~pins:[ rx => ui 0 ] "receive ~count: its header" 2 [ v := w; receive line_ [ stream bytes_out ~count:n ]; hold (cycles 1) ];
  (* A watched expression length is worked out as its step starts: no store into it there. *)
  let guarded len body =
    proc "gs" [ machine 0 ~on:[ (stable ok ~for_:len, 1) ] (function 0 -> body @ [ hold (cycles 1) ] | _ -> [ hold (cycles 1) ]) ]
  in
  expect_error "~on stable of an expression, stored" (fun () -> guarded (cycles_of (v +: w)) [ v := p ]);
  ignore (guarded (cycles_of v) [ v := p ]);
  ignore (guarded (cycles_of (v +: w)) [ n := n ]);
  let until_len len = receive line_ [ field v; stream bytes_out ~count:n ~until:(stable ok ~for_:len) ] in
  expect_error "~until stable of an expression read" (fun () -> proc "us" [ until_len (cycles_of (v +: w)) ]);
  ignore (proc "~until stable of a var read" [ until_len (cycles_of v) ]);
  (* With no work, the next item is current as the bit before is seen read. *)
  let miso_ = Declare.pin "miso_" input in
  let ck hi = line ~tx:clk ~rx:miso_ (Timing.clocked ~sample:Rise (Declare.pin "sck_" output) ~t_low:(cycles 2) ~t_high:(cycles hi)) in
  let b17 = Declare.var "b17_" (bits 17) in
  expect_error "our clock: next item before the read" (fun () -> proc "nr" [ receive (ck 2) [ field v; field b17 ] ]);
  ignore (proc "our clock: next item at the read" [ receive (ck 3) [ field v; field b17 ] ]);
  (* timer_bits: a line slot's lengths too. *)
  need "a 2^20-cycle bit: timer_bits 21" "timer_bits" 21 (proc "tb" [ send (line ~tx (Timing.period (cycles (1 lsl 20)))) [ field v ] ]);
  (* Contexts: a handler's goto belongs to its machine. *)
  let stf k = receive line_ [ stuffed ~after:5 ~else_:[ goto k ] [ field v ] ] in
  need "a handler's goto, two machines" "contexts" 2
    (proc "hg" [ machine 0 (function 0 -> [ stf 1 ] | _ -> []); v := w; machine 0 (function 0 -> [ stf 1; hold (cycles 1) ] | _ -> []) ]);
  need "a handler's goto, one machine" "contexts" 1 (proc "hg1" [ machine 0 (function 0 -> [ stf 1; stf 1 ] | _ -> []) ]);
  barrel_cases ();
  Neg_timing.cases ();
  Neg_alpha.cases ();
  Neg_data.cases ();
  Neg_clock.cases ();
  if !failures + !Neg_util.failures > 0 then exit 1

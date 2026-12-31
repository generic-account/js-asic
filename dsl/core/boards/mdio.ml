(* dsl/fanout/mdio.ml (MDIO controller, IEEE 802.3-2022 clause 22) in
   the core. Host names: params phy register wdata no_preamble mask want
   interval (24 bits: interval, interval#1) tries, result value, pins mdc
   mdio, transactions read write poll; fail codes No_response 0,
   Poll_timeout 1.

   One port: MDIO's, Clock_out on MDC (12 cycles low, 12 high: 200 ns
   each, 22.3.4), MSB first, idle released (the pull-up, 22.2.2); reads
   at the rise (the PHY drives 0..300 ns after the rise before). The old
   t_hold (MDIO 20 ns after the fall) is not kept: MDIO changes with the
   fall, 200 ns before the rise (set up >= 10 ns; held >= 10 ns after
   the rise before). MDC is aperiodic, with no maximum high or low time
   (22.2.2, MDC; 22.3.4 sets only minimums): stretch None. *)
open Jscore
open Core
open Lib

let no_response = 0 and poll_timeout = 1

let controller () =
  let mdc = pin "mdc" and mdio = pin "mdio" in
  proc "mdio_controller" [ (mdc, `Out); (mdio, `Io) ] (fun () ->
      let phy = param "phy" 5 and register = param "register" 5 and wdata = param "wdata" 16 and no_preamble = param "no_preamble" 1 in
      let mask = param "mask" 16 and want = param "want" 16 and interval = param "interval" 16 and interval1 = param "interval#1" 8 and tries = param "tries" 8 in
      let value = result "value" 16 in
      let count = var "count" 8 and w = var "w" 16 and t = var "t" 16 and hi = var "hi" 8 in
      let line = Lib_clocked.line ~data_idle:Released ~stretch:None ~sample:Rise ~t_low:(K 12) ~t_high:(K 12) mdc in
      let released_rx n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last = true; raw = false; alt = false } in
      (* PRE (22.2.4.5.2), ST, OP, PHYAD, REGAD; a write's TA (10) too *)
      let pre = [ If (R no_preamble ==: K 0, [ Put (mdio, tx_word (K 0xFFFF) 16, None); Put (mdio, tx_word (K 0xFFFF) 16, None) ], []) ] in
      let header ?(pre = pre) op ta = pre @ send ~msb:true mdio ([ C (0b01, 2); C (op, 2); F (phy, 5); F (register, 5) ] @ ta) in
      (* the frame's end: the high phase after the last rise read (and
         [end_extra]: the old interpreter's end) *)
      let end_extra = 2 in
      let wait_fall = Lib_clocked.wait_change ~t ~b:(K (12 + end_extra)) in
      (* IDLE (22.2.4.5.1): one clock released, read so its rise is seen *)
      let idle = [ Put (mdio, released_rx 1, None) ] in
      let finish = [ Get (mdio, w, 1) ] @ wait_fall in
      (* TA (22.2.4.5.7): its first bit released, the second the PHY's 0
         (an absent PHY leaves it high: fail at that bit's end, no data
         bit clocked); DATA read behind it *)
      let read_frame ?pre () =
        header ?pre 0b10 []
        @ [ Put (mdio, skip_word 1, None); Put (mdio, released_rx 1, None); Get (mdio, w, 1);
            If (R w ==: K 1, wait_fall @ [ End (Some no_response) ], []);
            Put (mdio, released_rx 16, None) ]
        @ idle
        @ [ Get (mdio, value, 16) ]
        @ finish
      in
      let write_frame = header 0b01 [ C (0b10, 2) ] @ send ~msb:true mdio [ F (wdata, 16) ] @ idle @ finish in
      let setup = [ Config (mdio, line) ] in
      let step d = [ Set (t, R t +: K d); Wait ([], Some (At_t t, None)) ] in
      [ { tr_name = "read"; blocks = [ { name = "r:go"; body = setup @ read_frame () @ [ End None ] } ] };
        { tr_name = "write"; blocks = [ { name = "w:go"; body = setup @ write_frame @ [ End None ] } ] };
        (* read until (value & mask) = (want & mask), [tries] more times at
           most, [interval] cycles apart (24 bits), timed from one stamp
           at the frame's end (exact: T moves on by constants and the
           low word's bounded parts): 2^16-cycle steps of four 2^14 waits
           (At_t reaches a T 2^15 or more ahead at once: Window.at_t;
           this was two of 2^15), then the low word in parts of 2^15 and
           2^14 (its top bits, masked off as they are waited) and the
           rest, at least Lib_async.lead (a rest under it is waited as
           lead: the deadline's code must issue before it) *)
        { tr_name = "poll";
          blocks =
            [ (* the first PRE words before the count (the start latency) *)
              { name = "p:go"; body = setup @ pre @ [ Set (count, R tries); Goto "p:frame" ] };
              { name = "p:read"; body = pre };
              { name = "p:frame";
                body =
                  read_frame ~pre:[] ()
                  @ [ If (Op (And, R value, R mask) ==: Op (And, R want, R mask), [ End None ], []);
                      If (R count ==: K 0, [ End (Some poll_timeout) ], []);
                      Set (count, R count -: K 1); Set (hi, R interval1); Stamp t ] };
              { name = "p:hold";
                body =
                  [ If (R hi <>: K 0, List.concat (List.init 4 (fun _ -> step 0x4000)) @ [ Set (hi, R hi -: K 1); Goto "p:hold" ], []);
                    Set (w, R interval);
                    If (Op (Geu, R w, K 0x8000), step 0x4000 @ step 0x4000 @ [ Set (w, Op (And, R w, K 0x7FFF)) ], []);
                    If (Op (Geu, R w, K 0x4000), step 0x4000 @ [ Set (w, Op (And, R w, K 0x3FFF)) ], []);
                    If (Op (Ltu, R w, K Lib_async.lead), [ Set (t, R t +: K Lib_async.lead) ], [ Set (t, R t +: R w) ]);
                    Wait ([], Some (At_t t, None)); Goto "p:read" ] } ] } ])

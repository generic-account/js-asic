(* dsl/fanout/dali.ml (DALI application controller and bus monitor,
   IEC 62386-101) in the core. Host names as the old processes':
   controller: param priority, FIFOs commands (from the host, 27 bits:
   two words, low first, Core.Host) / answers, pins dali_tx (push-pull,
   high at rest) / dali_rx, transaction control, fail Bus_power_down 0;
   monitor: FIFOs heard / heard_sizes, pin dali_rx, transaction listen.

   The line: bi-phase (Linecoder.manchester: 1 = low then high, two cells
   a bit), Te = 25000 cycles a cell, MSB first, read half way through
   each cell. dali_tx's port reads dali_rx back (read_from) for the
   monitored forward frame (check Mon: a difference is flag mis);
   dali_rx's ports read frames from a fall (start_on Fall, resync Fall:
   every Manchester fall in the bit's middle or at its edge re-times the
   cell; the rsy rule).

   Library idioms (board-local; candidates for lib_od):
   - quiet: one entry "no edge for t cycles" (the LUT a = a', held), the
     old frame_gap (stable high | stable low) in one entry;
   - a hold longer than an entry (bus_down, 500 ms): an entry held 10 ms
     arms the handler, whose deadline (core_lower chunks it) is the rest;
   - a settling time chosen by a param: a deadline per value (If chain),
     restarted by each fall;
   - a long low (the break, 1.3 ms > a segment's 4095 cycles): a level
     segment (len 0) held by a delay. *)
open Jscore
open Core
open Lib

let te = 25000

(* a cell: 25008 cycles (Te 416.8 us, 101 8.1: within 10%), read at
   12496: phases past the port's 12-bit timer are multiples of its tick
   (16; core.ml), and 25000 is not *)
let cell_a = 12496 and cell_b = 12512
let us n = n * 60
let ms n = n * 60_000
let ok = 0 and no_answer = 1 and garbled = 2 and not_sent = 3
let bus_power_down = 0

let dali_coder ?read_from ?start_on ?resync ?until ~idle () =
  coder ~msb:true ~idle ~code:Linecoder.manchester ?read_from ?start_on ?resync ?until (rate (K cell_a) (K cell_b))

(* no edge for [t] cycles (now included) *)
let quiet p t = entry (Spin p) ~mode:(Held (t - 1)) (fun a a' _ _ -> a = a')
let held_level p ~level t = entry (Spin p) ~mode:(Held (t - 1)) (fun a _ _ _ -> a = level)
let rx_word n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last = true; raw = false }

let controller () =
  let tx = pin "dali_tx" and rx = pin "dali_rx" in
  proc "controller" [ (tx, `Out); (rx, `In) ] (fun () ->
      let priority = param "priority" 3 in
      let commands = chan ~depth:32 ~to_host:false "commands" and answers = chan ~to_host:true "answers" in
      let lo = var "lo" 16 and w1 = var "w1" 16 and answer = var "answer" 8 and collisions = var "collisions" 3 and second = var "second" 1 in
      let st = var "st" 2 and w = var "w" 16 in
      let falls_rx = falls rx in
      (* 101 8.x: inside a frame the bus never holds a level for more than a bit *)
      let gap = quiet rx (us 1250) in
      let rx_high = is_high rx in
      (* a bus held low 10 ms is going down (the rest of 500 ms in the handler) *)
      let low10 = held_level rx ~level:false (ms 10) in
      let txc = dali_coder ~idle:High ~read_from:rx () in
      let rxc = dali_coder ~idle:Released ~start_on:Fall ~resync:Fall () in
      let wants = Ext (R w1, 10, 1) and twice = Ext (R w1, 9, 1) and long = Ext (R w1, 8, 1) in
      let arm extra = On ((Level low10, "Down") :: extra) in
      let report s = [ Set (st, K s); Push (answers, Op (Or, Op (Shl, R st, K 8), R answer)); Goto "Next" ] in
      (* 101 9.x, by priority: the middle of each window of idle bus *)
      let settle_ms10 = [| 141; 155; 170; 186; 203 |] in
      let settle_wait ~again =
        let deadline k = [ Abort (`Cond falls_rx); Wait ([ (Fired falls_rx, Some again) ], Some (Within (settle_ms10.(k) * 6000), None)) ] in
        let rec chain k = if k = 4 then deadline 4 else [ If (Op (Eq, R priority, K k), deadline k, chain (k + 1)) ] in
        chain 0 @ [ If (Op (Eq, Pin rx, K 0), [ Goto again ], []) ]
      in
      let mon v n = Word { v; n = K n; drive = true; read = true; check = `Mon; rep = false; last = true; raw = false } in
      [ { tr_name = "control";
          blocks =
            [ { name = "init"; body = [ Config (tx, txc); Config (rx, rxc); arm [] ] };
              { name = "Next";
                body = [ Pop (commands, lo); Pop (commands, w1); Set (answer, K 0); Set (collisions, K 0); Set (second, K 0) ] };
              { name = "Settle"; body = arm [] :: settle_wait ~again:"Settle" };
              (* the frame: start + [hi] + lo, monitored; a difference cuts it *)
              { name = "Send";
                body =
                  [ Abort (`Port tx); arm [ (Flag tx, "Collision") ];
                    If
                      ( long,
                        [ Put (tx, mon (Op (Or, K 0x100, Ext (R w1, 0, 8))) 9, None); Put (tx, mon (R lo) 16, None); Get (tx, w, 9); Get (tx, w, 16) ],
                        [ Put (tx, mon (Op (Or, K 0x100, Ext (R lo, 8, 8))) 9, None); Put (tx, mon (Ext (R lo, 0, 8)) 8, None); Get (tx, w, 9); Get (tx, w, 8) ] );
                    arm [];
                    (* the frame's end: its last cell after the read point *)
                    (* two deadlines (a chunked one leaves the schedule
                       check both ways at its counter's branch) *)
                    delay (cell_a + 8); delay ((2 * cell_b) + 8);
                    If (Op (And, twice, Op (Xor, R second, K 1)), [ Set (second, K 1); Goto "Again" ], []);
                    If (wants, [ Goto "Answer" ], []) ]
                  @ report ok };
              (* 102 9.x: a "send twice" command again (GAP: the 100 ms bound
                 is not kept: the settling time is always shorter on a free bus) *)
              { name = "Again"; body = settle_wait ~again:"Again" @ [ Goto "Send" ] };
              (* 101 8.x: a backward frame 5.5..10.5 ms after a forward frame; accept 2.4..12.4 ms *)
              { name = "Answer"; body = [ Abort (`Cond falls_rx); Wait ([ (Fired falls_rx, None) ], Some (Within (us 2400), Some "Window")) ] @ report garbled };
              { name = "Window";
                body =
                  [ Abort (`Port rx); Put (rx, rx_word 9, None); Abort (`Cond falls_rx);
                    Wait ([ (Fired falls_rx, None) ], Some (Within (ms 10), Some "No_answer")); arm [ (Level gap, "Broken") ];
                    Get (rx, w, 9); arm []; Abort (`Port rx) (* its last half cell: nothing more to read *);
                    If (Op (Eq, Ext (R w, 8, 1), K 0), [ Goto "Broken2" ], []);
                    Set (answer, Ext (R w, 0, 8));
                    (* more bits after the 8th (a fall within 2.1 ms: the old
                       stop condition's window): not a backward frame *)
                    Abort (`Cond falls_rx); Wait ([ (Fired falls_rx, Some "Broken2") ], Some (Within (us 2100), None)) ]
                  @ report ok };
              { name = "No_answer"; body = Abort (`Port rx) :: report no_answer };
              { name = "Broken"; body = arm [] :: Abort (`Port rx) :: report garbled };
              { name = "Broken2"; body = report garbled };
              (* 101 9.x: on a difference: a break (1.2..1.4 ms), settle, try again;
                 the break from the bit's end (the difference is read half a cell before it) *)
              { name = "Collision";
                body =
                  [ arm []; Abort (`Port tx); delay ((te / 2) - 4); Put (tx, Seg { level = `Low; len = K 0 }, None); delay (us 1300);
                    (* the port idle again: its idle level, high *)
                    Abort (`Port tx);
                    Set (collisions, Op (Add, R collisions, K 1)); Set (second, K 0);
                    If (Op (Eq, R collisions, K 5), report not_sent, [ Goto "Settle" ]) ] };
              (* the bus low 10 ms: down if it stays low 500 ms; back up, settle again *)
              { name = "Down"; body = [ Abort (`Port tx); Wait ([ (Level rx_high, Some "Settle") ], Some (Within (ms 490), None)); End (Some bus_power_down) ] } ] } ])

(* every frame: its bytes (at most 3 pushed), then its size in bytes,
   saturating at 3 (the old 2-bit count). The start bit is the first
   word, then 8-bit read words, one queued ahead, until the bus is quiet
   (gap: the word then running is dropped). GAP: an [until] on the coder
   would end the words at the quiet bus, but compile/core refuses until
   (the RTL's lend: W3). *)
let monitor () =
  let rx = pin "dali_rx" in
  proc "monitor" [ (rx, `In) ] (fun () ->
      let heard = chan ~to_host:true "heard" and heard_sizes = chan ~to_host:true "heard_sizes" in
      let size = var "size" 2 and w = var "w" 16 in
      let gap = quiet rx (us 1250) in
      let rxc = dali_coder ~idle:Released ~start_on:Fall ~resync:Fall () in
      let byte = Word { v = K 0; n = K 8; drive = false; read = true; check = `No; rep = false; last = false; raw = false } in
      [ { tr_name = "listen";
          blocks =
            [ { name = "init"; body = [ Config (rx, rxc) ] };
              { name = "frame";
                body =
                  [ Set (size, K 0); Put (rx, Word { v = K 0; n = K 1; drive = false; read = true; check = `No; rep = false; last = false; raw = false }, None);
                    Put (rx, byte, None); Get (rx, w, 1); Abort (`Cond gap) ] };
              { name = "byte";
                body =
                  [ Put (rx, byte, None);
                    Wait ([ (Result rx, None); (Fired gap, Some "fin") ], None); Get (rx, w, 8);
                    If (Op (Ne, R size, K 3), [ Push (heard, R w); Set (size, Op (Add, R size, K 1)) ], []);
                    Goto "byte" ] };
              { name = "fin"; body = [ Abort (`Port rx); Push (heard_sizes, R size); Goto "frame" ] } ] } ])

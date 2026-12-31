(* dsl/fanout/dali.ml (DALI application controller and bus monitor,
   IEC 62386-101) in the core. Host names as the old processes':
   controller: param priority, FIFOs commands (from the host, 27 bits:
   two words, low first, Core.Host) / answers, pins dali_tx (push-pull,
   high at rest) / dali_rx, transaction control, fail Bus_power_down 0;
   monitor: FIFOs heard / heard_sizes, pin dali_rx, transaction listen.

   The line: bi-phase (1 = low then high, two cells a bit), Te a cell,
   MSB first. No line coder: the ports move NRZ cells, and the bi-phase is
   a table (bit -> a word of 16 sub-cells of Te / 8, exact on the Te grid)
   on the way out and a word's even cells (cells of 25008, read half way
   through each) on the way in, so the board
   needs no coder (runs at package C). dali_tx's port reads dali_rx back
   (read_from) for the monitored forward frame (check Mon: a difference
   is flag mis). A received frame: the thread waits for the start fall,
   then puts the cell words (no start_on: each queued word would re-arm
   on the next edge; no resync, so drift tolerance is the half cell).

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
(* the sent line: sub-cells of Te / 8 (3125: within the port's 12-bit
   timer, no tick, so every edge on the Te grid); a word of 16 is a bit *)
let sub_a = 1562 and sub_b = 1563
let ok = 0 and no_answer = 1 and garbled = 2 and not_sent = 3
let bus_power_down = 0

(* the line as cells: NRZ at the cell rate, MSB (the first cell) first *)
let cell_coder ?read_from ?resync ~idle () = coder ~msb:true ~idle ?read_from ?resync (rate (K cell_a) (K cell_b))

(* bi-phase in cells (read): a bit b is the cells (not b, b); a byte is
   16 cells, its bit j at cells 2j (b) and 2j + 1 (not b); the start bit
   (a 1) the 2 cells 01. A byte is a word's even cells (GAP: a cell pair
   that is not bi-phase is not reported, as the old reader's) *)
let start_cells = 0b01
(* a bit in sub-cells, MSB (the first) first: 1 = 8 low then 8 high *)
let bit_subs = [| 0xFF00; 0x00FF |]
let byte_of w = List.fold_left (fun a j -> Op (Or, a, Op (Shl, Ext (w, 2 * j, 1), K j))) (Ext (w, 0, 1)) [ 1; 2; 3; 4; 5; 6; 7 ]
let read_cells ?(last = false) n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last; raw = false; alt = false }

(* no edge for [t] cycles (now included) *)
let quiet p t = entry (Spin p) ~mode:(Held (t - 1)) (fun a a' _ _ -> a = a')
let held_level p ~level t = entry (Spin p) ~mode:(Held (t - 1)) (fun a _ _ _ -> a = level)

let controller () =
  let tx = pin "dali_tx" and rx = pin "dali_rx" in
  proc "controller" [ (tx, `Out); (rx, `In) ] (fun () ->
      let priority = param "priority" 3 in
      let commands = chan ~depth:32 ~to_host:false "commands" and answers = chan ~to_host:true "answers" in
      let lo = result "lo" 16 and w1 = var "w1" 16 and answer = result "answer" 8 and collisions = result "collisions" 3 and second = result "second" 1 in
      let st = var "st" 2 and w = var "w" 16 in
      let falls_rx = falls rx in
      (* 101 8.x: inside a frame the bus never holds a level for more than a bit *)
      let gap = quiet rx (us 1250) in
      let rx_high = is_high rx in
      (* a bus held low 10 ms is going down (the rest of 500 ms in the handler) *)
      let low10 = held_level rx ~level:false (ms 10) in
      let txc = coder ~msb:true ~idle:High ~read_from:rx (rate (K sub_a) (K sub_b)) in
      let rxc = cell_coder ~idle:Released () in
      let mon ?(last = true) v n = Word { v; n = K n; drive = true; read = true; check = `Mon; rep = false; last; raw = false; alt = false } in
      let bt = table "bit_subs" bit_subs in
      let s = var "s" 16 and n = var "n" 5 and ph = var "ph" 1 in
      let bit_word ~last = Put (tx, mon ~last (Idx (bt, Ext (R s, 15, 1))) 16, None) in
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
      [ { tr_name = "control";
          blocks =
            [ { name = "init"; body = [ Config (tx, txc); Config (rx, rxc); arm [] ] };
              { name = "Next";
                body = [ Pop (commands, lo); Pop (commands, w1); Set (answer, K 0); Set (collisions, K 0); Set (second, K 0) ] };
              { name = "Settle"; body = arm [] :: settle_wait ~again:"Settle" };
              (* the frame: start + [hi] + lo, monitored, a bit a word (one
                 queued ahead); a difference cuts it *)
              { name = "Send";
                body =
                  [ Abort (`Port tx); arm [ (Flag tx, "Collision") ];
                    Put (tx, mon ~last:false (K bit_subs.(1)) 16, None);
                    If (long, [ Set (s, Op (Shl, Ext (R w1, 0, 8), K 8)); Set (n, K 8); Set (ph, K 1) ], [ Set (s, R lo); Set (n, K 16); Set (ph, K 0) ]) ] };
              { name = "Bits";
                body =
                  [ If (Op (Eq, R n, K 0), [ Set (s, R lo); Set (n, K 16); Set (ph, K 0) ], []);
                    If (Op (And, Op (Eq, R n, K 1), Op (Eq, R ph, K 0)), [ Goto "Last" ], []);
                    bit_word ~last:false; Get (tx, w, 16);
                    Set (s, Op (Shl, R s, K 1)); Set (n, Op (Sub, R n, K 1)); Goto "Bits" ] };
              { name = "Last";
                body =
                  [ bit_word ~last:true; Get (tx, w, 16); Get (tx, w, 16);
                    arm [];
                    (* the frame's end: its last sub-cell after the read point *)
                    delay (sub_b + 8);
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
                  [ Abort (`Port rx); Abort (`Cond falls_rx);
                    Wait ([ (Fired falls_rx, None) ], Some (Within (ms 10), Some "No_answer")); arm [ (Level gap, "Broken") ];
                    Put (rx, read_cells 2, None); Put (rx, read_cells ~last:true 16, None);
                    Get (rx, w, 2);
                    If (Op (Ne, R w, K start_cells), [ Goto "Broken" ], []);
                    Get (rx, w, 16); arm []; Abort (`Port rx) (* its last half cell: nothing more to read *);
                    Set (answer, byte_of (R w));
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
                  [ arm []; Abort (`Port tx); delay (te - sub_a - 3 - 1); Put (tx, Seg { level = `Low; len = K 0 }, None); delay (us 1300 + 9);
                    (* the port idle again: its idle level, high *)
                    Abort (`Port tx);
                    Set (collisions, Op (Add, R collisions, K 1)); Set (second, K 0);
                    If (Op (Eq, R collisions, K 5), report not_sent, [ Goto "Settle" ]) ] };
              (* the bus low 10 ms: down if it stays low 500 ms; back up, settle again *)
              { name = "Down"; body = [ Abort (`Port tx); Wait ([ (Level rx_high, Some "Settle") ], Some (Within (ms 490), None)); End (Some bus_power_down) ] } ] } ])

(* every frame: its bytes (at most 3 pushed), then its size in bytes,
   saturating at 3 (the old 2-bit count). The line read as cells (NRZ at
   the cell rate, from the frame's first fall, re-timed by every fall: a
   Manchester fall is always a cell boundary): the start bit's 2 cells,
   then 16-cell words, one queued ahead, until the bus is quiet (gap: the
   word then running is dropped). A bit is its second cell (1 = low then
   high): a word's byte is its even cells. GAP: an [until] on the coder
   (ending the words at the quiet bus) is refused by compile/core (the
   RTL's lend: W3). *)
let monitor () =
  let rx = pin "dali_rx" in
  proc "monitor" [ (rx, `In) ] (fun () ->
      let heard = chan ~to_host:true "heard" and heard_sizes = chan ~to_host:true "heard_sizes" in
      let size = result "size" 2 and w = var "w" 16 in
      let gap = quiet rx (us 1250) in
      let rxc = cell_coder ~idle:Released () in
      let falls_rx = falls rx in
      let cells n = read_cells n and byte = byte_of (R w) in
      [ { tr_name = "listen";
          blocks =
            [ { name = "init"; body = [ Config (rx, rxc) ] };
              { name = "frame";
                body =
                  [ Set (size, K 0); Abort (`Cond falls_rx); Wait ([ (Fired falls_rx, None) ], None); Put (rx, cells 2, None);
                    Put (rx, Word { v = K 0; n = K 16; drive = false; read = true; check = `No; rep = true; last = false; raw = false; alt = false }, None);
                    Get (rx, w, 2); Abort (`Cond gap) ] };
              { name = "byte";
                body =
                  [ Wait ([ (Result rx, None); (Fired gap, Some "fin") ], None); Get (rx, w, 16);
                    If (Op (Ne, R size, K 3), [ Push (heard, byte); Set (size, Op (Add, R size, K 1)) ], []);
                    Goto "byte" ] };
              { name = "fin"; body = [ Abort (`Port rx); Push (heard_sizes, R size); Goto "frame" ] } ] } ])

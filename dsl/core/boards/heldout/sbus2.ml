(* Held-out set 3: a Futaba S.BUS2 telemetry sensor
   (docs/studies/heldout-3-src/sbus2.ml, its spec notes) in the core.
   Host names: param my_slot, FIFOs tele events, pins sb_rx sb_tx sb_oe,
   transaction serve; events Frame 0, Answered 1, Bad_end 2, Lost 3.

   100 kbaud 8E2 inverted, 600 cycles a bit: a character is Lib_async's
   char_word ~parity:`Even ~stop:2 (start 0, data, parity, stops 1)
   with its 12 bits inverted (one XOR each way). A frame after 1 ms of
   low wire: one repeating 12-bit read word from each start rise; 0F, 23
   bytes (each within 240 us: else Lost), the end byte 04 14 24 34 (the
   group). The slot: 2000 + 660 k us after the frame's end, the end
   byte's result (300 cycles before the end) the stamp; the deadlines
   chained (Lib_async.after, each under 2^15), the ID and the two value
   bytes put At it back to back, sb_oe high 3 characters At it. The read
   is stopped while answering (the wire is ours). *)
open Jscore
open Core
open Lib

let bit = 600
let us x = x * 60

let sbus2_sensor () =
  let sb_rx = pin "sb_rx" and sb_tx = pin "sb_tx" and sb_oe = pin "sb_oe" in
  proc "sbus2_sensor" [ (sb_rx, `In); (sb_tx, `Out); (sb_oe, `Out) ] (fun () ->
      let my_slot = param "my_slot" 5 and tele = chan ~to_host:false "tele" and events = chan ~to_host:true "events" in
      let w = var "w" 16 and raw = var "raw" 8 and n = var "n" 5 and value = var "value" 16 and id = var "id" 8 and t = var "t" 16 and j = var "j" 4 in
      let report e = Push (events, K e) in
      let idle = Lib_misc.held_long ~f:(fun a _ -> not a) (Spin sb_rx) (us 1000) in
      (* the next character: within 240 us, its first stop bit 0 on the wire *)
      let char =
        [ Wait ([ (Result sb_rx, None) ], Some (Within (us 240), Some "Lost")); Get (sb_rx, w, 12); Set (w, Op (Xor, R w, K 0xFFF));
          If (Op (Eq, Lib_async.char_stop ~parity:`Even w, K 0), [ Goto "Sync" ], []); Set (raw, Lib_async.char_data w) ]
      in
      let send ?last v = let cw, cn = Lib_async.char_word ~parity:`Even ~stop:2 v in Put (sb_tx, tx_word ?last (Op (Xor, cw, K 0xFFF)) cn, None) in
      let send_at v = let cw, cn = Lib_async.char_word ~parity:`Even ~stop:2 v in Put (sb_tx, tx_word (Op (Xor, cw, K 0xFFF)) cn, Some t) in
      let bitrev = List.fold_left (fun a i -> Op (Or, a, Op (Shl, Ext (R my_slot, i, 1), K (7 - i)))) (K 3) [ 0; 1; 2; 3; 4 ] in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init";
                body = [ Config (sb_rx, coder ~start_on:Rise (rate (K (bit / 2)) (K (bit / 2)))); Config (sb_tx, coder ~idle:Low (rate (K (bit / 2)) (K (bit / 2)))); Config (sb_oe, Lib_clocked.seg_pin ~idle:Low ()) ] };
              { name = "Sync"; body = [ Abort (`Port sb_rx); Wait ([ (Level idle, None) ], None); Put (sb_rx, rx_word ~rep:true 12, None); Get (sb_rx, w, 12); Set (w, Op (Xor, R w, K 0xFFF));
                  If (Op (Ne, Lib_async.char_data w, K 0x0F), [ Goto "Sync" ], []); Set (n, K 23) ] };
              { name = "Body"; body = char @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Body" ], []) ] };
              { name = "End";
                body =
                  [ Wait ([ (Result sb_rx, None) ], Some (Within (us 240), Some "Lost")); Get (sb_rx, w, 12); Stamp t; Abort (`Port sb_rx); Set (w, Op (Xor, R w, K 0xFFF));
                    If (Op (Eq, Lib_async.char_stop ~parity:`Even w, K 0), [ Goto "Sync" ], []); Set (raw, Lib_async.char_data w);
                    If (Op (Ne, Op (And, R raw, K 0xCF), K 0x04), [ report 2; Goto "Sync" ], []); report 0;
                    If (Op (Ne, Ext (R raw, 4, 2), Ext (R my_slot, 3, 2)), [ Goto "Sync" ], []);
                    If (Ev (Data tele), [ Pop (tele, value) ], []); Set (id, bitrev) ]
                  (* the frame's end (300 after the stamp) + 2000 us, then 660 us (two of 330) k times *)
                  @ Lib_async.after t (K (300 + us 500)) @ Lib_async.after t (K (us 500)) @ Lib_async.after t (K (us 500)) @ Lib_async.after t (K (us 500))
                  @ [ Set (j, Op (Shl, Ext (R my_slot, 0, 3), K 1)) ] };
              { name = "Slot"; body = [ If (Op (Ne, R j, K 0), Lib_async.after t (K (us 330)) @ [ Set (j, Op (Sub, R j, K 1)); Goto "Slot" ], []) ] };
              { name = "Answer";
                body =
                  (* the ID At t before sb_oe's segments (the second waits for room: till t) *)
                  [ send_at (R id); Put (sb_oe, Seg { level = `High; len = K (36 * bit) }, Some t); Put (sb_oe, Seg { level = `Low; len = K 0 }, None); send (Op (Shr, R value, K 8)); send ~last:true (Op (And, R value, K 0xFF)) (* the line idles after it *);
                  ]
                  @ Lib_async.after t (K (36 * bit)) @ [ report 1; Goto "Sync" ] };
              { name = "Lost"; body = [ report 3; Goto "Sync" ] } ] } ])

let all = [ ("sbus2_sensor", sbus2_sensor, []) ]

(* Held-out set 4: the DisplayPort AUX source (docs/studies/heldout-4-src/dpaux.ml,
   its spec notes) in the core. Host names: params comm addr (20 bits:
   addr, addr#1) len addr_only n_data, result rcount, FIFOs tx_data reply,
   pin aux (inout, released at rest); transaction transact; errors
   Timeout No_sync (0, 1).

   One port on aux. The request: a Manchester line (Linecoder.manchester:
   1 = low then high; cells of 1 UI, 30 cycles), MSB first; SYNC's 26
   zeros as bits, AUX_SYNC_END and STOP as raw words (cells 1100: the
   violation, which the old line could not send: its form was an NRZ
   half-bit line and a nibble table); the data bytes popped as they go
   (the queue keeps the grid; the old form popped them into a table
   first).
   The reply within 400 us of the STOP's end; its sync end found by
   timing the high phases exactly (the port in Edges timing: a high of
   over 1.5 UI ends the SYNC), the data read from its first cell (At the
   sync end's fall + the measured 2 UI: the replier's UI may be 0.4 to 0.6
   us) by a repeating Manchester read word of 8 bits that every edge
   re-times (resync), ended by the line high for 3 us (until): a word cut
   short (STOP's cells) is told by its count (core.ml until count). *)
open Jscore
open Core
open Lib

let ui = 30
let timeout = 0 and no_sync = 1

let dp_source () =
  let aux = pin "aux" in
  proc "dp_source" [ (aux, `Io) ] (fun () ->
      let comm = param "comm" 4 and addr = Lib_async.param32 "addr" and len = param "len" 8 and addr_only = param "addr_only" 1 and n_data = param "n_data" 5 in
      let rcount = result "rcount" 5 in
      let tx_data = chan ~to_host:false ~depth:16 "tx_data" and reply = chan ~to_host:true ~depth:32 "reply" in
      let tb = var "tb" 8 and nd = var "nd" 5 and t1 = var "t1" 16 and t2 = var "t2" 16 and h = var "h" 16 and w = var "w" 16 in
      let fall = falls aux and quiet = stable_for (is_high aux) 180 in
      let tx = coder ~idle:Released ~msb:true ~code:Linecoder.manchester (rate (K (ui / 2)) (K (ui - (ui / 2)))) in
      let rx = coder ~idle:Released ~msb:true ~resync:Both ~until:quiet ~code:Linecoder.manchester (rate (K (ui / 2)) (K (ui - (ui / 2)))) in
      let raw4 ?(last = false) v = Word { v = K v; n = K 4; drive = true; read = false; check = `No; rep = false; last; raw = true; alt = false } in
      let byte v = Put (aux, tx_word v 8, None) in
      [ { tr_name = "transact";
          blocks =
            [ { name = "go";
                body =
                  [ Config (aux, tx); Set (nd, R n_data); Set (rcount, K 0);
                    (* 10 pre-charge + 16 SYNC zeros, AUX_SYNC_END *)
                    Put (aux, tx_word (K 0) 16, None); Put (aux, tx_word (K 0) 10, None); Put (aux, raw4 0b1100, None);
                    byte (Op (Or, R comm <<: 4, Ext (R addr.hi, 0, 4))); byte (Ext (R addr.lo, 8, 8)); byte (Ext (R addr.lo, 0, 8));
                    If (R addr_only, [], [ byte (R len) ]) ] };
              { name = "data"; body = [ If (R nd ==: K 0, [ Goto "stop" ], []); Pop (tx_data, tb); byte (R tb); Set (nd, R nd -: K 1); Goto "data" ] };
              { name = "stop"; body = (Put (aux, raw4 ~last:true 0b1100, None) :: Lib_misc.sent aux `Released) @ [ Abort (`Cond fall); Wait ([ (Fired fall, None) ], Some (Within 24_000, Some "timeout")); Config (aux, Lib_misc.edges Both) ] };
              (* the reply's SYNC: a high over 1.5 UI ends it (each phase within 4 us) *)
              { name = "hunt";
                body = [ Wait ([ (Result aux, None) ], Some (Within 240, Some "nosync")); Get (aux, t1, 16); Wait ([ (Result aux, None) ], Some (Within 240, Some "nosync")); Get (aux, t2, 16);
                         Set (h, R t2 -: R t1); If (Op (Ltu, R h, K (3 * ui / 2 + 1)), [ Goto "hunt" ], []) ] };
              { name = "got";
                body =
                  [ (* t1 is a rise, t2 its fall: Edges takes both, in order; data from t2 + 2 UI (h) *)
                    Abort (`Port aux); Config (aux, rx); Set (t2, R t2 +: R h); Put (aux, Word { v = K 0; n = K 8; drive = false; read = true; check = `No; rep = true; last = false; raw = false; alt = false }, Some t2) ] };
              { name = "rx"; body = [ Wait ([ (Result aux, Some "take"); (Level quiet, Some "fin") ], None) ] };
              { name = "take"; body = [ Get (aux, w, 16); If (Ext (R w, 8, 1), [ Push (reply, Ext (R w, 0, 8)); Set (rcount, R rcount +: K 1) ], []); Goto "rx" ] };
              { name = "fin"; body = [ Abort (`Port aux); End None ] };
              { name = "timeout"; body = [ End (Some timeout) ] };
              { name = "nosync"; body = [ Abort (`Port aux); End (Some no_sync) ] } ] } ])

let all = [ ("dp_source", dp_source, []) ]

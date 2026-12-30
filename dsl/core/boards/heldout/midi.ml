(* Held-out set 3: MIDI OUT / IN with running status
   (docs/studies/heldout-3-src/midi.ml, its spec notes) in the core.
   Host names: midi_tx FIFOs tx_msgs tx_rt, pin midi_out, transaction
   transmit; midi_rx FIFOs rx_msgs (24 bits: 2 words, low first) rx_rt
   rx_errors, pin midi_in, transaction receive_loop.

   31250 baud = 1920 cycles a bit, 8N1. OUT: each character read back
   (its stop bit's read), so the next is chosen at the character's end
   and queued behind it (a realtime byte goes at the next boundary).
   IN: one repeating 10-bit read word, started at each start fall. *)
open Jscore
open Core
open Lib

let bit = 1920

let midi_tx () =
  let midi_out = pin "midi_out" in
  proc "midi_tx" [ (midi_out, `Out) ] (fun () ->
      let tx_msgs = chan ~depth:64 ~to_host:false "tx_msgs" and tx_rt = chan ~depth:8 ~to_host:false "tx_rt" in
      let tb = var "tb" 8 and last = var "last" 8 and w = var "w" 16 in
      let c, n = Lib_async.char_word (R tb) in
      let send_b = [ Put (midi_out, Lib_clocked.xfer_word ~last:true c n, None); Get (midi_out, w, n) ] in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "init"; body = [ Config (midi_out, coder ~idle:High (rate (K (bit / 2)) (K (bit / 2)))); Set (last, K 0) ] };
              { name = "loop";
                body =
                  [ Wait ([ (Data tx_rt, None); (Data tx_msgs, None) ], None);
                    If (Ev (Data tx_rt), (Pop (tx_rt, tb) :: send_b) @ [ Goto "loop" ], []);
                    Pop (tx_msgs, tb);
                    If (Op (Ltu, R tb, K 0x80), send_b,
                      [ If (Op (Geu, R tb, K 0xF8), send_b,
                          [ If (Op (Geu, R tb, K 0xF0), Set (last, K 0) :: send_b,
                              [ If (Op (Ne, R tb, R last), Set (last, R tb) :: send_b, []) ]) ]) ]);
                    Goto "loop" ] } ] } ])

let midi_rx () =
  let midi_in = pin "midi_in" in
  proc "midi_rx" [ (midi_in, `In) ] (fun () ->
      let rx_msgs = chan ~to_host:true "rx_msgs" and rx_rt = chan ~depth:8 ~to_host:true "rx_rt" and rx_errors = chan ~to_host:true "rx_errors" in
      let w = var "w" 16 and rb = var "rb" 8 and st = var "st" 8 and need = var "need" 2 and have = var "have" 1 and d1 = var "d1" 8 and common = var "common" 1 in
      let msg a b c = [ Push (rx_msgs, Op (Or, Op (Shl, b, K 8), c)); Push (rx_msgs, a) ] in
      let complete = [ Set (have, K 0); If (R common, [ Set (st, K 0) ], []) ] in
      [ { tr_name = "receive_loop";
          blocks =
            [ { name = "init"; body = [ Config (midi_in, coder ~start_on:Fall (rate (K (bit / 2)) (K (bit / 2)))); Set (st, K 0); Put (midi_in, rx_word ~rep:true 10, None) ] };
              { name = "Rx";
                body =
                  [ Get (midi_in, w, 10); Set (rb, Lib_async.char_data w);
                    If (Op (Eq, Lib_async.char_stop w, K 0), [ Push (rx_errors, R rb); Set (st, K 0); Goto "Rx" ], []);
                    If (Op (Geu, R rb, K 0xF8), [ Push (rx_rt, R rb); Goto "Rx" ], []);
                    If (Op (Geu, R rb, K 0xF0),
                      [ Set (st, R rb); Set (have, K 0); Set (common, K 1);
                        If (Op (Or, Op (Eq, R rb, K 0xF1), Op (Eq, R rb, K 0xF3)), [ Set (need, K 1) ],
                          [ If (Op (Eq, R rb, K 0xF2), [ Set (need, K 2) ],
                              (Set (need, K 0) :: msg (R rb) (K 0) (K 0)) @ [ If (Op (Ne, R rb, K 0xF0), [ Set (st, K 0) ], []) ]) ]);
                        Goto "Rx" ], []);
                    If (Op (Geu, R rb, K 0x80),
                      [ Set (st, R rb); Set (have, K 0); Set (common, K 0);
                        If (Op (Eq, Ext (R rb, 5, 3), K 0b110), [ Set (need, K 1) ], [ Set (need, K 2) ]); Goto "Rx" ], []);
                    (* a data byte *)
                    If (Op (Eq, R st, K 0xF0), msg (R st) (R rb) (K 0) @ [ Goto "Rx" ], []);
                    If (Op (Ne, R st, K 0),
                      [ If (R have, msg (R st) (R d1) (R rb) @ complete,
                          [ If (Op (Eq, R need, K 1), msg (R st) (R rb) (K 0) @ complete, [ Set (d1, R rb); Set (have, K 1) ]) ]) ], []);
                    Goto "Rx" ] } ] } ])

let all = [ ("midi_tx", midi_tx, []); ("midi_rx", midi_rx, []) ]

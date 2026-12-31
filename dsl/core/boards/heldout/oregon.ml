(* Held-out set 3: Oregon Scientific v2.1 at the OOK level, a transmitter
   and a receiver (docs/studies/heldout-3-src/oregon.ml, its spec notes)
   in the core. Host names: oregon_tx param tx_len, FIFO tx_nibs, pin
   rf_out, transaction send_msg; oregon_rx param rx_len, FIFO rx_nibs
   (kind(2) 00 nib(4): 0 nibble, 0x40 end ok, 0x80 bad checksum, 0xC0 bad
   doubling, then Fail 0), pin rf_in, transaction receive_msg.

   A Manchester bit 58592 cycles, two cells of 29296 (a multiple of 16:
   the port's tick); each data bit d sent as the Manchester bits ~d d.
   Sender: Linecoder's manchester (IEEE: 1 = low then high), preamble
   0xAAAA 0xAAAA, sync 0x99, each nibble's 8 Manchester bits worked out in
   the thread, the checksum (the nibbles' 8-bit sum, low nibble first).
   Receiver: the line read as NRZ cells (compile/core hunts only on codes
   of one cell a bit, set3.md), resynced on both edges (a sensor's clock
   is off by a few %); a 16-cell word hunts the sync's cells (its
   result the first nibble's cells after them), then one
   16-cell word a nibble (cells d ~d ~d d a bit, LSB first), each put
   before the one before is taken (the grid goes on; one word past the
   message, aborted). *)
open Jscore
open Core
open Lib

let ca = 14_640 and cb = 14_656 (* a cell, 29296: two phases of the tick *)

let oregon_tx () =
  let rf_out = pin "rf_out" in
  proc "oregon_tx" [ (rf_out, `Out) ] (fun () ->
      let tx_len = param "tx_len" 5 and tx_nibs = chan ~to_host:false "tx_nibs" in
      let nib = var "nib" 4 and sum = var "sum" 8 and k = var "k" 5 and s = var "s" 8 and m = var "m" 8 in
      (* a nibble's Manchester bits, wire order from bit 0: ~n0 n0 ~n1 n1 .. *)
      let dbl v =
        [ Set (s, Op (Or, Op (Or, Op (And, v, K 1), Op (Shl, Op (And, v, K 2), K 1)), Op (Or, Op (Shl, Op (And, v, K 4), K 2), Op (Shl, Op (And, v, K 8), K 3))));
          Set (m, Op (Or, Op (Shl, R s, K 1), Op (Xor, R s, K 0x55))) ]
      in
      let send ?last () = Put (rf_out, tx_word ?last (R m) 8, None) in
      [ { tr_name = "send_msg";
          blocks =
            [ { name = "init";
                body =
                  [ Config (rf_out, coder ~idle:Low ~code:Linecoder.manchester (rate (K ca) (K cb))); Set (sum, K 0); Set (k, R tx_len);
                    Put (rf_out, tx_word (K 0xAAAA) 16, None); Put (rf_out, tx_word (K 0xAAAA) 16, None); Put (rf_out, tx_word (K 0x99) 8, None) ] };
              { name = "Nibble";
                body = [ Pop (tx_nibs, nib); Set (sum, Op (Add, R sum, R nib)) ] @ dbl (R nib) @ [ send (); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Nibble" ], []) ] };
              { name = "Check"; body = dbl (Op (And, R sum, K 15)) @ [ send () ] @ dbl (Op (Shr, R sum, K 4)) @ [ send ~last:true (); End None ] } ] } ])

(* the sync nibble's 16 cells (Manchester 1 0 0 1 1 0 0 1), the first at
   bit 0: unique in idle (low) + the preamble + the sync *)
let sync_cells = 0x9696

let oregon_rx () =
  let rf_in = pin "rf_in" in
  proc "oregon_rx" [ (rf_in, `In) ] (fun () ->
      let rx_len = param "rx_len" 5 and rx_nibs = chan ~depth:20 ~to_host:true "rx_nibs" in
      let w = var "w" 16 and rn = var "rn" 4 and rsum = var "rsum" 8 and csum = var "csum" 8 and rlen2 = var "rlen2" 5 and ri = var "ri" 5 in
      let hunt = Word { v = K sync_cells; n = K 16; drive = false; read = true; check = `No; rep = false; last = false; raw = false; alt = false } in
      let cell i = Op (Shl, Ext (R w, (4 * i) + 3, 1), K i) in
      [ { tr_name = "receive_msg";
          blocks =
            [ { name = "init";
                body =
                  [ Config (rf_in, coder ~hunt:true ~resync:Both (rate (K ca) (K cb))); Set (rsum, K 0); Set (csum, K 0); Set (ri, K 0); Set (rlen2, Op (Sub, R rx_len, K 2));
                    (* the hunting word's result: the 16 cells after the sync, the first nibble *)
                    Put (rf_in, hunt, None) ] };
              { name = "Decode";
                body =
                  [ Put (rf_in, rx_word 16, None); Get (rf_in, w, 16);
                    Set (rn, Op (Or, Op (Or, cell 0, cell 1), Op (Or, cell 2, cell 3)));
                    (* each bit's two copies: cells 1 and 3 differ *)
                    If (Op (Ne, Op (And, Op (Xor, R w, Op (Shr, R w, K 2)), K 0x2222), K 0x2222), [ Abort (`Port rf_in); Push (rx_nibs, Op (Or, R rn, K 0xC0)); End (Some 0) ], []);
                    Push (rx_nibs, R rn);
                    If (Op (Ltu, R ri, R rlen2), [ Set (rsum, Op (Add, R rsum, R rn)) ], [ Set (csum, Op (Or, Op (Shl, R rn, K 4), Op (Shr, R csum, K 4))) ]);
                    Set (ri, Op (Add, R ri, K 1)); If (Op (Ne, R ri, R rx_len), [ Goto "Decode" ], []) ] };
              { name = "Check"; body = [ Abort (`Port rf_in); If (Op (Eq, R csum, R rsum), [ Push (rx_nibs, K 0x40) ], [ Push (rx_nibs, K 0x80) ]) ] } ] } ])

let all = [ ("oregon_tx", oregon_tx, []); ("oregon_rx", oregon_rx, []) ]

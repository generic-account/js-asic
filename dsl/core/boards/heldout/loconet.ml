(* Held-out set 4: the LocoNet node (docs/studies/heldout-4-src/loconet.ml,
   its spec notes) in the core. Host names: FIFOs rx_data rx_status
   (loconet_rx), tx_q tx_done, param backoff (20 bits: backoff, backoff#1)
   (loconet_tx), pin lnet (open drain, both); transactions receive_loop,
   transmit.

   Two processes on the one wire. A chip pin is one port (Core.Wiring), so
   the transmitter owns it (an od line of 3600-cycle bits, each character
   a monitored word: Word check `Mon sets the port's mis flag on an echo
   difference) and the receiver reads it without a port: a UART in
   software (Lib_misc.soft_char), the message parsed byte by byte
   (the old form read the whole message as one frame of up to 7 streams).
   CSMA: the line high for the run-time backoff (20 bits: past the 16-bit
   times, so the library's 32-bit clock, Lib_async.wait_until, its wait
   restarted by a low level). Collision: an On on the port's flag cuts the
   send: the port stops, and the line is driven low at once (the
   colliding bit is low) to 15 bit times past the bit's end (the stamp
   in the On's target is the bit's middle, bench-found, + half a bit), then the backoff again and
   a retry of the same message (kept in a table: the old form popped the
   FIFO again). *)
open Jscore
open Core
open Lib

let bit = 3600
let break_bits = 15

let loconet_rx () =
  let ln = pin "lnet" in
  proc "loconet_rx" [ (ln, `In) ] (fun () ->
      let rx_data = chan ~to_host:true ~depth:32 "rx_data" and rx_status = chan ~to_host:true ~depth:8 "rx_status" in
      let t = var "t" 16 and w = var "w" 9 and n = var "n" 4 and b = var "b" 8 in
      let op = var "op" 8 and len = var "len" 7 and idx = var "idx" 7 and acc = var "acc" 8 in
      let fall = falls ln and high = is_high ln in
      [ { tr_name = "receive_loop";
          blocks =
            [ { name = "go"; body = [ Lib_misc.after_reset; Set (idx, K 0) ] };
            ]
            @ Lib_misc.soft_char ~name:"char" ~pin:ln ~fall ~t ~w ~n ~bit ~bits:9
            @ [
              (* a stop bit of 0 (a BREAK, a collision): drop the message, wait for mark *)
              { name = "byte"; body = [ If (Ext (R w, 8, 1), [], [ Set (idx, K 0); Wait ([ (Level high, None) ], None); Goto "char" ]); Set (b, Ext (R w, 0, 8)) ] };
              { name = "parse";
                body =
                  [ If (R idx ==: K 0,
                        [ (* an opcode (bit 7); a data byte with no opcode is ignored *)
                          If (Ext (R b, 7, 1), [], [ Goto "char" ]); Set (op, R b); Set (acc, Op (Xor, R b, K 0xFF));
                          If (Ext (R b, 5, 2) ==: K 0, [ Set (len, K 2) ], [ If (Ext (R b, 5, 2) ==: K 1, [ Set (len, K 4) ], [ Set (len, K 6) ]) ]);
                          Set (idx, K 1); Goto "char" ], []);
                    Set (acc, Op (Xor, R acc, R b)); Set (idx, R idx +: K 1);
                    If (Op (And, Ext (R op, 5, 2) ==: K 3, R idx ==: K 2), [ Set (len, Ext (R b, 0, 7)); Goto "char" ], []);
                    If (R idx <>: R len, [ Push (rx_data, R b); Goto "char" ], []);
                    (* the check byte: the XOR of the whole message is 0xFF (acc started at 0xFF) *)
                    Push (rx_status, Op (Or, Op (Or, Op (Eq, R acc, K 0) <<: 15, R len <<: 8), R op)); Set (idx, K 0); Goto "char" ] } ] } ])

let loconet_tx () =
  let ln = pin "lnet" in
  proc "loconet_tx" [ (ln, `Od) ] (fun () ->
      let backoff = Lib_async.param32 "backoff" and tx_q = chan ~to_host:false ~depth:32 "tx_q" and tx_done = chan ~to_host:true ~depth:8 "tx_done" in
      let buf = table "buf" (Array.make 16 0) in
      let op_t = var "op_t" 8 and cnt_t = var "cnt_t" 8 and rem_t = var "rem_t" 8 and var_t = var "var_t" 1 and i = var "i" 8 and acc = var "acc" 8 and v = var "v" 8 in
      let k = Lib_async.clock () and d = Lib_async.var32 "d" and t = var "t" 16 in
      let low = is_low ln and high = is_high ln in
      let c = Lib_async.code "go" in
      let e = Lib_async.emit c and l = Lib_async.label c in
      let char x = Put (ln, Word { v = fst (Lib_async.char_word x); n = K 10; drive = true; read = false; check = `Mon; rep = false; last = false; raw = false; alt = false }, None) in
      e ([ Config (ln, Lib_od.od_coder (rate (K (bit / 2)) (K (bit / 2)))) ] @ Lib_async.clock_start k);
      l "Next";
      e [ Pop (tx_q, op_t); Set (var_t, Ext (R op_t, 5, 2) ==: K 3);
          If (Ext (R op_t, 5, 2) ==: K 1, [ Set (rem_t, K 2) ], [ If (Ext (R op_t, 5, 2) ==: K 2, [ Set (rem_t, K 4) ], [ Set (rem_t, K 0) ]) ]);
          If (R var_t, [ Pop (tx_q, cnt_t); Set (rem_t, R cnt_t -: K 3) ], []); Set (i, K 0) ];
      l "fill";
      e [ If (R i ==: R rem_t, [ Goto "Try" ], []); Pop (tx_q, v); Store (buf, R i, R v); Set (i, R i +: K 1); Goto "fill" ];
      (* CSMA: mark for the backoff (a space restarts it) *)
      l "Try";
      e ([ Abort (`Port ln); Wait ([ (Level high, None) ], None) ] @ Lib_async.sync k @ Lib_async.add32 k d k.c backoff);
      Lib_async.wait_until c k [ (Level low, Some "Try") ] d ~expired:"send";
      l "send";
      e [ On [ (Flag ln, "Coll") ]; Set (acc, Op (Xor, R op_t, K 0xFF)); char (R op_t);
          If (R var_t, [ char (R cnt_t); Set (acc, Op (Xor, R acc, R cnt_t)) ], []); Set (i, K 0) ];
      l "data";
      e [ If (R i ==: R rem_t, [ Goto "check" ], []); Set (v, Idx (buf, R i)); char (R v); Set (acc, Op (Xor, R acc, R v)); Set (i, R i +: K 1); Goto "data" ];
      l "check";
      e ((char (R acc) :: Lib_misc.sent ln `Released) @ [ On []; Push (tx_done, K 1); Goto "Next" ]);
      (* the echo differed (at a bit's read, its middle): stop; the BREAK
         from the bit's end *)
      (* the BREAK's end waited for by time (two At_t steps, each under 2^15
         ahead) before [sent]: its hold segment, put while the BREAK runs,
         ended it at once (bench-found: the low ran 6 bits, not 15) *)
      l "Coll";
      let brk = (bit / 2) + (break_bits * bit) - 16 in
      e ([ Stamp t; Abort (`Port ln); Set (t, R t +: K 16); Put (ln, Seg { level = `Low; len = K brk }, Some t) ]
        @ Lib_async.after t (K (brk / 2)) @ Lib_async.after t (K (brk - (brk / 2))) @ [ Wait ([], Some (At_t t, None)) ]
        @ Lib_misc.sent ln `Released @ [ Push (tx_done, K 2); Goto "Try" ]);
      [ { tr_name = "transmit"; blocks = Lib_async.blocks c } ])

let all = [ ("loconet_rx", loconet_rx, []); ("loconet_tx", loconet_tx, []) ]

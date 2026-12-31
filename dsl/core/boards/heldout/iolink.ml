(* Held-out set 2: IO-Link (SDCI) master, COM3, and its bench device
   (docs/studies/heldout-2-src/iolink.ml, its spec notes) in the core.
   Host names as the old processes: iolink_master (params mtype m_n d_n
   cycle_time t_reply (24 bits: 2 words each), FIFOs msg / reply, results
   rate min_cycle, pins txd en rxd, transactions establish / cyclic;
   fails No_response 0, Frame_error 1, Checksum_error 2, Underrun 3,
   Bad_length 4); iolink_device (params dev_bitc dev_m_n dev_d_n
   min_cycle_time, FIFOs pd_in / got, pins dtx den drx, transaction
   device).

   Characters 8E1 (11-bit words); the rate a Config per COM (COM3 260
   cycles a bit: 130 + 130; COM2 781 + 782; COM1 6256 + 6240, the
   tick's multiples of 16: -0.03 %). A receive is a repeating word from
   each start bit's fall. The transmitter reads its own line (read_from
   the receive pin) in its last character, so EN drops (and the receiver
   re-arms) at that character's stop read, as the old process's steps
   after a send. The 24-bit times (t_reply, the cycle) are deadlines on
   Lib_async's 32-bit clock; the checksum's 8 -> 6 compression is six
   parities. *)
open Jscore
open Core
open Lib

let com3 = (130, 130) and com2 = (781, 782) and com1 = (6256, 6240)
let line ?start_on ?read_from (a, b) = coder ~idle:High ?start_on ?read_from (rate (K a) (K b))
let charw v = fst (Lib_async.char_word ~parity:`Even v)
let data w = Ext (w, 1, 8)
let char_ok w = Op (And, Op (Eq, Ext (w, 0, 1), K 0), Op (And, Op (Eq, Ext (w, 10, 1), K 1), Op (Xor, Par (Ext (w, 1, 9)), K 1)))
let txc p v = Put (p, tx_word (charw v) 11, None)
(* the last character: read back (its stop read ends the send) *)
let txc_last p v = Put (p, Word { v = charw v; n = K 11; drive = true; read = true; check = `No; rep = false; last = true; raw = false; alt = false }, None)

(* A.1.6: D5 = c7^c5^c3^c1, D4 = c6^c4^c2^c0, D3 = c7^c6, D2 = c5^c4, D1 = c3^c2, D0 = c1^c0 *)
let compress c =
  let p m = Par (Op (And, c, K m)) in
  Op (Or, Op (Or, Op (Shl, p 0xAA, K 5), Op (Shl, p 0x55, K 4)), Op (Or, Op (Or, Op (Shl, p 0xC0, K 3), Op (Shl, p 0x30, K 2)), Op (Or, Op (Shl, p 0x0C, K 1), p 0x03)))

let compress_k c =
  let b i = (c lsr i) land 1 in
  ((b 7 lxor b 5 lxor b 3 lxor b 1) lsl 5) lor ((b 6 lxor b 4 lxor b 2 lxor b 0) lsl 4) lor ((b 7 lxor b 6) lsl 3) lor ((b 5 lxor b 4) lsl 2) lor ((b 3 lxor b 2) lsl 1) lor (b 1 lxor b 0)

let seg p l = Put (p, Seg { level = l; len = K 0 }, None)

let iolink_master () =
  let txd = pin "txd" and en = pin "en" and rxd = pin "rxd" in
  proc "iolink_master" [ (txd, `Out); (en, `Out); (rxd, `In) ] (fun () ->
      let module A = Lib_async in
      let mtype = param "mtype" 2 and m_n = param "m_n" 4 and d_n = param "d_n" 4 in
      let cycle_time = A.param32 "cycle_time" and t_reply = A.param32 "t_reply" in
      let msg = chan ~to_host:false ~depth:64 "msg" and reply = chan ~to_host:true ~depth:64 "reply" in
      let rate_r = result "rate" 2 and min_cycle = result "min_cycle" 8 in
      let obuf = table "obuf" (Array.make 8 0) and rbuf = table "rbuf" (Array.make 8 0) in
      let mc = var "mc" 8 and ckt = var "ckt" 8 and acc = var "acc" 8 and w = var "w" 11 and i = var "i" 4 and r = var "r" 2 and nr = var "nr" 4 in
      let k = A.clock () and dl = A.var32 "dl" and c0 = A.var32 "c0" in
      let cfg r = If (Op (Eq, R r, K 1), [ Config (txd, line ~read_from:rxd com1); Config (rxd, line ~start_on:Fall com1) ],
                      [ If (Op (Eq, R r, K 2), [ Config (txd, line ~read_from:rxd com2); Config (rxd, line ~start_on:Fall com2) ],
                            [ Config (txd, line ~read_from:rxd com3); Config (rxd, line ~start_on:Fall com3) ]) ]) in
      (* the send's end: EN low, the receiver armed, the reply's deadline from here *)
      let sent = [ Get (txd, w, 11); seg en `Low; Abort (`Port rxd); Put (rxd, rx_word ~rep:true 11, None) ] @ A.clock_start k @ A.add32 k dl k.c t_reply in
      (* establish: WURQ, then COM3, COM2, COM1, each a TYPE_0 read of MinCycleTime *)
      let ce = A.code "e:go" in
      A.emit ce
        [ Config (en, coder ~idle:Low (rate (K 16) (K 16))); Config (txd, line ~read_from:rxd com3); Config (rxd, line ~start_on:Fall com3); Set (rate_r, K 0);
          If (Op (Eq, Pin rxd, K 1), [ seg txd `Low ], [ seg txd `High ]); seg en `High; delay 4800; seg txd `High; seg en `Low; delay 30_000; Set (r, K 3) ];
      A.label ce "e:Try";
      A.emit ce
        ([ cfg r; Set (mc, K 0xA2); Set (ckt, K (compress_k (0x52 lxor 0xA2))); seg en `High; delay 2; txc txd (R mc); txc_last txd (R ckt) ] @ sent @ [ Set (nr, K 0) ]);
      A.label ce "e:Rx";
      A.wait_until ce k [ (Result rxd, None) ] dl ~expired:"e:Next";
      A.emit ce [ Get (rxd, w, 11); If (char_ok (R w), [], [ Goto "e:Next" ]); Store (rbuf, R nr, data (R w)); Set (nr, Op (Add, R nr, K 1)); If (Op (Ne, R nr, K 2), [ Goto "e:Rx" ], []);
                  Set (acc, Op (Xor, Op (Xor, Idx (rbuf, K 0), Op (And, Idx (rbuf, K 1), K 0xC0)), K 0x52));
                  If (Op (Eq, Ext (Idx (rbuf, K 1), 0, 6), compress (R acc)), [ Set (rate_r, R r); Set (min_cycle, Idx (rbuf, K 0)); Abort (`Port rxd); End None ], []) ];
      (* T_DMT: 27 bit times, then the next rate *)
      A.label ce "e:Next";
      A.emit ce [ Abort (`Port rxd); If (Op (Eq, R r, K 3), [ delay (27 * 260) ], [ If (Op (Eq, R r, K 2), [ delay (27 * 1563) ], [ delay (27 * 12500) ]) ]);
                  Set (r, Op (Sub, R r, K 1)); If (Op (Ne, R r, K 0), [ Goto "e:Try" ], [ End (Some 0) ]) ];
      (* cyclic: one M-sequence every cycle_time *)
      let cc = A.code "c:go" in
      A.emit cc [ Config (en, coder ~idle:Low (rate (K 16) (K 16))); cfg rate_r; If (Op (Ltu, K 8, R m_n), [ End (Some 4) ], []) ];
      A.label cc "c:Cycle";
      A.emit cc
        (A.clock_start k @ A.copy32 c0 k.c
        @ [ If (Ev (Data msg), [], [ End (Some 3) ]); Pop (msg, mc); Set (acc, Op (Xor, Op (Xor, K 0x52, R mc), Op (Shl, R mtype, K 6))); Set (i, K 0) ]);
      A.label cc "c:Load";
      A.emit cc [ If (Op (Ltu, R i, R m_n), [ Pop (msg, w); Store (obuf, R i, R w); Set (acc, Op (Xor, R acc, R w)); Set (i, Op (Add, R i, K 1)); Goto "c:Load" ], []) ];
      A.emit cc [ Set (ckt, Op (Or, Op (Shl, R mtype, K 6), compress (R acc))); seg en `High; delay 2; txc txd (R mc); Set (i, K 0) ];
      A.emit cc [ If (Op (Eq, R m_n, K 0), [ txc_last txd (R ckt); Goto "c:Sent" ], [ txc txd (R ckt) ]) ];
      A.label cc "c:Out";
      A.emit cc (A.sync k @ [ Set (i, Op (Add, R i, K 1)); If (Op (Eq, R i, R m_n), [ txc_last txd (Idx (obuf, Op (Sub, R i, K 1))) ], [ txc txd (Idx (obuf, Op (Sub, R i, K 1))); Goto "c:Out" ]) ]);
      A.label cc "c:Sent";
      (* the reply's deadline on the cycle's clock: t_reply from here *)
      A.emit cc ([ Get (txd, w, 11); seg en `Low; Abort (`Port rxd); Put (rxd, rx_word ~rep:true 11, None) ] @ A.sync k @ A.add32 k dl k.c t_reply @ [ Set (nr, K 0); Set (acc, K 0x52) ]);
      A.label cc "c:Rx";
      A.wait_until cc k [ (Result rxd, None) ] dl ~expired:"c:Silent";
      A.emit cc
        [ Get (rxd, w, 11); If (char_ok (R w), [], [ End (Some 1) ]); Store (rbuf, R nr, data (R w)); Set (acc, Op (Xor, R acc, data (R w)));
          If (Op (Eq, R nr, R d_n), [], [ Set (nr, Op (Add, R nr, K 1)); Goto "c:Rx" ]);
          (* the CKS: its event and PD bits in the sum, its 6 checksum bits out *)
          Abort (`Port rxd); Set (acc, Op (Xor, R acc, Op (And, data (R w), K 0x3F)));
          If (Op (Eq, Ext (R w, 1, 6), compress (R acc)), [], [ End (Some 2) ]); Set (i, K 0) ];
      A.label cc "c:Push";
      A.emit cc [ Push (reply, Idx (rbuf, R i)); If (Op (Eq, R i, R d_n), [], [ Set (i, Op (Add, R i, K 1)); Goto "c:Push" ]) ];
      A.emit cc (A.add32 k dl c0 cycle_time);
      A.wait_until cc k [] dl ~expired:"c:Cycle";
      A.label cc "c:Silent";
      A.emit cc [ End (Some 0) ];
      [ { tr_name = "establish"; blocks = A.blocks ce }; { tr_name = "cyclic"; blocks = A.blocks cc } ])

let iolink_device () =
  let dtx = pin "dtx" and den = pin "den" and drx = pin "drx" in
  proc "iolink_device" [ (dtx, `Out); (den, `Out); (drx, `In) ] (fun () ->
      let dev_bitc = param "dev_bitc" 16 and dev_m_n = param "dev_m_n" 4 and dev_d_n = param "dev_d_n" 4 and min_cycle_time = param "min_cycle_time" 8 in
      let pd_in = chan ~to_host:false ~depth:64 "pd_in" and got = chan ~to_host:true ~depth:64 "got" in
      let buf = table "dbuf" (Array.make 10 0) and out = table "dout" (Array.make 8 0) in
      let w = var "w" 11 and ok = var "dok" 1 and acc = var "dacc" 8 and i = var "i" 4 and n = var "n" 4 and ts = var "ts" 16 and t = var "t" 16 and b = var "b" 8 in
      let lines = [ Config (dtx, coder ~idle:High ~read_from:drx (rate (Op (Shr, R dev_bitc, K 1)) (Op (Sub, R dev_bitc, Op (Shr, R dev_bitc, K 1))))); Config (drx, coder ~idle:High ~start_on:Fall (rate (Op (Shr, R dev_bitc, K 1)) (Op (Sub, R dev_bitc, Op (Shr, R dev_bitc, K 1))))) ] in
      (* [n] characters into buf, framing errors in ok *)
      let rx_chars l ~next =
        [ { name = l; body = [ Set (i, K 0); Set (ok, K 1); Abort (`Port drx); Put (drx, rx_word ~rep:true 11, None) ] };
          { name = l ^ "_c"; body = [ Get (drx, w, 11); Stamp ts; If (char_ok (R w), [], [ Set (ok, K 0) ]); Store (buf, R i, data (R w)); Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, R n), [ Goto (l ^ "_c") ], [ Abort (`Port drx); Goto next ]) ] } ]
      in
      (* t_A: one bit after the last stop read, DEN high, the characters, DEN low at the last's stop read *)
      let answer first rest =
        [ Set (t, Op (Add, R ts, R dev_bitc)); Wait ([], Some (At_t t, None)); seg den `High ] @ first @ rest @ [ Get (dtx, w, 11); seg den `Low ]
      in
      [ { tr_name = "device";
          blocks =
            [ { name = "go";
                body = require ~lo:200 ~hi:8190 dev_bitc 0 @ lines @ [ Config (den, coder ~idle:Low (rate (K 16) (K 16))); Set (n, K 2) ] } ]
            @ rx_chars "First" ~next:"Answer0"
            @ [ { name = "Answer0";
                  body =
                    [ Set (acc, Op (Xor, K 0x52, R min_cycle_time)) ]
                    @ answer [ txc dtx (R min_cycle_time) ] [ txc_last dtx (compress (R acc)) ] @ [ Set (n, Op (Add, R dev_m_n, K 2)) ] } ]
            @ rx_chars "Listen" ~next:"Check"
            @ [ { name = "Check"; body = [ Set (acc, Op (Xor, K 0x52, Op (And, Idx (buf, K 1), K 0xC0))); Set (i, K 0) ] };
                { name = "Sum"; body = [ If (Op (Eq, R i, R n), [], [ If (Op (Eq, R i, K 1), [], [ Set (acc, Op (Xor, R acc, Idx (buf, R i))) ]); Set (i, Op (Add, R i, K 1)); Goto "Sum" ]) ] };
                { name = "Got";
                  body =
                    [ If (Op (And, R ok, Op (Eq, Ext (Idx (buf, K 1), 0, 6), compress (R acc))), [], [ Goto "Listen" ]); Push (got, Idx (buf, K 0)); Set (i, K 2) ] };
                { name = "Got_l"; body = [ If (Op (Eq, R i, R n), [], [ Push (got, Idx (buf, R i)); Set (i, Op (Add, R i, K 1)); Goto "Got_l" ]) ] };
                { name = "Load"; body = [ Set (acc, K 0x52); Set (i, K 0) ] };
                { name = "Load_l"; body = [ If (Op (Eq, R i, R dev_d_n), [], [ Pop (pd_in, b); Store (out, R i, R b); Set (acc, Op (Xor, R acc, R b)); Set (i, Op (Add, R i, K 1)); Goto "Load_l" ]) ] };
                { name = "Answer"; body = [ Set (i, K 0); Set (t, Op (Add, R ts, R dev_bitc)); Wait ([], Some (At_t t, None)); seg den `High ] };
                { name = "Out"; body = [ If (Op (Eq, R i, R dev_d_n), [], [ txc dtx (Idx (out, R i)); Set (i, Op (Add, R i, K 1)); Goto "Out" ]) ] };
                { name = "Cks"; body = [ txc_last dtx (compress (R acc)); Get (dtx, w, 11); seg den `Low; Goto "Listen" ] } ] } ])

let all = [ ("iolink_master", iolink_master, []); ("iolink_device", iolink_device, []) ]

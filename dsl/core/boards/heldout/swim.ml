(* Held-out set 3: an STM8 SWIM host (docs/studies/heldout-3-src/swim.ml,
   its spec notes) in the core. Host names: params hs n address (24
   bits: two words, low first) retries, FIFOs wdata rdata, result
   sync_len, pins swim nrst (open drain), transactions connect srst_tr
   wotf_tr rotf_tr; fail codes No_sync 0, Bad_sync 1, No_ack 2, Nacked 3,
   Parity 4.

   One port on swim (open drain): our bits are segments, a low (2 or 20
   / 8 SWIM clocks: 15 or 150 / 60 cycles) and the bit's rest released
   (165 / 75 a bit), queued back to back from an exact first fall; the
   target's bits 1-bit read words started by their fall (start_on, each
   word re-armed), read 82 / 37 cycles after it (the old pulses line's
   read point; a 1's low ends before it). After a read, our next bit
   goes At its stamp + 90 (past the target's bit: the fall to fall at
   least a bit). The ACK timeout, 1 ms, a deadline on each wait for the
   target. A transaction ends with its segments done (onewire.ml's
   drain: two last releases, the second taken), so the next one's first
   fall is exact. Entry under NRST low; the sync pulse timed by two
   entry events (its fall, then the line high), stamped. *)
open Jscore
open Core
open Lib

let no_sync = 0 and bad_sync = 1 and no_ack = 2 and nacked = 3 and parity = 4
let ms n = n * 60_000
let after_read = 90

let swim_host () =
  let swim = pin "swim" and nrst = pin "nrst" in
  proc "swim_host" [ (swim, `Od); (nrst, `Od) ] (fun () ->
      let hs = param "hs" 1 and n = param "n" 8 and a_lo = param "address" 16 and a_hi = param (Host.name "address" 1) 8 and retries = param "retries" 4 in
      let wdata = chan ~depth:32 ~to_host:false "wdata" and rdata = chan ~depth:32 ~to_host:true "rdata" and sync_len = result "sync_len" 12 in
      let f = var "f" 16 and k = var "k" 4 and b = var "b" 8 and x = var "x" 1 and ack = var "ack" 1 and tries = var "tries" 4 and left = var "left" 8 in
      let t = var "t" 16 and t1 = var "t1" 16 and lo_long = var "lo_long" 8 and bit = var "bit" 8 and wn = var "wn" 8 and hdr = var "hdr" 1 and v = var "v" 16 in
      let fall = falls swim and high = is_high swim in
      let line ra = Lib_od.od_coder ~start_on:Fall (rate (K ra) (K 20)) in
      let seg pn level len at = Put (pn, Seg { level; len }, at) in
      let emit = Lib_async.emit and label = Lib_async.label and gensym = Lib_async.gensym in
      (* the speed: the read point, a 0's low, a bit *)
      let speed ~fast =
        if fast then [ Config (swim, line 37); Set (lo_long, K 60); Set (bit, K 75) ] else [ Config (swim, line 82); Set (lo_long, K 150); Set (bit, K 165) ]
      in
      let set_speed = [ If (R hs, speed ~fast:true, speed ~fast:false) ] in
      (* a bit from f's bit 15 (the first at t, the rest queued) *)
      let bit_segs at =
        [ If (Ext (R f, 15, 1), [ seg swim `Low (K 15) at; seg swim `Released (Op (Sub, R bit, K 15)) None ],
              [ seg swim `Low (R lo_long) at; seg swim `Released (Op (Sub, R bit, R lo_long)) None ]); Set (f, Op (Shl, R f, K 1)) ]
      in
      (* the frame in v (nb bits, MSB first) from t; the rest, then the
         target's ACK: t := its stamp + after_read *)
      let send_frame c nb =
        let l = gensym "bits" in
        emit c ([ Set (f, Op (Shl, R v, K (16 - nb))) ] @ bit_segs (Some t) @ [ Set (k, K (nb - 1)) ]);
        label c l;
        emit c (bit_segs None @ [ Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto l ], []) ])
      in
      let tmo = ref "" in
      let read_bit r = [ Wait ([ (Result swim, None) ], Some (Within (ms 1), Some !tmo)); Get (swim, r, 1) ] in
      let stamp_next = [ Stamp t; Set (t, Op (Add, R t, K after_read)) ] in
      (* a host frame (header 0, data, even parity) from [data], sent again on a NACK *)
      let host_frame c ~bits data =
        let l = gensym "frame" and ok = gensym "acked" in
        label c l;
        emit c [ Set (v, Op (Or, Op (Shl, data, K 1), Par data)) ];
        send_frame c (bits + 2);
        emit c ([ Put (swim, rx_word 1, None) ] @ read_bit ack @ stamp_next @ [ If (R ack, [ Set (tries, K 0); Goto ok ], []); If (Op (Eq, R tries, R retries), [ End (Some nacked) ], []); Set (tries, Op (Add, R tries, K 1)); Goto l ]);
        label c ok
      in
      let start c = emit c [ Set (tries, K 0); Stamp t; Set (t, Op (Add, R t, K 100)) ] in
      (* the transaction's end: our last segments done *)
      let finish c = emit c [ seg swim `Released (K 0) None; seg swim `Released (K 0) None; Wait ([ (Taken swim, None) ], None) ] in
      (* the command, N and the address *)
      let otf c cmd =
        host_frame c ~bits:3 (K cmd);
        List.iter (fun e -> host_frame c ~bits:8 e) [ R wn; Ext (R a_hi, 0, 8); Op (Shr, R a_lo, K 8); Ext (R a_lo, 0, 8) ];
        emit c [ Set (left, R wn) ]
      in
      let wotf c =
        let l = gensym "w" and d = gensym "wd" in
        otf c 0b010;
        label c l;
        emit c [ If (Op (Eq, R left, K 0), [ Goto d ], []); Pop (wdata, b); Set (left, Op (Sub, R left, K 1)) ];
        host_frame c ~bits:8 (R b);
        emit c [ Goto l ];
        label c d
      in
      (* ROTF: each byte from the target (header 1, 8 bits, parity); our
         ACK whether the header and parity held *)
      let rotf c =
        let l = gensym "r" and d = gensym "rd" and again = gensym "rb" in
        otf c 0b001;
        label c l;
        emit c [ If (Op (Eq, R left, K 0), [ Goto d ], []) ];
        label c again;
        emit c ([ Put (swim, rx_word ~rep:true 1, None) ] @ read_bit hdr @ [ Set (b, K 0); Set (k, K 8) ]);
        let lb = gensym "rbit" in
        label c lb;
        emit c (read_bit x @ [ Set (b, Op (Or, Op (Shl, R b, K 1), R x)); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto lb ], []) ]);
        emit c
          (read_bit x
          @ [ Abort (`Port swim) ] @ stamp_next
          @ [ Set (ack, Op (And, R hdr, Op (Eq, Par (R b), R x))); Set (f, Op (Shl, R ack, K 15)) ]
          @ bit_segs (Some t)
          @ [ If (R ack, [ Push (rdata, R b); Set (left, Op (Sub, R left, K 1)); Set (tries, K 0); Goto l ], []);
              If (Op (Eq, R tries, R retries), [ End (Some parity) ], []); Set (tries, Op (Add, R tries, K 1)); Goto again ]);
        label c d
      in
      let tr ?(ends = true) name pre body =
        let c = Lib_async.code (pre ^ "go") in
        tmo := pre ^ "Timeout";
        emit c [ delay 3 ];
        body c;
        if ends then (finish c; emit c [ End None ]);
        label c !tmo;
        emit c [ Abort (`Port swim); End (Some no_ack) ];
        { tr_name = name; blocks = Lib_async.blocks c }
      in
      let from_params c = emit c ([ Set (wn, R n) ] @ set_speed); start c in
      (* entry (UM0470 3.1) under NRST low: 4 pulses of 500 us, 4 of 250 us
         (low the old's t + 1), the sync's 16 us low; SWIM_CSR := the FIFO's
         byte (0xA0) at 0x7F80, low speed; NRST released, 1 ms *)
      let connect c =
        emit c ([ Config (nrst, Lib_od.seg_coder ()); seg nrst `Low (K 0) None ] @ speed ~fast:false @ [ delay 6000 ]);
        emit c (List.concat (List.init 4 (fun _ -> [ seg swim `Low (K 30001) None; seg swim `Released (K 29999) None ])));
        emit c (List.concat (List.init 3 (fun _ -> [ seg swim `Low (K 15001) None; seg swim `Released (K 14999) None ])));
        (* the last low taken: our falls are over *)
        emit c [ seg swim `Low (K 15001) None; seg swim `Released (K 0) None; delay 10; Abort (`Cond fall); Wait ([ (Fired fall, None) ], Some (Within (ms 1 + 16_200), Some "c:No_sync")); Stamp t1;
                 Wait ([ (Level high, None) ], Some (Within 6000, Some "c:Bad_sync")); Stamp t; Set (sync_len, Op (Sub, R t, R t1));
                 If (Op (Ltu, R sync_len, K 860), [ End (Some bad_sync) ], []); If (Op (Ltu, K 1060, R sync_len), [ End (Some bad_sync) ], []); delay 60;
                 Set (wn, K 1); Set (tries, K 0); Stamp t; Set (t, Op (Add, R t, K 100)) ];
        host_frame c ~bits:3 (K 0b010);
        List.iter (fun e -> host_frame c ~bits:8 e) [ R wn; K 0x00; K 0x7F; K 0x80 ];
        emit c [ Pop (wdata, b) ];
        host_frame c ~bits:8 (R b);
        finish c;
        emit c [ seg nrst `Released (K 0) None; delay (ms 1); End None ];
        label c "c:No_sync";
        emit c [ End (Some no_sync) ];
        label c "c:Bad_sync";
        emit c [ End (Some bad_sync) ]
      in
      [ tr ~ends:false "connect" "c:" connect;
        tr "srst_tr" "s:" (fun c -> from_params c; host_frame c ~bits:3 (K 0b000));
        tr "wotf_tr" "w:" (fun c -> from_params c; wotf c);
        tr "rotf_tr" "r:" (fun c -> from_params c; rotf c) ])

let all = [ ("swim_host", swim_host, []) ]

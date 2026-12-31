(* Held-out set 3: an STM8 SWIM host (docs/studies/heldout-3-src/swim.ml,
   its spec notes) in the core. Host names: params hs n address (24
   bits: two words, low first) retries, FIFOs wdata rdata, result
   sync_len, pins swim nrst (open drain), transactions connect srst_tr
   wotf_tr rotf_tr; fail codes No_sync 0, Bad_sync 1, No_ack 2, Nacked 3,
   Parity 4.

   One port on swim (open drain) at cells of 15 cycles (2 SWIM clocks):
   a bit is a word of cells, low then released, LSB first: low speed 11
   cells (a 0 10 low, a 1 1 low), high speed 5 (4 or 1 low); one item a
   bit, queued back to back from an exact first fall (constant lengths:
   the schedule check bounds a run-time one by its register). The
   target's bits: a 3-cell read word started by each fall (start_on; a
   repeating word each fall), its last cell read 37 cycles after the
   fall at both speeds (between a 1's low, 15, and a 0's, 60 or 150; the
   old read low speed at 82, its middle). After
   a read our next bit goes At its stamp + 125 (high speed 90, the schedule check's need at 8 slots; the read
   ends 45 after the fall, so fall to fall is a bit). The ACK timeout, 1 ms, a deadline on
   each wait for the target. A frame is a loop over a register (the
   command and the 4 header bytes one loop, its value by index); a
   transaction ends with its last bit done (onewire.ml's drain), so the
   next one's first fall is exact. Entry under NRST low (segments); the
   sync pulse timed by two entry events (its fall, the line high). *)
open Jscore
open Core
open Lib

let no_sync = 0 and bad_sync = 1 and no_ack = 2 and nacked = 3 and parity = 4
let ms n = n * 60_000
(* the read word ends 45 after the target's fall: a bit (165 / 75) from it *)
let after_read_ls = 125 and after_read_hs = 90

let swim_host () =
  let swim = pin "swim" and nrst = pin "nrst" in
  proc "swim_host" [ (swim, `Od); (nrst, `Od) ] (fun () ->
      let hs = param "hs" 1 and n = param "n" 8 and a_lo = param "address" 16 and a_hi = param (Host.name "address" 1) 8 and retries = param "retries" 4 in
      let wdata = chan ~depth:32 ~to_host:false "wdata" and rdata = chan ~depth:32 ~to_host:true "rdata" and sync_len = result "sync_len" 12 in
      let f = var "f" 16 and k = var "k" 3 and b = var "b" 8 and w = var "w" 16 and ack = var "ack" 1 and tries = var "tries" 4 and left = var "left" 8 and ret = var "ret" 1 in
      let t = var "t" 16 and t1 = var "t1" 16 and wn = var "wn" 8 and wal = var "wal" 16 and wah = var "wah" 8 and hdr = var "hdr" 1 and v = var "v" 8 in
      let fast = var "fast" 1 and j = var "j" 4 and fl = var "fl" 4 and cmd = var "cmd" 3 in
      let fall = falls swim and high = is_high swim in
      let emit = Lib_async.emit and label = Lib_async.label in
      let seg pn level len = Put (pn, Seg { level; len = K len }, None) in
      let low_speed = [ Set (fast, K 0) ] in
      let speed = [ Set (fast, R hs) ] in
      (* a bit from f's bit 15: its cell word (the first At t, the rest queued) *)
      let bit_word ?at () =
        let cw v n = Put (swim, Word { v = Op (Xor, K v, Op (And, Op (Sub, K 0, Ext (R f, 15, 1)), K (v lxor ((1 lsl n) - 2)))); n = K n; drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false }, at) in
        [ If (R fast, [ cw 0x10 5 ], [ cw 0x400 11 ]); Set (f, Op (Shl, R f, K 1)) ]
      in
      let rxw ~rep = Word { v = K 0; n = K 3; drive = false; read = true; check = `No; rep; last = not rep; raw = false; alt = false } in
      let stamp_next = [ Stamp t; If (R fast, [ Set (t, Op (Add, R t, K after_read_hs)) ], [ Set (t, Op (Add, R t, K after_read_ls)) ]) ] in
      let finish = [ seg swim `Released 0; seg swim `Released 0; Wait ([ (Taken swim, None) ], None) ] in
      (* a transaction's code, its labels prefixed p *)
      let tr name p ~pre ~nh ~data ~post =
        let c = Lib_async.code (p ^ "go") in
        let l s = p ^ s in
        let read_bit r = [ Wait ([ (Result swim, None) ], Some (Within (ms 1), Some (l "timeout"))); Get (swim, w, 3); Set (r, Ext (R w, 2, 1)) ] in
        emit c (delay 3 :: pre);
        (* the command (k 0) and, nh > 1, N @E @H @L *)
        emit c [ Set (k, K 0); Set (ret, K 0); Set (tries, K 0) ];
        label c (l "hdr");
        emit c
          [ If (Op (Eq, R k, K 0), [ Set (v, R cmd); Set (fl, K 5) ],
                [ Set (fl, K 10);
                  If (Op (Eq, R k, K 1), [ Set (v, R wn) ], [ If (Op (Eq, R k, K 2), [ Set (v, R wah) ], [ If (Op (Eq, R k, K 3), [ Set (v, Op (Shr, R wal, K 8)) ], [ Set (v, Ext (R wal, 0, 8)) ]) ]) ]) ]) ];
        (* the frame of v (fl bits: header 0, the data, its parity) from t,
           the target's ACK; sent again on a NACK; then back by ret *)
        label c (l "frame");
        emit c [ Set (f, Op (Or, Op (Shl, R v, K 1), Par (R v))); If (Op (Eq, R fl, K 5), [ Set (f, Op (Shl, R f, K 11)) ], [ Set (f, Op (Shl, R f, K 6)) ]) ];
        emit c (bit_word ~at:t () @ [ Set (j, Op (Sub, R fl, K 1)) ]);
        label c (l "bits");
        emit c (bit_word () @ [ Set (j, Op (Sub, R j, K 1)); If (Op (Ne, R j, K 0), [ Goto (l "bits") ], []) ]);
        emit c
          ([ Put (swim, rxw ~rep:false, None) ] @ read_bit ack @ stamp_next
          @ [ If (Op (Eq, R ack, K 0), [ If (Op (Eq, R tries, R retries), [ End (Some nacked) ], []); Set (tries, Op (Add, R tries, K 1)); Goto (l "frame") ], []);
              Set (tries, K 0); If (R ret, [ Goto (l "data") ], []);
              Set (k, Op (Add, R k, K 1)); If (Op (Ne, R k, K nh), [ Goto (l "hdr") ], []); Set (left, R wn); Set (ret, K 1) ]);
        label c (l "data");
        emit c (data ~l ~read_bit);
        label c (l "end");
        emit c (finish @ post);
        label c (l "timeout");
        emit c [ Abort (`Port swim); End (Some no_ack) ];
        { tr_name = name; blocks = Lib_async.blocks c }
      in
      (* WOTF's data: each byte popped once (sent again on a NACK) *)
      let wotf ~l ~read_bit:_ = [ If (Op (Eq, R left, K 0), [ Goto (l "end") ], []); Pop (wdata, b); Set (left, Op (Sub, R left, K 1)); Set (v, R b); Set (fl, K 10); Goto (l "frame") ] in
      (* ROTF's data: each byte from the target (header 1, 8 bits, parity),
         a bit at a time; our ACK whether the header and the parity held *)
      let rotf ~l ~read_bit =
        [ If (Op (Eq, R left, K 0), [ Goto (l "end") ], []); Put (swim, rxw ~rep:true, None) ]
        @ read_bit hdr @ [ Set (b, K 0) ]
        @ List.concat (List.init 8 (fun _ -> read_bit ack @ [ Set (b, Op (Or, Op (Shl, R b, K 1), R ack)) ]))
        @ read_bit ack
        @ [ Abort (`Port swim) ] @ stamp_next
        @ [ Set (ack, Op (And, R hdr, Op (Eq, Par (R b), R ack))); Set (f, Op (Shl, R ack, K 15)) ]
        @ bit_word ~at:t ()
        @ [ If (R ack, [ Push (rdata, R b); Set (left, Op (Sub, R left, K 1)); Set (tries, K 0); Goto (l "data") ], []);
            If (Op (Eq, R tries, R retries), [ End (Some parity) ], []); Set (tries, Op (Add, R tries, K 1)); Goto (l "data") ]
      in
      let srst ~l ~read_bit:_ = [ Goto (l "end") ] in
      let from_params cm = [ Set (wn, R n); Set (wal, R a_lo); Set (wah, R a_hi); Set (cmd, K cm) ] @ speed @ [ Stamp t; Set (t, Op (Add, R t, K 100)) ] in
      (* entry (UM0470 3.1) under NRST low: 4 pulses of 500 us, 4 of 250 us
         (low the old's t + 1), the target's sync, 16 us low; SWIM_CSR :=
         the FIFO's byte (0xA0) at 0x7F80, low speed (a WOTF of one
         byte); NRST released, 1 ms *)
      let entry =
        [ Config (swim, Lib_od.od_coder ~start_on:Fall (rate (K 7) (K 8))); Config (nrst, Lib_od.seg_coder ()); seg nrst `Low 0 ] @ low_speed @ [ delay 6000 ]
        @ List.concat (List.init 4 (fun _ -> [ seg swim `Low 30001; seg swim `Released 29999 ]))
        @ List.concat (List.init 3 (fun _ -> [ seg swim `Low 15001; seg swim `Released 14999 ]))
        (* the last low taken: our falls are over *)
        @ [ seg swim `Low 15001; seg swim `Released 0; seg swim `Released 0; Wait ([ (Taken swim, None) ], None); delay 10; Abort (`Cond fall); Wait ([ (Fired fall, None) ], Some (Within (ms 1 + 16_200), Some "c:no_sync")); Stamp t1;
            Wait ([ (Level high, None) ], Some (Within 6000, Some "c:bad_sync")); Stamp t; Set (sync_len, Op (Add, Op (Sub, R t, R t1), K 1)) (* the Level entry sees the rise 1 earlier than Fired the fall *);
            If (Op (Ltu, R sync_len, K 860), [ End (Some bad_sync) ], []); If (Op (Ltu, K 1060, R sync_len), [ End (Some bad_sync) ], []); delay 60;
            Set (wn, K 1); Set (wah, K 0); Set (wal, K 0x7F80); Set (cmd, K 0b010); Stamp t; Set (t, Op (Add, R t, K 100)) ]
      in
      let connect = tr "connect" "c:" ~pre:entry ~nh:5 ~data:wotf ~post:[ seg nrst `Released 0; delay (ms 1); End None ] in
      let connect = { connect with blocks = connect.blocks @ [ { name = "c:no_sync"; body = [ End (Some no_sync) ] }; { name = "c:bad_sync"; body = [ End (Some bad_sync) ] } ] } in
      let plain name p cm ~nh ~data = tr name p ~pre:(from_params cm) ~nh ~data ~post:[ End None ] in
      [ connect; plain "srst_tr" "s:" 0b000 ~nh:1 ~data:srst; plain "wotf_tr" "w:" 0b010 ~nh:5 ~data:wotf; plain "rotf_tr" "r:" 0b001 ~nh:5 ~data:rotf ])

let all = [ ("swim_host", swim_host, []) ]

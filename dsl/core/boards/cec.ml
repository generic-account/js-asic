(* dsl/fanout/cec.ml (HDMI CEC device: follows every message, ACKs those
   for my_addr, hands them and broadcasts to the host, sends the host's
   messages with arbitration on the initiator bits, ACK checks and
   retransmission) in the core. Host names as the old process: param
   my_addr, FIFOs outgoing (132 bits: blocks - 1, then 16 bytes, header
   first; Core.Host: 9 words, low first, so word 8 is blocks - 1 and the
   header is word 7's high byte), incoming (first, EOM, byte), sent (0
   acknowledged, 1 failed), pin cec (open drain), transaction device.

   One port, segments only: a bit is our fall at its start (At-timed),
   the release 0.6 ms (a 1) or 1.5 ms (a 0) later, the line read 1.05 ms
   after the fall, the next fall 2.4 ms after this one. Every time is
   from the bit's start [tb] (16-bit; the waits between at
   most [span] apart). A follower times each bit from the fall it sees (Fired,
   Stamp) and, to ACK, holds the line low to 1.5 ms. The sender reads back
   each bit: a 1 read as 0 is a lost arbitration in the initiator bits
   (it goes on as a follower) and a failure elsewhere (monitored). Signal
   free time (CEC 9.1: 3, 5, 7 bit periods): a loop of bit periods with
   no fall, from the line seen high. A message that stops (no fall 2.75
   ms after the last bit) is an On on a held entry. *)
open Jscore
open Core
open Lib

let us n = n * 60
let bit = us 2400 (* 144000 *)
let t_one = us 600 and t_zero = us 1500 and t_read = us 1050
let t_start = us 3700 and t_start_period = us 4500

(* At margin: a Put At t needs t - now in 5..4098 (above a late thread's lag) *)
let margin = 200

(* An At_t wait's target is at most [span] ahead of the wait before it
   (the RTL's T must be set less than 2^15 ahead: Bisa's T reached is
   time - T >= 0 as a signed 16-bit difference), so a longer wait goes
   through points [span] apart: [steps a b], the points after a before b *)
let span = 30_000
let rec steps a b = if b - a <= span then [] else (a + span) :: steps (a + span) b
(* the end of the signal free time in which a fall is not someone else's start (above the RTL's lag) *)
let deaf = 300
let k16 n = K (n land 0xFFFF)

let cec_device () =
  let cec = pin "cec" in
  proc "cec_device" [ (cec, `Od) ] (fun () ->
      let my_addr = param "my_addr" 4 in
      let outgoing = chan ~depth:9 ~to_host:false "outgoing" and incoming = chan ~to_host:true "incoming" and sent = chan ~to_host:true "sent" in
      let msg = table "message" (Array.make 9 0) in
      let w = var "w" 16 and tb = var "tb" 16 and v = var "v" 1 and acc = var "acc" 8 and cur = var "cur" 8 and n = var "n" 4 in
      let idx = var "idx" 4 and left = var "left" 4 and nfree = var "nfree" 3 and tries = var "tries" 3 in
      let pending = var "pending" 1 and sending = var "sending" 1 and byte = var "byte" 8 and eom = var "eom" 1 and first = var "first" 1 in
      let for_us = var "for_us" 1 and broadcast = var "broadcast" 1 and pull = var "pull" 1 in
      let falls_c = falls cec and high_c = is_high cec in
      let ended = entry (Spin cec) ~mode:(Held (us 2750 - 1)) (fun a _ _ _ -> a) in
      let seg lvl = Seg { level = lvl; len = K 0 } in
      (* to [ofs] cycles after the bit's start *)
      let wait_at ofs = [ Set (w, Op (Add, R tb, k16 ofs)); Wait ([], Some (At_t w, None)) ] in
      (* the same, cut short by a fall: someone else's start *)
      let wait_or_fall ofs = [ Set (w, Op (Add, R tb, k16 ofs)); Wait ([ (Fired falls_c, Some "Their_start") ], Some (At_t w, None)) ] in
      let put_at ofs lvl = wait_at (ofs - margin) @ [ Set (w, Op (Add, R w, K margin)); Put (cec, seg lvl, Some w) ] in
      (* from the wait at [a] *)
      let wait_to a b = List.concat_map wait_at (steps a b @ [ b ]) in
      let put_from a ofs lvl = List.concat_map wait_at (steps a (ofs - margin)) @ put_at ofs lvl in
      (* we send bit [b] from tb; v := the line at the read point *)
      let sbit b =
        put_at 0 `Low
        @ [ If (b, put_from 0 t_one `Released @ wait_to t_one t_read @ [ Set (v, Pin cec) ], wait_to 0 t_read @ [ Set (v, Pin cec) ] @ put_from t_read t_zero `Released);
            Abort (`Cond falls_c) ]
        (* the next bit's put_at 0 is span from here *)
        @ wait_to t_read (bit - span) @ [ Set (tb, Op (Add, R tb, k16 bit)) ]
      in
      (* a follower's bit from the fall it sees; [pull]: held low to 1.5 ms (a 0) *)
      let rbit ~ack =
        [ Wait ([ (Fired falls_c, None) ], None); Stamp tb ]
        @ (if ack then [ If (R pull, [ Put (cec, seg `Low, None) ], []) ] else [])
        @ wait_to 0 t_read @ [ Set (v, Pin cec); Abort (`Cond falls_c) ]
        @ if ack then [ If (R pull, put_from t_read t_zero `Released, []) ] else []
      in
      let one_bit = If (R sending, sbit (Ext (R cur, 7, 1)), rbit ~ack:false) in
      (* 8 bits MSB first from cur (sending) into acc; [arb]: the first 4 arbitrate *)
      let byte_loop l ~arb ~next =
        { name = l;
          body =
            [ one_bit;
              Set (acc, Op (Or, Op (Shl, R acc, K 1), R v));
              If
                ( Op (And, R sending, Op (And, Ext (R cur, 7, 1), Op (Xor, R v, K 1))),
                  (if arb then [ If (Op (Ltu, K 4, R n), [ Set (sending, K 0); Set (nfree, K 5) ], [ Goto "Failed" ]) ] else [ Goto "Failed" ]),
                  [] );
              Set (cur, Op (Shl, R cur, K 1));
              Set (n, Op (Sub, R n, K 1));
              If (Op (Ne, R n, K 0), [ Goto l ], [ Set (byte, R acc); Goto next ]) ] }
      in
      let start_byte = [ Set (n, K 8); Set (acc, K 0) ] in
      (* byte i of the message (0: the header): word 7 - i/2, the high byte if i is even *)
      let byte_i = Op (And, Op (Shr, Idx (msg, Op (Sub, K 7, Op (Shr, R idx, K 1))), Op (Shl, Op (Xor, Op (And, R idx, K 1), K 1), K 3)), K 0xFF) in
      let in_message = On [ (Level ended, "Ended") ] in
      let blocks =
        [ { name = "init"; body = [ Config (cec, coder ~od:true (rate (K 16) (K 16))); Set (pending, K 0); Set (nfree, K 5) ] };
          { name = "Idle";
            body =
              [ If (R pending, [ If (Op (Eq, Pin cec, K 0), [ Goto "Their_start" ], [ Goto "Waiting" ]) ], []);
                Abort (`Cond falls_c);
                Wait ([ (Fired falls_c, Some "Their_start"); (Data outgoing, None) ], None) ]
              (* the free time counts from the message's arrival, the line high since *)
              @ [ Stamp tb ]
              @ List.concat (List.init 9 (fun k -> [ Pop (outgoing, w); Store (msg, K k, R w) ]))
              @ [ Set (left, Ext (R w, 0, 4)); Set (pending, K 1); Set (tries, K 0); Set (nfree, K 5); Set (n, R nfree);
                  If (Op (Eq, Pin cec, K 1), [ Goto "Free" ], []) ] };
          (* the line free nfree bit periods, from its being seen high *)
          { name = "Waiting"; body = [ Wait ([ (Level high_c, None) ], None); Abort (`Cond falls_c); Stamp tb; Set (n, R nfree) ] };
          (* each bit period exact from tb (no drift); a fall in the last
             [deaf] cycles is a start simultaneous with ours: we send ours
             and arbitrate (a late thread sees the other's fall first) *)
          { name = "Free";
            body =
              List.concat_map wait_or_fall (steps 0 (bit - deaf) @ [ bit - deaf ]) @ wait_at bit
              @ [ Set (tb, Op (Add, R tb, k16 bit)); Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Free" ], []) ] };
          (* ---- sending: the start bit, then the header with arbitration ---- *)
          { name = "Start_bit";
            body =
              [ Set (tb, Op (Add, R tb, K 400)) ]
              @ put_at 0 `Low @ put_from 0 t_start `Released
              (* someone else's start bit overlaps ours: let it go, try later *)
              @ wait_to t_start (t_start_period - 1000)
              @ [ If (Op (Eq, Pin cec, K 0), [ Set (nfree, K 5); Goto "Idle" ], []);
                  Set (tb, Op (Add, R tb, k16 t_start_period));
                  Set (idx, K 0); Set (cur, byte_i);
                  Set (sending, K 1); in_message ]
              @ start_byte @ [ Goto "Hdr" ] };
          (* ---- following: a start bit is low 3.5 .. 3.9 ms ---- *)
          { name = "Their_start";
            body =
              [ Abort (`Cond falls_c);
                Wait ([ (Level high_c, Some "Idle") ], Some (Within (us 3500), None));
                Wait ([ (Level high_c, None) ], Some (Within (us 400), Some "Idle"));
                Set (sending, K 0); Set (nfree, K 5); in_message ]
              @ start_byte @ [ Goto "Hdr" ] };
          byte_loop "Hdr" ~arb:true ~next:"Header";
          { name = "Header";
            body =
              [ Set (first, K 1);
                Set (broadcast, Op (Eq, Ext (R byte, 0, 4), K 15));
                Set (for_us, Op (And, Op (Eq, Ext (R byte, 0, 4), R my_addr), Op (Ne, Ext (R byte, 0, 4), K 15))) ] };
          (* every block after its 8 bits: EOM, ACK *)
          { name = "Block";
            body =
              [ If
                  ( R sending,
                    [ Set (eom, Op (Eq, R left, K 0)); Set (pull, Op (Xor, R broadcast, K 1)) ],
                    [ If (R broadcast, [ Set (pull, Op (Xor, Ev (Room incoming), K 1)) ], [ Set (pull, Op (And, R for_us, Ev (Room incoming))) ]) ] );
                If (R sending, sbit (R eom) @ [ If (Op (And, R eom, Op (Xor, R v, K 1)), [ Goto "Failed" ], []) ], rbit ~ack:false @ [ Set (eom, R v) ]);
                (* the ACK: the initiator sends a 1 and expects [pull] *)
                If (R sending, sbit (K 1) @ [ If (Op (Eq, R v, R pull), [ Goto "Failed" ], []) ], rbit ~ack:true);
                If (Op (And, Op (Xor, R sending, K 1), Op (Or, R for_us, R broadcast)), [ Push (incoming, Op (Or, Op (Shl, R first, K 9), Op (Or, Op (Shl, R eom, K 8), R byte))) ], []);
                Set (first, K 0);
                If (R eom, [ Goto "Done" ], []);
                If (R sending, [ Set (idx, Op (Add, R idx, K 1)); Set (cur, byte_i); Set (left, Op (Sub, R left, K 1)) ], []) ]
              @ start_byte @ [ Goto "Data" ] };
          byte_loop "Data" ~arb:false ~next:"Block";
          { name = "Done"; body = [ On []; If (R sending, [ Push (sent, K 0); Set (pending, K 0); Set (nfree, K 7) ], []); Goto "Idle" ] };
          (* CEC 7.1: a message not acknowledged is sent again, at most 5 times *)
          { name = "Failed";
            body =
              [ On []; Set (sending, K 0); Set (tries, Op (Add, R tries, K 1)); Set (nfree, K 3);
                If (Op (Eq, R tries, K 6), [ Push (sent, K 1); Set (pending, K 0); Set (nfree, K 5) ], []); Goto "Idle" ] };
          (* no fall where the next bit was due: the message broke off *)
          { name = "Ended"; body = [ Set (sending, K 0); Goto "Idle" ] } ]
      in
      [ { tr_name = "device"; blocks } ])

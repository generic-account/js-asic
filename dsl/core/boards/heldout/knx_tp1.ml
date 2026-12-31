(* Held-out set 2: KNX TP1 data link layer (dsl/heldout/knx.ml, its spec
   notes; v1 docs/studies/heldout-2-src/knx.ml) in the core. Host names as
   the old process knx_device: params my_ia n_groups all_groups busy,
   table groups (16), FIFOs tx_len / tx_oct (from the host), tx_status /
   rx_bytes / rx_status (to it), pin bus (open drain), transaction device.

   The bit is the barrel's knx line code (Linecoder.knx: 3 cells, a 0 is
   low high high: the 35 us active pulse; a 1 all high) on an open-drain
   line, 2083 cycles a cell (Rate 1041 + 1042: 6249 a bit, as the old
   tx line). A character is a word of 11 bits (start, 8 data LSB first,
   even parity, stop) and the 2 fill bits a released segment, so a word's
   result comes 2 bits before the next start: a loser (below) or a
   receiver re-arms (start_on Fall) in that gap. A receive is a word
   started at the start bit's fall; the next one within 15 bits of the
   last start (a Within).

   Sending: each octet a word read back: the first 3 (ctrl, source) with
   arbitration (check `Arb: a 1 read as 0 loses, the word goes on as a
   read, so its result is the winner's octet), the rest monitored (a
   result that is not the octet sent is a bit error). The frame is taken
   from the FIFOs into a table when it arrives, so a repetition reads it
   again (the old process peeked the FIFO and popped at the end). Bus
   access: a held entry (the line high 50 bit times); after a BUSY 100
   bit times more with no fall. The ACK: 26 bits after the check octet's
   start (its result's stamp, a chain of At_t waits, Put At). *)
open Jscore
open Core
open Lib

let cell_a = 1041 and cell_b = 1042
let bit = 3 * (cell_a + cell_b) (* 6249 *)
let line ?start_on () = coder ~od:true ?start_on ~code:Linecoder.knx (rate (K cell_a) (K cell_b))
let rx_line = line ~start_on:Fall () and tx_line = line ()
let charw v = fst (Lib_async.char_word ~parity:`Even v)
let fill = Seg { level = `Released; len = K (2 * bit) }
let k16 n = K (n land 0xFFFF)

(* the ACK's start from the stamp of the check octet's result (deposited
   at its last bit's read: its start + 10 bits + a cell's read; the
   thread's lag after it, tuned on the bench) *)
let ack_after = (26 * 6250) - (10 * bit) - cell_a - 30
let span = 30_000
let margin = 200
(* the first point nearer: a Stamp's own window puts it a little ahead of now *)
let rec steps a b = if b - a <= span then [] else (a + span) :: steps (a + span) b
let first_step = 30_000

let knx_device () =
  let bus = pin "bus" in
  proc "knx_device" [ (bus, `Od) ] (fun () ->
      let my_ia = param "my_ia" 16 and n_groups = param "n_groups" 5 and all_groups = param "all_groups" 1 and busy = param "busy" 1 in
      let groups = table "groups" (Array.make 16 0) and frame = table "frame" (Array.make 64 0) in
      let tx_len = chan ~to_host:false "tx_len" and tx_oct = chan ~to_host:false ~depth:64 "tx_oct" in
      let tx_status = chan ~to_host:true "tx_status" and rx_bytes = chan ~to_host:true ~depth:64 "rx_bytes" and rx_status = chan ~to_host:true "rx_status" in
      let w = var "w" 11 and byte = var "byte" 8 and pok = var "pok" 1 and xr = var "xr" 8 and ts = var "ts" 16 and t = var "t" 16 in
      let len = var "len" 6 and k = var "k" 7 and j = var "j" 7 and rp = var "rp" 7 and gi = var "gi" 5 in
      let lostb = var "lostb" 8 and lost_ok = var "lost_ok" 1 and ab = var "ab" 8 in
      let pending = var "pending" 1 and long = var "long" 1 and tries = var "tries" 3 and last = var "last" 2 and repeated = var "repeated" 1 in
      let n = var "n" 9 and total = var "total" 9 and ext = var "ext" 1 and daf = var "daf" 1 and dst = var "dst" 16 and bad_par = var "bad_par" 1 and hit = var "hit" 1 and for_us = var "for_us" 1 in
      let free = entry (Spin bus) ~mode:(Held ((50 * 6250) - 1)) (fun a _ _ _ -> a) in
      let fall = falls bus in
      let rx = Put (bus, rx_word ~last:true 11, None) in
      (* a word's octet and its framing: start 0, even parity, stop 1 *)
      let data = Ext (R w, 1, 8) in
      let char_ok = Op (And, Op (Eq, Ext (R w, 0, 1), K 0), Op (And, Op (Eq, Ext (R w, 10, 1), K 1), Op (Xor, Par (Ext (R w, 1, 9)), K 1))) in
      let ctrl_of e = Op (And, e, Op (Xor, K 0xFF, Op (Shl, R repeated, K 5))) in
      let octet ok =
        [ If (ok, [], [ Set (bad_par, K 1) ]); Push (rx_bytes, R byte); Set (xr, Op (Xor, R xr, R byte));
          If (Op (Eq, R n, K 0), [ Set (ext, Op (Xor, Ext (R byte, 7, 1), K 1)) ], []);
          If (R ext,
              [ If (Op (Eq, R n, K 1), [ Set (daf, Ext (R byte, 7, 1)) ], []);
                If (Op (Eq, R n, K 4), [ Set (dst, Op (Shl, R byte, K 8)) ], []);
                If (Op (Eq, R n, K 5), [ Set (dst, Op (Or, R dst, R byte)) ], []);
                If (Op (Eq, R n, K 6), [ Set (total, Op (Add, R byte, K 9)) ], []) ],
              [ If (Op (Eq, R n, K 3), [ Set (dst, Op (Shl, R byte, K 8)) ], []);
                If (Op (Eq, R n, K 4), [ Set (dst, Op (Or, R dst, R byte)) ], []);
                If (Op (Eq, R n, K 5), [ Set (daf, Ext (R byte, 7, 1)); Set (total, Op (Add, Ext (R byte, 0, 4), K 8)) ], []) ]);
          Set (n, Op (Add, R n, K 1)) ]
      in
      let rx_reset = [ Set (n, K 0); Set (total, K 0x1FF); Set (bad_par, K 0); Set (ext, K 0); Set (daf, K 0); Set (xr, K 0xFF) ] in
      (* to [ofs] cycles after ts, through points [span] apart *)
      let wait_at ofs = [ Set (t, Op (Add, R ts, k16 ofs)); Wait ([], Some (At_t t, None)) ] in
      let send_ack =
        List.concat_map wait_at (first_step :: steps first_step (ack_after - margin) @ [ ack_after - margin ])
        @ [ Set (t, Op (Add, R t, K margin)); Put (bus, tx_word ~last:true (charw (R ab)) 11, Some t); Wait ([ (Taken bus, None) ], None); delay (11 * bit) ]
      in
      let blocks =
        [ { name = "init"; body = [ Config (bus, rx_line); Set (pending, K 0); Set (long, K 0) ] };
          (* ---------------- receiving ---------------- *)
          { name = "Listen"; body = rx_reset @ [ Abort (`Port bus); Config (bus, rx_line); rx ] };
          { name = "L_wait";
            body =
              [ If (R pending,
                    [ If (R long, [ Wait ([ (Result bus, Some "First"); (Level free, Some "Long") ], None) ], [ Wait ([ (Result bus, Some "First"); (Level free, Some "Tx") ], None) ]) ],
                    [ Wait ([ (Result bus, Some "First"); (Data tx_len, Some "Take") ], None) ]) ] };
          (* a frame from the host: into the table *)
          { name = "Take"; body = [ Pop (tx_len, len); Set (k, K 0); Set (pending, K 1); Set (tries, K 0); Set (repeated, K 0); Set (long, K 0) ] };
          { name = "Take_l"; body = [ Pop (tx_oct, byte); Store (frame, R k, R byte); Set (k, Op (Add, R k, K 1)); If (Op (Ltu, R k, R len), [ Goto "Take_l" ], [ Goto "L_wait" ]) ] };
          (* after a BUSY: 100 bit times more with no fall *)
          { name = "Long"; body = [ Abort (`Cond fall); Wait ([ (Fired fall, Some "L_rx") ], Some (Within (100 * 6250), Some "Tx")) ] };
          { name = "L_rx"; body = [ Wait ([ (Result bus, Some "First") ], Some (Within (13 * bit), Some "Listen")) ] };
          { name = "First"; body = [ Stamp ts; Get (bus, w, 11); rx; Goto "Got" ] };
          (* the next octet's word is put as soon as this one's result is taken *)
          { name = "Rx_wait"; body = [ Wait ([ (Result bus, None) ], Some (Within (15 * bit), Some "Broken")); Stamp ts; Get (bus, w, 11); rx ] };
          { name = "Got"; body = [ Set (byte, data); Set (pok, char_ok) ] };
          { name = "Octet";
            body =
              octet (R pok)
              @ [ If (Op (Eq, R n, R total), [ Goto "Rx_end" ], []);
                  (* the destination complete: look it up while the next octet comes *)
                  If (Op (Eq, R n, Op (Add, R ext, K 5)), [ Set (hit, Op (Or, Op (Eq, R dst, K 0), R all_groups)); Set (gi, K 0); Goto "Groups" ], []);
                  Goto "Rx_wait" ] };
          { name = "Groups";
            body = [ If (Op (Ltu, R gi, R n_groups), [ If (Op (Eq, Idx (groups, R gi), R dst), [ Set (hit, K 1) ], []); Set (gi, Op (Add, R gi, K 1)); Goto "Groups" ], [ Goto "Rx_wait" ]) ] };
          { name = "Rx_end"; body = [ Abort (`Port bus); Config (bus, tx_line) ] };
          { name = "Answer";
            body =
              [ If (R daf, [ Set (for_us, R hit) ], [ Set (for_us, Op (Eq, R dst, R my_ia)) ]);
                Push (rx_status, Op (Or, Op (Shl, R for_us, K 3), Op (Or, Op (Shl, R bad_par, K 2), Op (Shl, Op (Ne, R xr, K 0), K 1))));
                If (R for_us, [], [ Goto "Listen" ]);
                If (Op (Or, R bad_par, Op (Ne, R xr, K 0)), [ Set (ab, K 0x0C) ], [ If (R busy, [ Set (ab, K 0xC0) ], [ Set (ab, K 0xCC) ]) ]) ]
              @ send_ack @ [ Goto "Listen" ] };
          { name = "Broken"; body = [ Push (rx_status, K 1); Goto "Listen" ] };
          (* ---------------- sending ---------------- *)
          { name = "Tx"; body = [ Abort (`Port bus); Config (bus, tx_line); Set (long, K 0); Set (k, K 0); Set (xr, K 0xFF) ] };
          { name = "Tx_char";
            body =
              [ If (Op (Eq, R k, R len), [ Set (byte, R xr) ], [ Set (byte, Idx (frame, R k)); If (Op (Eq, R k, K 0), [ Set (byte, ctrl_of (R byte)) ], []) ]);
                Set (xr, Op (Xor, R xr, R byte));
                If (Op (Ltu, R k, K 3),
                    [ Put (bus, Word { v = charw (R byte); n = K 11; drive = true; read = true; check = `Arb; rep = false; last = false; raw = false; alt = false }, None) ],
                    [ Put (bus, Word { v = charw (R byte); n = K 11; drive = true; read = true; check = `Mon; rep = false; last = false; raw = false; alt = false }, None) ]);
                Put (bus, fill, None);
                Get (bus, w, 11);
                If (Op (Ne, R w, charw (R byte)), [ If (Op (Ltu, R k, K 3), [ Goto "Lost" ], [ Goto "Bit_error" ]) ], []);
                Set (k, Op (Add, R k, K 1));
                If (Op (Ltu, R len, R k), [], [ Goto "Tx_char" ]) ] };
          { name = "Ack";
            body =
              [ Abort (`Port bus); Config (bus, rx_line); rx; Wait ([ (Result bus, None) ], Some (Within (28 * bit), Some "No_ack")); Get (bus, w, 11); Set (byte, data);
                If (char_ok,
                    [ If (Op (Eq, R byte, K 0xCC), [ Push (tx_status, K 0); Goto "Done" ], []);
                      If (Op (Eq, R byte, K 0xC0), [ Set (last, K 2); Set (long, K 1); Goto "Retry" ], []);
                      If (Op (Eq, R byte, K 0x0C), [ Set (last, K 1); Goto "Retry" ], []) ],
                    []) ] };
          { name = "No_ack"; body = [ Set (last, K 3); Goto "Retry" ] };
          { name = "Bit_error"; body = [ Set (last, K 3) ] };
          { name = "Retry";
            body = [ Set (tries, Op (Add, R tries, K 1)); If (Op (Eq, R tries, K 4), [ Push (tx_status, R last); Goto "Done" ], []); Set (repeated, K 1); Goto "Listen" ] };
          { name = "Done"; body = [ Set (pending, K 0); Set (long, K 0); Goto "Listen" ] };
          (* lost arbitration in octet k: the word went on as a read (the
             winner's octet); octets 0 .. k - 1 were ours: all parsed while
             the next octet's word runs *)
          { name = "Lost"; body = [ Abort (`Port bus); Config (bus, rx_line); rx; Set (lostb, data); Set (lost_ok, char_ok); Set (rp, R k) ] @ rx_reset @ [ Set (j, K 0) ] };
          { name = "Replay";
            body =
              [ If (Op (Eq, R j, R rp), [ Set (byte, R lostb) ] @ octet (R lost_ok) @ [ Goto "Rx_wait" ], []);
                Set (byte, Idx (frame, R j)); If (Op (Eq, R j, K 0), [ Set (byte, ctrl_of (R byte)) ], []) ]
              @ octet (K 1) @ [ Set (j, Op (Add, R j, K 1)); Goto "Replay" ] } ]
      in
      [ { tr_name = "device"; blocks } ])

let all = [ ("knx_device", knx_device, []) ]

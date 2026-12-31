(* Held-out set 4: the BACnet MS/TP master node (docs/studies/heldout-4-src/bacnet.ml,
   its spec notes) in the core. Host names: params ts max_master slot_wait
   (27 bits: slot_wait, slot_wait#1), FIFOs tx_q rx_data rx_hdr (20 bits:
   2 words) events, pins tx de rx; transaction node.

   The old state machine as blocks. The characters: tx and de ports on
   one 781-cycle grid (each character a word on tx and a word of 1s on
   de, the first ones At the same T: de exactly over the frame), rx a
   repeating 10-bit read word started at each start bit (start_on), on
   only while the node watches (from each watch's start to a frame's end
   or the silence: its own frame echoes on the bus, and an unread
   result would overrun). The CRCs by
   the core's Crc (reflected: the octets LSB first). The watch: the
   frame's characters, the first one waited for until the 32-bit
   deadline (the library's software clock: T_no_token + T_slot x TS is
   over 2^16 cycles; the old form's watch was a [stable] of 28 bits),
   each later one within 30 000 cycles (an inter-octet timeout the old
   [chars] lacked: T_frame_abort); a character that does not start a
   frame is skipped (the hunt for 0x55 0xFF) and restarts the silence.
   T_turnaround from the last character's Get or the own frame's end
   (Lib_async.after). *)
open Jscore
open Core
open Lib
open Lib_async

let bit = 781
let turnaround = (40 * bit) + (bit / 2) + 1
let n_poll = 50
let usage_timeout = 20 * 60_000
let no_token = 500 * 60_000

let mstp_master () =
  let tx = pin "tx" and de = pin "de" and rx = pin "rx" in
  proc "mstp_master" [ (tx, `Out); (de, `Out); (rx, `In) ] (fun () ->
      let ts = param "ts" 7 and max_master = param "max_master" 7 and slot_wait = param32 "slot_wait" in
      let tx_q = chan ~to_host:false ~depth:64 "tx_q" and rx_data = chan ~to_host:true ~depth:64 "rx_data" in
      let rx_hdr = chan ~to_host:true ~depth:16 "rx_hdr" and events = chan ~to_host:true ~depth:16 "events" in
      let ft = var "ft" 8 and da = var "da" 8 and sa = var "sa" 8 and lh = var "lh" 8 and ll = var "ll" 8 and v = var "v" 8 and w = var "w" 10 in
      let s = var "s" 16 and n = var "n" 16 and hok = var "hok" 1 and dok = var "dok" 1 in
      let tft = var "tft" 8 and tda = var "tda" 8 and tlh = var "tlh" 8 and tll = var "tll" 8 in
      let ns = var "ns" 7 and ps = var "ps" 7 and tc = var "tc" 6 and rc = var "rc" 2 and sole = var "sole" 1 and mode = var "mode" 2 in
      let k = clock () and nt = var32 "nt" and wt = var32 "wt" and dexp = var32 "dexp" and tend = var "tend" 16 in
      let hcrc = { width = 8; poly = 0x81; lsb = true } and dcrc = { width = 16; poly = 0x1021; lsb = true } in
      let rt = rate (K (bit / 2)) (K (bit - (bit / 2))) in
      let ones = Word { v = K 0x3FF; n = K 10; drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false } in
      let ev x = Push (events, K x) in
      let next a = [ If (R a ==: R max_master, [ Set (a, K 0) ], [ Set (a, R a +: K 1) ]) ] in
      let for_me = Op (Or, R da ==: R ts, R da ==: K 0xFF) in
      let c = code "go" in
      let e = emit c and l = label c in
      (* a received character into [x] (a stop bit 0 or none within 30 000 cycles: [bad]) *)
      let getc ?(bad = "Bad") x =
        [ Wait ([ (Result rx, None) ], Some (Within 30_000, Some bad)); Get (rx, w, 10) ] @ sync k
        @ [ If (Ext (R w, 9, 1), [], [ Goto bad ]); Set (x, Ext (R w, 1, 8)) ]
      in
      let char ?at x = [ Put (de, ones, at); Put (tx, Word { v = fst (char_word x); n = K 10; drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false }, at) ] in
      (* the frame tft tda ts tlh tll (+ n octets from tx_q), T_turnaround
         after [tend]; then the watch's silence from its end *)
      let send ret =
        let lp = gensym "tx_d" and fin = gensym "tx_e" in
        e ([ Abort (`Port rx) ] @ after tend (K turnaround)
          @ char ~at:tend (K 0x55) @ char (K 0xFF) @ [ Set (s, K 0xFF) ]
          @ List.concat_map (fun x -> Crc (s, None, hcrc, x, 8) :: char x) [ R tft; R tda; R ts; R tlh; R tll ]
          @ char (Op (Xor, R s, K 0xFF)) @ [ Set (s, K 0xFFFF); If (R n ==: K 0, [ Goto fin ], []) ]);
        l lp;
        e ([ Pop (tx_q, v); Crc (s, None, dcrc, R v, 8) ] @ char (R v) @ [ Set (n, R n -: K 1); If (R n <>: K 0, [ Goto lp ], []); Set (s, Op (Xor, R s, K 0xFFFF)) ]
          @ char (Ext (R s, 0, 8)) @ char (Ext (R s, 8, 8)));
        l fin;
        e (Lib_misc.sent tx `High @ [ Stamp tend; Goto ret ])
      in
      let header t d = [ Set (tft, K t); Set (tda, d); Set (tlh, K 0); Set (tll, K 0); Set (n, K 0) ] in
      e ([ Config (tx, coder ~idle:High rt); Config (de, coder ~idle:Low rt); Config (rx, coder ~start_on:Fall rt) ]
        @ clock_start k
        @ [ Stamp tend; Set (ns, R ts); Set (ps, R ts); Set (tc, K n_poll); Set (sole, K 0); Set (mode, K 0); Set (rc, K 0) ]
        @ set32 nt no_token @ add32 k nt nt slot_wait @ copy32 wt nt);
      (* ---- the watch: a frame, or wt of silence ---- *)
      l "Watch";
      e ([ Abort (`Port rx); Put (rx, rx_word ~rep:true 10, None) ] @ sync k @ add32 k dexp k.c wt);
      l "Hunt";
      wait_until c k [ (Result rx, Some "c0") ] dexp ~expired:"Timeout";
      l "c0";
      e ([ Get (rx, w, 10) ] @ sync k @ [ Set (v, Ext (R w, 1, 8)) ]);
      l "c1";
      (* not a frame's start: skipped, the silence from it *)
      e ([ If (Op (And, Ext (R w, 9, 1), R v ==: K 0x55), [], add32 k dexp k.c wt @ [ Goto "Hunt" ]) ] @ getc ~bad:"Watch" v
        @ [ If (R v ==: K 0x55, [ Goto "c1" ], []); If (R v <>: K 0xFF, add32 k dexp k.c wt @ [ Goto "Hunt" ], []); Set (s, K 0xFF) ]
        @ List.concat_map (fun x -> getc x @ [ Crc (s, None, hcrc, R x, 8) ]) [ ft; da; sa; lh; ll ]
        @ getc v @ [ Set (hok, R v ==: Op (Xor, R s, K 0xFF)); Set (n, Op (Or, R lh <<: 8, R ll));
                     If (Op (And, for_me, R n <>: K 0), [], [ Goto "Rx_end" ]); Set (s, K 0xFFFF) ]);
      l "Rx_d";
      e (getc v @ [ Push (rx_data, R v); Crc (s, None, dcrc, R v, 8); Set (n, R n -: K 1); If (R n <>: K 0, [ Goto "Rx_d" ], []); Set (s, Op (Xor, R s, K 0xFFFF)) ]
        @ getc v @ [ Set (n, R v) ] @ getc v @ [ Set (dok, Op (Or, R v <<: 8, R n) ==: R s) ]);
      l "Rx_end";
      e ([ Stamp tend; Abort (`Port rx) ] @ copy32 wt nt @ [ Goto "Got" ]);
      l "Bad";
      e ([ Abort (`Port rx); Set (mode, K 0) ] @ copy32 wt nt @ [ Goto "Watch" ]);
      (* ---- wt of silence ---- *)
      l "Timeout";
      e [ Stamp tend; Abort (`Port rx);
          If (R mode ==: K 1,
              [ If (Op (Ltu, R rc, K 1), [ Set (rc, R rc +: K 1); Goto "Send_token" ], []) ]
              @ [ Set (ps, R ns) ] @ next ps @ [ Set (ns, R ts); Goto "Poll" ], []);
          If (R mode ==: K 2, [ If (R ns ==: R ts, next ps @ [ Goto "Poll" ], []); Goto "Pass_token" ], []);
          ev 7; Set (ps, R ts) ];
      e (next ps @ [ Set (ns, R ts); Goto "Poll" ]);
      l "Got";
      e [ If (R hok, [], [ Set (mode, K 0); Goto "Watch" ]);
          If (Op (And, R mode ==: K 2, Op (And, R ft ==: K 2, R sa ==: R ps)), [ Set (ns, R ps); Set (sole, K 0); Goto "Pass_token" ], []);
          Set (mode, K 0);
          If (for_me, [], [ Goto "Watch" ]);
          If (Op (Or, R ft ==: K 5, R ft ==: K 6), [ Push (rx_hdr, Op (Or, R sa <<: 8, R ll)); Push (rx_hdr, Op (Or, R dok <<: 3, Ext (R ft, 0, 3))) ], []);
          If (R da <>: R ts, [ Goto "Watch" ], []);
          If (R ft ==: K 0, [ ev 1; Set (sole, K 0); Goto "Use_token" ], []);
          If (R ft <>: K 1, [ Goto "Watch" ], []) ];
      e (header 2 (R sa));
      send "Rpfm";
      l "Rpfm";
      e [ ev 4; Goto "Watch" ];
      l "Use_token";
      e [ If (Ev (Data tx_q), [], [ Goto "Done_with_token" ]); Pop (tx_q, tda); Pop (tx_q, tlh); Pop (tx_q, tll); Set (tft, K 6); Set (n, Op (Or, R tlh <<: 8, R tll)) ];
      send "Data_sent";
      l "Data_sent";
      e [ ev 5 ];
      l "Done_with_token";
      e [ If (Op (Ltu, R tc, K (n_poll - 1)), [ Set (tc, R tc +: K 1); If (R sole, [ delay bit; Goto "Use_token" ], []); Goto "Pass_token" ], []);
          Set (tc, K 0); Set (v, R ps) ];
      e (next v @ [ If (R v ==: R ns, [ Goto "Pass_token" ], []); Set (ps, R v); Goto "Poll" ]);
      l "Pass_token";
      e [ Set (rc, K 0) ];
      l "Send_token";
      e (header 0 (R ns));
      send "Token_sent";
      l "Token_sent";
      e ([ ev 2; Set (mode, K 1) ] @ set32 wt usage_timeout @ [ Goto "Watch" ]);
      l "Poll";
      e [ If (R ps ==: R ts, [ ev 6; Set (sole, K 1); Set (ns, R ts); delay bit; Goto "Use_token" ], []) ];
      e (header 1 (R ps));
      send "Pfm_sent";
      l "Pfm_sent";
      e ([ ev 3; Set (mode, K 2) ] @ set32 wt usage_timeout @ [ Goto "Watch" ]);
      [ { tr_name = "node"; blocks = blocks c } ])

let all = [ ("mstp_master", mstp_master, []) ]

(* Held-out set 1: MIL-STD-1553B remote terminal, bus A, 1 Mbit/s
   (docs/studies/heldout-1-src/mil1553.ml, its spec notes), and the
   bench's bus controller and monitor, in the core. Host names: RT params
   rt_addr status_flags bit_word vector_word, FIFOs tx_words rx_words (18
   bits: 2 words), pins tx tx_en rx rx_n, transaction serve; BC FIFO
   bc_words (17 bits), param bc_count, transaction send_words; monitor
   FIFO heard (18 bits), transaction monitor.

   A word on tx: the sync a raw word of 6 cells (half bits: 3 high 3 low,
   or the other way), the 16 bits under Manchester II (Linecoder.
   manchester_ii: a 1 high then low) and the odd parity bit queued behind
   it: contiguous, no workaround (the old drives and holds). tx_en a
   segment port; the last word's parity bit is read too (its result is
   the word's end) and tx_en drops then.
   A word on rx: the sync's first half a held entry (75 cycles of rx or
   rx_n high), the mid-sync edge an entry's rise; the bits a read word At
   the sync's end, re-timed at every edge (resync), then the parity bit.
   Gap: the core has no channel level, so "all N data words there" (the
   old has_data ~words:n) is "the FIFO not empty". *)
open Jscore
open Core
open Lib

type line = { rx : pin; rx_n : pin; cmd_sync : cond; data_sync : cond; mid : cond; r : reg; p : reg; t : reg }

let cell = 30

let line rx rx_n =
  { rx; rx_n; cmd_sync = entry (Spin rx) ~mode:(Held 74) (fun a _ _ _ -> a); data_sync = entry (Spin rx_n) ~mode:(Held 74) (fun a _ _ _ -> a);
    mid = entry (Spin rx) (fun a a' _ _ -> a <> a'); r = var "r" 16; p = var "p" 1; t = var "t" 16 }

let tx_coder = coder ~idle:Low ~msb:true ~code:Linecoder.manchester_ii (rate (K (cell / 2)) (K (cell / 2)))
let rx_coder = coder ~msb:true ~resync:Both ~code:Linecoder.manchester_ii (rate (K (cell / 2)) (K (cell / 2)))

(* a word sent: sync, the 16 bits, parity; [at]: the sync's start; [fin]:
   the parity read too and taken (the word's end) *)
let send_word ?at ?(fin = false) ~tx ~p ~cmd w =
  (* raw cells go through the code's inversion: the sync's levels complemented *)
  let sync = if cmd then 0b000111 else 0b111000 in
  let par = Op (Xor, Par w, K 1) in
  [ Put (tx, Word { v = K sync; n = K 6; drive = true; read = false; check = `No; rep = false; last = false; raw = true; alt = false }, at); Put (tx, tx_word w 16, None) ]
  @ if fin then [ Put (tx, Lib_clocked.xfer_word ~last:true par 1, None); Get (tx, p, 1) ] else [ Put (tx, tx_word par 1, None) ]

(* after a sync's first half: the mid-sync edge, then the word into r, p := parity ok, t := its end *)
let read_word l =
  wait_edge l.mid
  @ [ Stamp l.t; Set (l.t, Op (Add, R l.t, K 87)); Put (l.rx, rx_word 16, Some l.t); Put (l.rx, rx_word ~last:true 1, None);
      Get (l.rx, l.r, 16); Get (l.rx, l.p, 1); Stamp l.t; Set (l.p, Op (Xor, Par (R l.r), R l.p)) ]

let remote_terminal () =
  let tx = pin "tx" and tx_en = pin "tx_en" and rx = pin "rx" and rx_n = pin "rx_n" in
  proc "remote_terminal" [ (tx, `Out); (tx_en, `Out); (rx, `In); (rx_n, `In) ] (fun () ->
      let rt_addr = param "rt_addr" 5 and flags = param "status_flags" 5 and bit_word = param "bit_word" 16 and vector_word = param "vector_word" 16 in
      let tx_words = chan ~to_host:false ~depth:32 "tx_words" and rx_words = chan ~to_host:true ~depth:64 "rx_words" in
      let l = line rx rx_n in
      let send_word ?at ?fin ~cmd w = send_word ?at ?fin ~tx ~p:l.p ~cmd w in
      let cmd = var "cmd" 16 and last_cmd = var "last_cmd" 16 and n = var "n" 6 and w = var "w" 16 in
      let me = var "me" 1 and bcr = var "bcr" 1 and busy = var "busy" 1 and mode = var "mode" 1 and tr = var "tr" 1 and data_word = var "data_word" 1 and more = var "more" 1 in
      let addr = Ext (R cmd, 11, 5) and code = Ext (R cmd, 0, 5) in
      let push tag v = [ Push (rx_words, v); Push (rx_words, K tag) ] in
      let status =
        Op (Or, Op (Or, Op (Shl, R rt_addr, K 11), Op (Or, Op (Shl, R me, K 10), Op (Shl, Ext (R flags, 4, 1), K 8))),
          Op (Or, Op (Or, Op (Shl, R bcr, K 4), Op (Shl, Op (Or, R busy, Ext (R flags, 3, 1)), K 3)), Ext (R flags, 0, 3)))
      in
      let keep_last = [ If (Op (Xor, Op (And, R mode, Op (Eq, code, K 18)), K 1), [ Set (last_cmd, R cmd) ], []) ] in
      let en v = Put (tx_en, Seg { level = (if v then `High else `Low); len = K 0 }, None) in
      let decoded = var "decoded" 1 and nin = var "nin" 6 in
      (* the command's decode, once: at its first data word or once the bus is quiet *)
      let decode =
        [ Set (decoded, K 1);
          If (Op (And, Op (Ne, addr, R rt_addr), Op (Ne, addr, K 31)), [ Goto "Idle" ], []) ]
        @ push 0 (R cmd)
        @ [ Set (mode, Op (Or, Op (Eq, Ext (R cmd, 5, 5), K 0), Op (Eq, Ext (R cmd, 5, 5), K 31)));
            Set (tr, Ext (R cmd, 10, 1));
            If (Op (Xor, Op (And, Op (And, R mode, R tr), Op (Or, Op (Eq, code, K 2), Op (Eq, code, K 18))), K 1), [ Set (me, K 0); Set (bcr, K 0) ], []);
            Set (busy, K 0);
            If (R mode, [ Set (data_word, Ext (R cmd, 4, 1)); Set (n, K 1) ], [ Set (data_word, K 1); If (Op (Eq, code, K 0), [ Set (n, K 32) ], [ Set (n, code) ]) ]);
            (* the words BC->RT the command announces *)
            If (Op (And, R data_word, Op (Xor, R tr, K 1)), [ Set (nin, R n) ], [ Set (nin, K 0) ]) ]
      in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init"; body = [ Config (tx, tx_coder); Config (tx_en, Lib_clocked.seg_pin ~idle:Low ()); Config (l.rx, rx_coder); Set (me, K 0); Set (bcr, K 0) ] };
              { name = "Idle"; body = [ Wait ([ (Level l.cmd_sync, None) ], None) ] @ read_word l @ [ If (Op (Eq, R l.p, K 0), [ Goto "Idle" ], []); Set (cmd, R l.r); Set (decoded, K 0) ] };
              (* the next word, if one comes at once (the thread is at its
                 sync's 15-cycle window right after a word: the decode and
                 the data's push come after it) *)
              { name = "Next"; body = [ Wait ([ (Level l.data_sync, Some "Data") ], within 100 "Quiet") ] };
              { name = "Data";
                body =
                  read_word l
                  @ [ If (Op (Eq, R decoded, K 0), decode, []);
                      If (Op (Or, Op (Eq, R l.p, K 0), Op (Eq, R nin, K 0)), [ Goto "Bad" ], []) ]
                  @ push 1 (R l.r) @ [ Set (nin, Op (Sub, R nin, K 1)); Goto "Next" ] };
              { name = "Quiet"; body = [ If (Op (Eq, R decoded, K 0), decode, []); If (Op (Ne, R nin, K 0), [ Goto "Bad" ], []) ] };
              { name = "Respond";
                body =
                  [ If (Op (Eq, addr, K 31), [ Set (bcr, K 1); Set (last_cmd, R cmd); Goto "Idle" ], []);
                    If (Op (And, Op (And, R data_word, R tr), Op (Xor, Op (Or, R mode, Ev (Data tx_words)), K 1)), [ Set (busy, K 1) ], []);
                    Set (more, Op (And, Op (And, R data_word, R tr), Op (Xor, R busy, K 1)));
                    (* the status's sync 400 cycles after the last parity bit's
                       result: mid-parity to mid-sync 8.5 us *)
                    Set (l.t, Op (Add, R l.t, K 400)); Put (tx_en, Seg { level = `High; len = K 0 }, Some l.t);
                    If (R more, send_word ~at:l.t ~cmd:true status @ [ Goto "Tx_data" ], send_word ~at:l.t ~fin:true ~cmd:true status);
                    en false ]
                  @ keep_last @ [ Goto "Idle" ] };
              { name = "Tx_data";
                body =
                  [ If (R mode, [ If (Op (Eq, code, K 18), [ Set (w, R last_cmd) ], [ If (Op (Eq, code, K 19), [ Set (w, R bit_word) ], [ Set (w, R vector_word) ]) ]) ], [ Pop (tx_words, w) ]);
                    Set (n, Op (Sub, R n, K 1));
                    If (Op (Ne, R n, K 0), send_word ~cmd:false (R w) @ [ Goto "Tx_data" ], send_word ~fin:true ~cmd:false (R w));
                    en false ]
                  @ keep_last @ [ Goto "Idle" ] };
              { name = "Bad"; body = (Set (me, K 1) :: push 2 (R cmd)) @ [ Goto "Idle" ] } ] } ])

let bus_controller () =
  let tx = pin "tx" and tx_en = pin "tx_en" in
  proc "bus_controller" [ (tx, `Out); (tx_en, `Out) ] (fun () ->
      let bc_words = chan ~to_host:false ~depth:64 "bc_words" and count = param "bc_count" 6 in
      let bw = var "bw" 16 and bs = var "bs" 1 and bn = var "bn" 6 and p = var "p" 1 and t = var "t" 16 in
      let word ?at fin = [ If (R bs, send_word ?at ~fin ~tx ~p ~cmd:true (R bw), send_word ?at ~fin ~tx ~p ~cmd:false (R bw)) ] in
      let next = [ Pop (bc_words, bw); Pop (bc_words, bs); Set (bn, Op (Sub, R bn, K 1)) ] in
      (* the first word (and tx_en) At a stamp: the start's latency is the stamp's *)
      [ { tr_name = "send_words";
          blocks =
            [ { name = "go";
                body =
                  [ Stamp t; Config (tx, tx_coder); Config (tx_en, Lib_clocked.seg_pin ~idle:Low ()); Set (bn, R count); If (Op (Eq, R bn, K 0), [ Goto "end" ], []) ]
                  @ next @ [ Set (t, Op (Add, R t, K 128)); Put (tx_en, Seg { level = `High; len = K 0 }, Some t); If (Op (Ne, R bn, K 0), word ~at:t false @ [ Goto "Word" ], word ~at:t true @ [ Goto "end" ]) ] };
              { name = "Word"; body = next @ [ If (Op (Ne, R bn, K 0), word false @ [ Goto "Word" ], word true) ] };
              { name = "end"; body = [ Put (tx_en, Seg { level = `Low; len = K 0 }, None); delay 3 ] } ] } ])

let bus_monitor () =
  let rx = pin "rx" and rx_n = pin "rx_n" in
  proc "bus_monitor" [ (rx, `In); (rx_n, `In) ] (fun () ->
      let heard = chan ~to_host:true ~depth:16 "heard" in
      let l = line rx rx_n in
      let cs = var "csync" 1 in
      [ { tr_name = "monitor";
          blocks =
            [ { name = "init"; body = [ Config (rx, rx_coder) ] };
              { name = "loop";
                body =
                  [ Wait ([ (Level l.cmd_sync, None); (Level l.data_sync, None) ], None); Set (cs, Pin rx) ] @ read_word l
                  @ [ Push (heard, R l.r); Push (heard, Op (Or, Op (Shl, R cs, K 1), R l.p)); Goto "loop" ] } ] } ])

let all = [ ("remote_terminal", remote_terminal, []); ("bus_controller", bus_controller, []); ("bus_monitor", bus_monitor, []) ]

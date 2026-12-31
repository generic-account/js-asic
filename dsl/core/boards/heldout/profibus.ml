(* Held-out set 2: PROFIBUS DP slave at 12 Mbaud over RS-485 and a test
   master (docs/studies/heldout-2-src/profibus.ml, its spec notes) in the
   core. Host names as the old processes: dp_slave (params address tsdr,
   FIFOs rx_data (11 bits) / events (24 bits: code kind fc sa) to the
   host, resp_head / resp_data from it, pins tx de rx, transaction serve);
   dp_master (params m_da m_fc m_len m_sum, FIFOs m_out / m_in, results
   m_got m_first, pins mtx mde mrx, transaction srd, fail Bad_char 1).

   12 Mbaud is 5 cycles a bit (Rate 2 + 3). A receive is one repeating
   11-bit word started at each start bit's fall (start_on): the port
   times every bit; the thread takes the words (Get) and keeps them in a
   table, then checks start, parity and stop of every character and the
   FCS (an 8-bit sum: plain adds, so SD2's is checked too, which the old
   process could not: G-SUM) after the telegram. TSYN is a held entry
   (the line high 33 bits). The answer starts exactly TSDR after the
   request's last character was taken (later if the checks took longer),
   DE rising a cycle before it (Put At on both ports) and falling after
   the last stop bit. *)
open Jscore
open Core
open Lib

let line ?start_on () = coder ~idle:High ?start_on (rate (K 2) (K 3))
let charw v = fst (Lib_async.char_word ~parity:`Even v)
let char_len = 55
let data w = Ext (w, 1, 8)
(* a raw character's framing: start 0, stop 1, even parity over data and parity *)
let char_ok w = Op (And, Op (Eq, Ext (w, 0, 1), K 0), Op (And, Op (Eq, Ext (w, 10, 1), K 1), Op (Xor, Par (Ext (w, 1, 9)), K 1)))
let txc p v = Put (p, tx_word (charw v) 11, None)

(* event codes (the old type ev's order) *)
let ok_sd1 = 0 and ok_sd2 = 1 and ok_sd3 = 2 and token = 3 and sc_seen = 4 and fcs_bad = 5 and char_bad = 6 and le_bad = 7 and ed_bad = 8 and sd_bad = 9

let dp_slave () =
  let tx = pin "tx" and de = pin "de" and rx = pin "rx" in
  proc "dp_slave" [ (tx, `Out); (de, `Out); (rx, `In) ] (fun () ->
      let address = param "address" 7 and tsdr = param "tsdr" 16 in
      let rx_data = chan ~to_host:true ~depth:32 "rx_data" and events = chan ~to_host:true "events" in
      let resp_head = chan ~to_host:false "resp_head" and resp_data = chan ~to_host:false ~depth:32 "resp_data" in
      let buf = table "telegram" (Array.make 256 0) in
      let w = var "w" 11 and sd = var "sd" 8 and i = var "i" 9 and need = var "need" 9 and j = var "j" 9 and bad = var "bad" 1 in
      let da = var "da" 8 and sa = var "sa" 8 and fc = var "fc" 8 and sum = var "sum" 8 and le = var "le" 8 and kind = var "kind" 4 in
      let oda = var "oda" 8 and osa = var "osa" 8 and ofc = var "ofc" 8 and rlen = var "rlen" 8 and rsum = var "rsum" 8 and n = var "n" 8 and b = var "b" 8 in
      let ts = var "ts" 16 and t = var "t" 16 and now_ = var "now" 16 and lead = var "lead" 11 in
      let tsyn = entry (Spin rx) ~mode:(Held (165 - 1)) (fun a _ _ _ -> a) in
      let c k = Idx (buf, K k) in
      let report e = [ Push (events, Op (Or, Op (Shl, R fc, K 8), R sa)); Push (events, Op (Or, K (e lsl 4), R kind)) ] in
      (* the sum of buf[a .. z - 1]'s data into [sum] *)
      let sum_loop l ~a ~z ~next =
        [ { name = l; body = [ Set (sum, K 0); Set (j, a) ] };
          { name = l ^ "_l"; body = [ If (Op (Ltu, R j, z), [ Set (sum, Op (Add, R sum, data (Idx (buf, R j)))); Set (j, Op (Add, R j, K 1)); Goto (l ^ "_l") ], [ Goto next ]) ] } ]
      in
      let ours = Op (Or, Op (Eq, Op (And, R da, K 0x7F), R address), Op (Eq, Op (And, R da, K 0x7F), K 0x7F)) in
      (* the answer's first character exactly TSDR after the request (or as soon as the port can) *)
      let start_answer first =
        let neg e = Op (Ne, Op (And, e, K 0x8000), K 0) in
        [ Stamp now_; Set (t, Op (Sub, Op (Add, R ts, R tsdr), R now_)) ]
        (* under 80 cycles ahead (the code to the AT at the most slots):
           later by whole 8-bit steps (40 cycles), so the answer stays on
           the request's bit grid *)
        @ List.init 6 (fun _ -> If (neg (Op (Sub, R t, K 80)), [ Set (t, Op (Add, R t, K 40)) ], []))
        @ [ If (neg (Op (Sub, R t, K 80)), [ Set (t, K 80) ], []);
          (* T = the stamp + 80 + an 11-bit register (tsdr <= 1900: 380 bits): a form the schedule check bounds *)
          Set (lead, Op (Sub, R t, K 80)); Set (t, Op (Add, Op (Add, R now_, K 80), R lead));
          Put (de, Seg { level = `High; len = K 0 }, Some t); Set (t, Op (Add, R t, K 1)); Put (tx, tx_word (charw first) 11, Some t) ]
      in
      let end_answer = [ Wait ([ (Taken tx, None) ], None); delay (char_len - 2); Put (de, Seg { level = `Low; len = K 0 }, None); Goto "Sync" ] in
      [ { tr_name = "serve";
          blocks =
            [ { name = "go"; body = [ Config (tx, line ()); Config (de, coder ~idle:Low (rate (K 2) (K 3))); Config (rx, line ~start_on:Fall ()) ] @ require ~hi:1900 tsdr 0 };
              { name = "Sync"; body = [ Abort (`Port rx); Wait ([ (Level tsyn, None) ], None); Set (bad, K 0); Set (fc, K 0); Set (sa, K 0); Put (rx, rx_word ~rep:true 11, None) ] };
              { name = "Request";
                body =
                  [ Get (rx, w, 11); Set (sd, data (R w)); Set (i, K 0); Set (kind, K 0);
                    If (char_ok (R w), [], [ Set (kind, K 0) ] @ report char_bad @ [ Goto "Sync" ]);
                    If (Op (Eq, R sd, K 0xE5), [ Set (kind, K 0) ] @ report sc_seen @ [ Goto "Sync" ], []);
                    If (Op (Eq, R sd, K 0xDC), [ Set (need, K 2); Set (kind, K 4) ], []);
                    If (Op (Eq, R sd, K 0x10), [ Set (need, K 5); Set (kind, K 1) ], []);
                    If (Op (Eq, R sd, K 0xA2), [ Set (need, K 13); Set (kind, K 3) ], []);
                    If (Op (Eq, R sd, K 0x68), [ Get (rx, w, 11); Store (buf, K 0, R w); Set (i, K 1); Set (le, data (R w)); Set (need, Op (Add, R le, K 5)); Set (kind, K 2) ], []);
                    If (Op (Eq, R i, K 0), [ If (Op (Eq, R kind, K 0), [ Goto "Sd_bad" ], []) ], []) ] };
              (* the telegram's characters into the table *)
              { name = "Chars"; body = [ Get (rx, w, 11); Store (buf, R i, R w); Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, R need), [ Goto "Chars" ], []) ] };
              { name = "Took"; body = [ Stamp ts; Abort (`Port rx); Set (j, K 0) ] };
              { name = "Check";
                body = [ If (Op (Ltu, R j, R need), [ If (char_ok (Idx (buf, R j)), [], [ Set (bad, K 1) ]); Set (j, Op (Add, R j, K 1)); Goto "Check" ], []) ] };
              { name = "Dispatch";
                body =
                  [ If (Op (Eq, R kind, K 4), [ Set (da, data (c 0)); Set (sa, data (c 1)) ] @ report token @ [ Goto "Sync" ], []);
                    If (Op (Eq, R kind, K 1), [ Set (da, data (c 0)); Set (sa, data (c 1)); Set (fc, data (c 2)); Goto "Sum1" ], []);
                    If (Op (Eq, R kind, K 3), [ Set (da, data (c 0)); Set (sa, data (c 1)); Set (fc, data (c 2)); Goto "Sum3" ], []);
                    (* SD2: its data units to the host as raw characters, as the old stream *)
                    Set (da, data (c 3)); Set (sa, data (c 4)); Set (fc, data (c 5)); Set (j, K 6) ] };
              { name = "Du"; body = [ If (Op (Ltu, R j, Op (Add, R le, K 3)), [ Push (rx_data, Idx (buf, R j)); Set (j, Op (Add, R j, K 1)); Goto "Du" ], []) ] };
              { name = "Check2";
                body =
                  [ If (R bad, report char_bad @ [ Goto "Sync" ], []);
                    If (Op (Or, Op (Ne, R le, data (c 1)), Op (Or, Op (Ne, data (c 2), K 0x68), Op (Or, Op (Ltu, R le, K 4), Op (Ltu, K 249, R le)))), report le_bad @ [ Goto "Sync" ], []);
                    If (Op (Ne, data (Idx (buf, Op (Add, R le, K 4))), K 0x16), report ed_bad @ [ Goto "Sync" ], []);
                    If (ours, [], [ Goto "Sync" ]) ] };
            ]
              @ sum_loop "Sum2" ~a:(K 3) ~z:(Op (Add, R le, K 3)) ~next:"Fcs2"
              @ [ { name = "Fcs2"; body = [ If (Op (Ne, R sum, data (Idx (buf, Op (Add, R le, K 3)))), report fcs_bad @ [ Goto "Sync" ], []) ] @ report ok_sd2 @ [ Goto "Respond" ] } ]
              @ sum_loop "Sum1" ~a:(K 0) ~z:(K 3) ~next:"Check1"
              @ [ { name = "Check1";
                    body =
                      [ If (R bad, report char_bad @ [ Goto "Sync" ], []); If (Op (Ne, data (c 4), K 0x16), report ed_bad @ [ Goto "Sync" ], []); If (ours, [], [ Goto "Sync" ]);
                        If (Op (Ne, R sum, data (c 3)), report fcs_bad @ [ Goto "Sync" ], []) ]
                      @ report ok_sd1
                      (* FDL status request (FC low nibble 9): answer SD1 *)
                      @ [ If (Op (Eq, Ext (R fc, 0, 4), K 9), [ Goto "Answer_status" ], [ Goto "Respond" ]) ] } ]
              @ sum_loop "Sum3" ~a:(K 0) ~z:(K 11) ~next:"Check3"
              @ [ { name = "Check3";
                    body =
                      [ If (R bad, report char_bad @ [ Goto "Sync" ], []); If (Op (Ne, data (c 12), K 0x16), report ed_bad @ [ Goto "Sync" ], []); If (ours, [], [ Goto "Sync" ]);
                        If (Op (Ne, R sum, data (c 11)), report fcs_bad @ [ Goto "Sync" ], []) ]
                      @ report ok_sd3 };
              (* the response mirrors the addresses *)
              { name = "Respond"; body = [ Set (oda, R sa); Set (osa, R da); If (Ev (Data resp_head), [ Goto "Answer_sd2" ], []) ] };
              { name = "Answer_sc"; body = start_answer (K 0xE5) @ end_answer };
              { name = "Answer_status";
                body =
                  [ Set (oda, R sa); Set (osa, R da); Set (ofc, K 0); Set (sum, Op (Add, R sa, R da)) ] @ start_answer (K 0x10)
                  @ [ txc tx (R oda); txc tx (R osa); txc tx (R ofc); txc tx (R sum); txc tx (K 0x16) ] @ end_answer };
              { name = "Answer_sd2";
                body =
                  [ Pop (resp_head, w); Set (rlen, Ext (R w, 8, 8)); Set (rsum, Ext (R w, 0, 8)); Set (n, Op (Add, R rlen, K 3)); Set (ofc, K 0x08);
                    Set (sum, Op (Add, Op (Add, R oda, R osa), Op (Add, R ofc, R rsum))) ]
                  @ start_answer (K 0x68) @ [ txc tx (R n); txc tx (R n); txc tx (K 0x68); txc tx (R oda); txc tx (R osa); txc tx (R ofc); Set (j, K 0) ] };
              { name = "A_du"; body = [ If (Op (Ltu, R j, R rlen), [ Pop (resp_data, b); txc tx (R b); Set (j, Op (Add, R j, K 1)); Goto "A_du" ], []) ] };
              { name = "A_end"; body = [ txc tx (R sum); txc tx (K 0x16) ] @ end_answer };
              { name = "Sd_bad"; body = report sd_bad @ [ Goto "Sync" ] } ] } ])

let dp_master () =
  let mtx = pin "mtx" and mde = pin "mde" and mrx = pin "mrx" in
  proc "dp_master" [ (mtx, `Out); (mde, `Out); (mrx, `In) ] (fun () ->
      let m_da = param "m_da" 8 and m_fc = param "m_fc" 8 and m_len = param "m_len" 8 and m_sum = param "m_sum" 8 in
      let m_out = chan ~to_host:false ~depth:32 "m_out" and m_in = chan ~to_host:true ~depth:32 "m_in" in
      let m_got = result "m_got" 9 and m_first = result "m_first" 8 in
      let le = var "m_le" 8 and fcs = var "m_fcs" 8 and w = var "w" 11 and b = var "b" 8 and j = var "j" 9 in
      [ { tr_name = "srd";
          blocks =
            [ { name = "go";
                body =
                  [ Config (mtx, line ()); Config (mde, coder ~idle:Low (rate (K 2) (K 3))); Config (mrx, line ~start_on:Fall ()); Put (mrx, rx_word ~rep:true 11, None);
                    Set (le, Op (Add, R m_len, K 3)); Set (fcs, Op (Add, Op (Add, R m_da, K 2), Op (Add, R m_fc, R m_sum)));
                    delay 170 (* TSYN *); Put (mde, Seg { level = `High; len = K 0 }, None); delay 1;
                    txc mtx (K 0x68); txc mtx (R le); txc mtx (R le); txc mtx (K 0x68); txc mtx (R m_da); txc mtx (K 2); txc mtx (R m_fc); Set (j, K 0) ] };
              { name = "Data"; body = [ If (Op (Ltu, R j, R m_len), [ Pop (m_out, b); txc mtx (R b); Set (j, Op (Add, R j, K 1)); Goto "Data" ], []) ] };
              { name = "End"; body = [ txc mtx (R fcs); txc mtx (K 0x16); Wait ([ (Taken mtx, None) ], None); delay (char_len - 2); Put (mde, Seg { level = `Low; len = K 0 }, None) ] };
              (* the answer: its SD a checked character; SD2: LE, then LE + 4 raw characters to the host *)
              { name = "Answer";
                body =
                  [ Get (mrx, w, 11); If (char_ok (R w), [], [ End (Some 1) ]); Set (m_first, data (R w)); Set (m_got, K 0);
                    If (Op (Eq, data (R w), K 0x68), [], [ End None ]); Get (mrx, w, 11); Set (m_got, data (R w)); Set (j, Op (Add, data (R w), K 4)) ] };
              { name = "In"; body = [ Get (mrx, w, 11); Push (m_in, R w); Set (j, Op (Sub, R j, K 1)); If (Op (Ne, R j, K 0), [ Goto "In" ], [ End None ]) ] } ] } ])

let all = [ ("dp_slave", dp_slave, []); ("dp_master", dp_master, []) ]

(* Held-out set 2: MDB/ICP (dsl/heldout/mdb.ml, its spec notes; v1
   docs/studies/heldout-2-src/mdb.ml) in the core. Host names: VMC params
   v_len, results v_count v_single, FIFOs v_cmd / v_resp, pins vtx vrx,
   transactions command / bus_reset (fails No_response 0, V_framing 1,
   V_chk_bad 2, Inter_byte 3); peripheral param my_addr, FIFOs p_cmd /
   p_status / p_resp_len / p_resp (9 bits), pins ptx (open drain) prx,
   transaction serve.

   9N1 with the mode bit: an 11-bit word (start, 8 data LSB first, mode,
   stop) on a Rate line of 6250 cycles a bit, read at the middle; a
   receive line re-arms at each start fall (start_on, a repeating word).
   The windows (t_inter-byte, t_response) are deadlines on the next start
   fall (a Within: the compiler chains long ones), counted from the last
   character's stop read (Get), the sends' from the line's end. The
   answer the host gives is kept in a table, so a RET sends it again (the
   old ~keep / commit); the checksums are 8-bit sums. *)
open Jscore
open Core
open Lib

let bit = 6250
let half = bit / 2
let char_len = 11 * bit
let inter_byte = 60_000 and t_response = 300_000

(* a character: data byte and mode bit *)
let ch v mode = Op (Or, K (0x400 lor (mode lsl 9)), Op (Shl, v, K 1))
let ch9 v9 = Op (Or, K 0x400, Op (Shl, v9, K 1))
let line ?start_on ~idle () = coder ~idle ?start_on (rate (K half) (K half))

(* the last character queued on [p] sent: its start, then its 11 bits *)
let sent p = [ Wait ([ (Taken p, None) ], None); delay (char_len - half) ]

(* the next character's start fall within [d] (to [late] if not), its word *)
let next_char ~p ~fall ~w ~late d = [ Abort (`Cond fall); Wait ([ (Fired fall, None) ], Some (Within d, Some late)); Get (p, w, 11) ]
let data w = Ext (R w, 1, 8) and mode w = Ext (R w, 9, 1) and stop w = Ext (R w, 10, 1)

let mdb_peripheral () =
  let ptx = pin "ptx" and prx = pin "prx" in
  proc "mdb_peripheral" [ (ptx, `Od); (prx, `In) ] (fun () ->
      let my_addr = param "my_addr" 5 in
      let p_cmd = chan ~to_host:true ~depth:40 "p_cmd" and p_status = chan ~to_host:true ~depth:4 "p_status" in
      let p_resp_len = chan ~to_host:false "p_resp_len" and p_resp = chan ~to_host:false ~depth:40 "p_resp" in
      let pb = var "pb" 8 and plast = var "plast" 8 and pn = var "pn" 8 and w = var "w" 11 and sum = var "sum" 8 and out = var "out" 8 and i = var "i" 8 and v = var "v" 9 and kept = var "kept" 1 in
      let buf = table "p_buf" (Array.make 36 0) in
      let fall = falls prx in
      let report ?(n = R pn) e = Push (p_status, Op (Or, K (e lsl 12), n)) in
      let pone v = [ delay half; Put (ptx, tx_word ~last:true (ch9 (K v)) 11, None) ] @ sent ptx in
      let pchar bad = [ If (Op (Eq, stop w, K 0), bad, []); Set (pb, data w); Set (sum, Op (Add, R sum, R pb)) ] in
      [ { tr_name = "serve";
          blocks =
            [ { name = "go"; body = [ Config (ptx, line ~idle:Released ()); Config (prx, line ~start_on:Fall ~idle:Released ()); Put (prx, rx_word ~rep:true 11, None) ] };
              { name = "P_idle"; body = [ Set (sum, K 0); Get (prx, w, 11) ] @ pchar [ Goto "P_idle" ]
                @ [ If (Op (Eq, mode w, K 0), [ Goto "P_idle" ], []); If (Op (Ne, Ext (R pb, 3, 5), R my_addr), [ Goto "P_idle" ], []);
                    Set (plast, R pb); Set (pn, K 1); Push (p_cmd, R pb) ] };
              { name = "P_data";
                body =
                  next_char ~p:prx ~fall ~w ~late:"P_end" (half + inter_byte) @ pchar [ report 8; Goto "P_idle" ]
                  @ [ If (mode w, [ report 9; Goto "P_idle" ], []); Set (plast, R pb); Push (p_cmd, R pb); Set (pn, Op (Add, R pn, K 1)); Goto "P_data" ] };
              { name = "P_end";
                body =
                  [ If (Op (Ltu, R pn, K 2), [ Goto "P_idle" ], []);
                    (* the sum fed every byte, the CHK too: sum + CHK = 2 CHK *)
                    If (Op (Ne, R sum, Op (Add, R plast, R plast)), (report 1 :: pone 0x1FF) @ [ Goto "P_idle" ], []);
                    report 0;
                    (* the host has until 3.5 ms after the CHK (char_len + 210000 from its start; here 1 ms past its stop) *)
                    Wait ([ (Data p_resp_len, Some "P_reply") ], Some (Within (half + 210_000 - (half + inter_byte)), None)) ]
                  @ pone 0x100 @ [ report 2; Goto "P_idle" ] };
              { name = "P_reply"; body = [ Pop (p_resp_len, pn); Set (kept, K 0) ] };
              (* the answer: from the FIFO the first time (kept in the table), from the table on a RET *)
              { name = "P_send"; body = [ Set (out, K 0); Set (i, K 0); delay half ] };
              { name = "P_byte";
                body =
                  [ If (Op (Eq, R i, R pn), [ Goto "P_chk" ], []); If (R kept, [ Set (v, Idx (buf, R i)) ], [ Pop (p_resp, v); Store (buf, R i, R v) ]);
                    Set (out, Op (Add, R out, Ext (R v, 0, 8))); Put (ptx, tx_word (ch9 (R v)) 11, None); Set (i, Op (Add, R i, K 1)); Goto "P_byte" ] };
              { name = "P_chk"; body = [ Set (kept, K 1); Put (ptx, tx_word ~last:true (ch (R out) 1) 11, None) ] @ sent ptx };
              { name = "P_ackwait";
                body =
                  next_char ~p:prx ~fall ~w ~late:"P_silent" t_response @ pchar [ report ~n:(K 0) 8; Goto "P_idle" ]
                  @ [ If (Op (Eq, R pb, K 0xAA), [ report ~n:(K 0) 5; Goto "P_send" ], []); If (Op (Eq, R pb, K 0), [ report ~n:(K 0) 4; Goto "P_idle" ], []); report ~n:(K 0) 6; Goto "P_idle" ] };
              { name = "P_silent"; body = [ report ~n:(K 0) 7; Goto "P_idle" ] } ] } ])

let mdb_vmc () =
  let vtx = pin "vtx" and vrx = pin "vrx" in
  proc "mdb_vmc" [ (vtx, `Out); (vrx, `In) ] (fun () ->
      let v_len = param "v_len" 8 and v_count = result "v_count" 8 and v_single = result "v_single" 8 in
      let v_cmd = chan ~to_host:false ~depth:40 "v_cmd" and v_resp = chan ~to_host:true ~depth:40 "v_resp" in
      let vb = var "vb" 8 and vn = var "vn" 8 and vi = var "vi" 8 and vret = var "vret" 1 and w = var "w" 11 and sum = var "sum" 8 in
      let v_buf = table "v_buf" (Array.make 36 0) in
      let fall = falls vrx in
      let vsend v = [ delay half; Put (vtx, tx_word ~last:true (ch (K v) 0) 11, None) ] @ sent vtx in
      let vchar = [ If (Op (Eq, stop w, K 0), [ End (Some 1) ], []); Set (vb, data w); Set (sum, Op (Add, R sum, R vb)) ] in
      let configs = [ Config (vtx, line ~idle:High ()); Config (vrx, line ~start_on:Fall ~idle:Released ()) ] in
      [ { tr_name = "command";
          blocks =
            [ { name = "go";
                body = configs @ [ Abort (`Port vrx); Set (sum, K 0); Set (vret, K 0); Set (v_single, K 0); Pop (v_cmd, vb); Put (vtx, tx_word (ch (R vb) 1) 11, None); Set (sum, R vb); Set (vn, Op (Sub, R v_len, K 1)) ] };
              { name = "V_byte"; body = [ If (Op (Eq, R vn, K 0), [ Goto "V_chk" ], []); Pop (v_cmd, vb); Put (vtx, tx_word (ch (R vb) 0) 11, None); Set (sum, Op (Add, R sum, R vb)); Set (vn, Op (Sub, R vn, K 1)); Goto "V_byte" ] };
              { name = "V_chk"; body = [ Put (vtx, tx_word ~last:true (ch (R sum) 0) 11, None) ] @ sent vtx };
              { name = "V_rfirst"; body = [ Set (sum, K 0); Abort (`Port vrx); Put (vrx, rx_word ~rep:true 11, None) ] @ next_char ~p:vrx ~fall ~w ~late:"No_response" t_response @ vchar
                @ [ If (mode w, [ Set (v_single, R vb); Set (v_count, K 0); End None ], []); Store (v_buf, K 0, R vb); Set (vn, K 1) ] };
              { name = "V_rbyte"; body = next_char ~p:vrx ~fall ~w ~late:"Inter_byte" (half + inter_byte) @ vchar @ [ If (mode w, [ Goto "V_last" ], []); Store (v_buf, R vn, R vb); Set (vn, Op (Add, R vn, K 1)); Goto "V_rbyte" ] };
              { name = "V_last";
                body =
                  [ (* vb is the CHK, fed too: sum + CHK = 2 CHK *)
                    If (Op (Ne, R sum, Op (Add, R vb, R vb)), [ If (R vret, vsend 0xAA @ [ End (Some 2) ], []); Set (vret, K 1) ] @ vsend 0xAA @ [ Goto "V_rfirst" ], []);
                    Set (v_count, R vn); Set (vi, K 0) ] };
              { name = "V_push"; body = [ Push (v_resp, Idx (v_buf, R vi)); Set (vi, Op (Add, R vi, K 1)); If (Op (Ne, R vi, R vn), [ Goto "V_push" ], []) ] @ vsend 0x00 @ [ End None ] };
              { name = "No_response"; body = [ End (Some 0) ] };
              { name = "Inter_byte"; body = [ End (Some 3) ] } ] };
        { tr_name = "bus_reset";
          blocks = [ { name = "r:go"; body = configs @ [ Put (vtx, Seg { level = `Low; len = K 0 }, None); delay 6_000_000; Put (vtx, Seg { level = `High; len = K 0 }, None); delay 12_000_000 ] } ] } ])

let all = [ ("mdb_vmc", mdb_vmc, []); ("mdb_peripheral", mdb_peripheral, []) ]

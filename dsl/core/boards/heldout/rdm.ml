(* Held-out set 3: an RDM responder (ANSI E1.20 over DMX512)
   (docs/studies/heldout-3-src/rdm.ml, its spec notes) in the core.
   Host names: param my_uid (48 bits: three words, low first), FIFOs
   requests pd_bytes events answer answer_sum, pins rdm_tx rdm_de rdm_rx,
   transaction serve; events Bad_checksum 0, Not_rdm 1, Framing 2,
   Muted 3, Unmuted 4, Dub_answered 5, Answered 6, No_answer 7, Request 8.

   250 kbit/s 8N2, 240 cycles a bit: one repeating 10-bit read word from
   each start fall (the first stop bit checked), a byte at a time: the
   16-bit sum as the bytes come, the destination compared with the UID
   (and the broadcasts) byte by byte, the source kept (a table), a DUB's
   lower and upper UIDs compared with the UID byte by byte (MSB first:
   lexicographic), a GET / SET's PD bytes to the host. A BREAK (88 us
   low: a held entry) restarts the packet (On). Answers 200 us after the
   checksum's read (E1.20 Table 3-3 >= 176 us from the last stop bit):
   the DUB answer with no BREAK; a mute ACK or the host's answer after a
   BREAK of 180 us and a MAB of 16 us (segments), DE high around it.
   The response's checksum summed on the chip as its bytes go (the
   old's G-SUM16 workaround, the host's answer_sum, is not needed: it is
   still taken, as the answer's end, and dropped). The request to the
   host as the old's: pid, cc @ pdl, the header's sum, the checksum. *)
open Jscore
open Core
open Lib

let bit = 240
let us n = n * 60

let rdm_responder () =
  let rdm_tx = pin "rdm_tx" and rdm_de = pin "rdm_de" and rdm_rx = pin "rdm_rx" in
  proc "rdm_responder" [ (rdm_tx, `Out); (rdm_de, `Out); (rdm_rx, `In) ] (fun () ->
      let u0 = param "my_uid" 16 and u1 = param (Host.name "my_uid" 1) 16 and u2 = param (Host.name "my_uid" 2) 16 in
      let requests = chan ~depth:16 ~to_host:true "requests" and pd_bytes = chan ~depth:256 ~to_host:true "pd_bytes" and events = chan ~to_host:true "events" in
      let answer = chan ~depth:256 ~to_host:false "answer" and answer_sum = chan ~to_host:false "answer_sum" in
      let w = var "w" 16 and b = var "b" 8 and sum = var "sum" 16 and hsum = var "hsum" 16 and i = var "i" 3 and tn = var "tn" 8 and sd0 = var "sd0" 8 and sd1 = var "sd1" 8 in
      let cc = var "cc" 8 and p0 = var "p0" 8 and p1 = var "p1" 8 and pdl = var "pdl" 8 and ck = var "ck" 16 and ok = var "ok" 1 and bcm = var "bcm" 1 and bcx = var "bcx" 1 and bcu = var "bcu" 1 in
      let cl = var "cl" 2 and cu = var "cu" 2 and muted = var "muted" 1 and kind = var "kind" 2 and dub = var "dub" 1 and rtype = var "rtype" 8 and rpdl = var "rpdl" 8 and n = var "n" 8 and host = var "host" 1 in
      let uidb = table "uidb" (Array.make 6 0) and srct = table "srct" (Array.make 6 0) in
      let brk = Lib_misc.held_long ~f:(fun a _ -> not a) (Spin rdm_rx) (us 88) and hi = is_high rdm_rx and lo = is_low rdm_rx in
      let report e = Push (events, K e) in
      let char = [ Get (rdm_rx, w, 10); If (Op (Eq, Lib_async.char_stop w, K 0), [ Goto "Bad" ], []); Set (b, Lib_async.char_data w) ] in
      let add = Set (sum, Op (Add, R sum, R b)) in
      let ub = Idx (uidb, R i) in
      let send e = let cw, cn = Lib_async.char_word ~stop:2 (R b) in [ Set (b, e); Put (rdm_tx, tx_word cw cn, None) ] in
      let sends e = send e @ [ add ] in
      let loop6 name body next = [ { name; body = body @ [ Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, K 6), [ Goto name ], []); Goto next ] } ] in
      let field r = char @ [ add; Set (r, R b) ] in
      (* the transmission's end: the last word done, DE low *)
      let finish = [ Put (rdm_tx, Seg { level = `High; len = K 0 }, None); Put (rdm_tx, Seg { level = `High; len = K 0 }, None); Wait ([ (Taken rdm_tx, None) ], None); Put (rdm_de, Seg { level = `Low; len = K 0 }, None) ] in
      let de_high = Put (rdm_de, Seg { level = `High; len = K 0 }, None) in
      let rate = rate (K (bit / 2)) (K (bit / 2)) in
      [ { tr_name = "serve";
          blocks =
            [ { name = "init";
                body =
                  [ Config (rdm_tx, coder ~idle:High rate); Config (rdm_de, Lib_clocked.seg_pin ~idle:Low ()); Config (rdm_rx, coder ~start_on:Fall rate); Set (muted, K 0);
                    Store (uidb, K 0, Op (Shr, R u2, K 8)); Store (uidb, K 1, Ext (R u2, 0, 8)); Store (uidb, K 2, Op (Shr, R u1, K 8)); Store (uidb, K 3, Ext (R u1, 0, 8));
                    Store (uidb, K 4, Op (Shr, R u0, K 8)); Store (uidb, K 5, Ext (R u0, 0, 8)) ] };
              { name = "Wait_break"; body = [ On []; Abort (`Port rdm_rx); Wait ([ (Level brk, None) ], None) ] };
              (* MAB >= 8 us: a fall sooner is not a packet *)
              { name = "Mab"; body = [ On []; Abort (`Port rdm_rx); Wait ([ (Level hi, None) ], None); Wait ([ (Level lo, Some "Wait_break") ], Some (Within (us 8), Some "Packet")) ] };
              { name = "Packet";
                body =
                  [ Abort (`Cond brk); On [ (Fired brk, "Mab") ]; Put (rdm_rx, rx_word ~rep:true 10, None) ]
                  @ char @ [ If (Op (Ne, R b, K 0xCC), [ Goto "Skip" ], []); Set (sum, K 0xCC) ]
                  @ char @ [ If (Op (Ne, R b, K 0x01), [ Goto "Skip" ], []); add ]
                  @ char @ [ add; Set (i, K 0); Set (ok, K 1); Set (bcm, K 1); Set (bcx, K 1); Set (bcu, K 1) ] }
            ]
            (* the destination: this UID, or FFFF:FFFFFFFF, or this manufacturer's mmmm:FFFFFFFF *)
            @ loop6 "Dest"
                (char
                @ [ add; If (Op (Ne, R b, ub), [ Set (ok, K 0) ], []);
                    If (Op (Ltu, R i, K 2), [ If (Op (Ne, R b, K 0xFF), [ Set (bcx, K 0) ], []); If (Op (Ne, R b, ub), [ Set (bcu, K 0) ], []) ], [ If (Op (Ne, R b, K 0xFF), [ Set (bcm, K 0) ], []) ]) ])
                "Src0"
            @ [ { name = "Src0"; body = [ Set (i, K 0) ] } ]
            @ loop6 "Src" (char @ [ add; Store (srct, R i, R b) ]) "Hdr"
            @ [ { name = "Hdr";
                  body =
                    field tn @ char @ [ add ] @ char @ [ add ] @ field sd0 @ field sd1 @ field cc @ field p0 @ field p1 @ field pdl
                    @ [ Set (hsum, R sum); Set (dub, Op (And, Op (Eq, R cc, K 0x10), Op (And, Op (Eq, R p0, K 0), Op (Eq, R p1, K 1))));
                        Set (i, K 0); Set (cl, K 0); Set (cu, K 0); Set (n, R pdl); If (R dub, [], [ Goto "Pd" ]) ] } ]
            (* a DUB's lower, upper (cl / cu: 0 equal so far, 1 in range, 2 out) *)
            @ loop6 "Lo" (char @ [ add; If (Op (Eq, R cl, K 0), [ If (Op (Ltu, R b, ub), [ Set (cl, K 1) ], []); If (Op (Ltu, ub, R b), [ Set (cl, K 2) ], []) ], []) ]) "Up0"
            @ [ { name = "Up0"; body = [ Set (i, K 0) ] } ]
            @ loop6 "Up" (char @ [ add; If (Op (Eq, R cu, K 0), [ If (Op (Ltu, ub, R b), [ Set (cu, K 1) ], []); If (Op (Ltu, R b, ub), [ Set (cu, K 2) ], []) ], []) ]) "Ck"
            @ [ { name = "Pd"; body = [ If (Op (Eq, R n, K 0), [ Goto "Ck" ], []) ] @ char @ [ add; Push (pd_bytes, R b); Set (n, Op (Sub, R n, K 1)); Goto "Pd" ] };
                { name = "Ck";
                  body =
                    char @ [ Set (ck, Op (Shl, R b, K 8)) ] @ char
                    @ [ Set (ck, Op (Or, R ck, R b)); Abort (`Port rdm_rx); On []; Set (kind, K 0);
                        If (Op (Eq, Op (Or, R ok, Op (And, R bcm, Op (Or, R bcx, R bcu))), K 0), [ Goto "Wait_break" ], []);
                        If (Op (Or, Op (Eq, R cc, K 0x20), Op (Eq, R cc, K 0x30)),
                            [ Push (requests, Op (Or, Op (Shl, R p0, K 8), R p1)); Push (requests, Op (Or, Op (Shl, R cc, K 8), R pdl)); Push (requests, R hsum); Push (requests, R ck); report 8;
                              If (R ok, [ Set (kind, K 3); Goto "Respond" ], [ Goto "Wait_break" ]) ], []);
                        If (Op (Ne, R ck, R sum), [ report 0; Goto "Wait_break" ], []);
                        If (Op (And, R dub, Op (And, Op (Eq, R muted, K 0), Op (And, Op (Ne, R cl, K 2), Op (Ne, R cu, K 2)))), [ Set (kind, K 1) ], []);
                        If (Op (And, Op (Eq, R cc, K 0x10), Op (And, Op (Eq, R p0, K 0), Op (Eq, R p1, K 2))), [ Set (muted, K 1); report 3; If (R ok, [ Set (kind, K 2) ], []) ], []);
                        If (Op (And, Op (Eq, R cc, K 0x10), Op (And, Op (Eq, R p0, K 0), Op (Eq, R p1, K 3))), [ Set (muted, K 0); report 4; If (R ok, [ Set (kind, K 2) ], []) ], []) ] };
                { name = "Respond";
                  body =
                    [ If (Op (Eq, R kind, K 0), [ Goto "Wait_break" ], []); delay (us 200);
                      If (Op (Eq, R kind, K 2), [ Set (rtype, K 0); Set (rpdl, K 2); Set (host, K 0); Goto "Frame" ], []);
                      If (Op (Eq, R kind, K 3),
                          [ Wait ([ (Data answer_sum, None) ], Some (Within (us 1500), Some "No_answer")); Pop (answer, rtype); Pop (answer, rpdl); Pop (answer_sum, ck); Set (host, K 1); Goto "Frame" ], []);
                      (* the DUB answer: FE x 7, AA, the EUID, its encoded sum *)
                      Set (sum, K 0); de_high ]
                    @ List.concat (List.init 7 (fun _ -> send (K 0xFE)))
                    @ send (K 0xAA) @ [ Set (i, K 0) ] };
                { name = "Euid"; body = send (Op (Or, ub, K 0xAA)) @ [ add ] @ send (Op (Or, ub, K 0x55)) @ [ add; Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, K 6), [ Goto "Euid" ], []) ] };
                { name = "Ecs";
                  body =
                    [ Set (ck, R sum) ] @ send (Op (Or, Op (Shr, R ck, K 8), K 0xAA)) @ send (Op (Or, Op (Shr, R ck, K 8), K 0x55)) @ send (Op (Or, Ext (R ck, 0, 8), K 0xAA)) @ send (Op (Or, Ext (R ck, 0, 8), K 0x55))
                    @ finish @ [ report 5; Goto "Wait_break" ] };
                { name = "No_answer"; body = [ report 7; Goto "Wait_break" ] };
                (* BREAK 180 us, MAB 16 us, the header *)
                { name = "Frame";
                  body =
                    [ de_high; Put (rdm_tx, Seg { level = `Low; len = K (us 180) }, None); Put (rdm_tx, Seg { level = `High; len = K (us 16) }, None); Set (sum, K 0) ]
                    @ sends (K 0xCC) @ sends (K 0x01) @ sends (Op (Add, R rpdl, K 24)) @ [ Set (i, K 0) ] }
            ]
            @ loop6 "Rsrc" (sends (Idx (srct, R i))) "Ruid0"
            @ [ { name = "Ruid0"; body = [ Set (i, K 0) ] } ]
            @ loop6 "Ruid" (sends ub) "Rhdr"
            @ [ { name = "Rhdr";
                  body = sends (R tn) @ sends (R rtype) @ sends (K 0) @ sends (R sd0) @ sends (R sd1) @ sends (Op (Add, R cc, K 1)) @ sends (R p0) @ sends (R p1) @ sends (R rpdl) @ [ Set (n, R rpdl); If (R host, [], [ Goto "Rmute" ]) ] };
                { name = "Rpd"; body = [ If (Op (Eq, R n, K 0), [ Goto "Rsum" ], []); Pop (answer, b) ] @ sends (R b) @ [ Set (n, Op (Sub, R n, K 1)); Goto "Rpd" ] };
                (* the mute ACK's control field (E1.20 7.6.1): 0000 *)
                { name = "Rmute"; body = sends (K 0) @ sends (K 0) };
                { name = "Rsum"; body = [ Set (ck, R sum) ] @ send (Op (Shr, R ck, K 8)) @ send (Ext (R ck, 0, 8)) @ finish @ [ report 6; Goto "Wait_break" ] };
                { name = "Bad"; body = [ Abort (`Port rdm_rx); On []; report 2; Goto "Wait_break" ] };
                { name = "Skip"; body = [ Abort (`Port rdm_rx); On []; report 1; Goto "Wait_break" ] } ] } ])

let all = [ ("rdm_responder", rdm_responder, []) ]

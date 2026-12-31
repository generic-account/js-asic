(* CAN FD in the core: dsl/fanout/can_fd.ml (benches t_fanout_bus.ml
   can_fd, can_fd_arbitration), with the old host names, as the old board
   writes the frame (its GAPs): FD frames only (FDF 1; a classic frame or
   res = 1 is ignored until the bus is idle), CRC-21 always, the stuff
   count sent as 0000 (the old sc_gray: never written) and only its
   parity checked, the stuff count and CRC unstuffed (raw words). The
   old board's: one bit rate (125 kbit/s, 480 cycles a bit, sampled at
   360; resync Fall), BRS sent as the host gives it, at the one rate.

   The bit rate switch (BRS = 1, r5 W3d, tport 7): ~brs, the data phase
   at the coder's second pair (Word alt; the switch at BRS's sample point
   and the CRC delimiter's, below). Transmitter delay compensation (the
   secondary sample point, ISO 11898-1 11.3.3): ~tdc, each word it
   sends (to the CRC delimiter) also a shadow word on can_rx's own port
   (Lib.echo), whose grid follows the bus: the data phase is checked
   there, not by can_tx's read-back (the loop delay with the pads'
   cycles under one data bit: can_tx resyncs on its own late fall
   otherwise).

   Reading, the next word is put after the result of the one running
   (it still has its bit's rest, 120 cycles, and any stuff bit to go):
   so its length and code may depend on what that word read (the DLC
   picks data or the raw stuff count). A sender's arbitration words
   (SOF..IDE, and an extended ID's top 5 and the rest with RRS) are
   `Arb reads; lost, the node reads the winner's frame from there (the
   flag stays: a later port flag of that frame is not an error; [lostv]).

   Host words (low first): tx_heads / rx_heads h0 = id_ext[9:0] brs esi
   dlc, h1 = id[7:0] id_ext[17:10], h2 = (rx: valid) ide id[10:8]; the
   bytes before the head (tx_data, popped into a table at the head: a
   retry sends them again), as they come (rx_data; a frame in error
   pushes the head 0, the host drops the bytes since the last head).

   Fault confinement as can.ml's (simplified): an error sends the error
   flag (6 dominant, raw), counts (a transmitter 8, a receiver 1) and
   waits for the bus idle. *)
open Jscore
open Core
open Lib

(* [brs = Some (a, b, a2, b2)]: the bit rate switch (BRS = 1 frames; tport
   7's second pair, Lib.rate2 ~on_one): nominal (a, b), the data phase at
   (a2, b2) from BRS's sample point to the CRC delimiter's. The words that
   end at a switch end at BRS (FDF res BRS, then ESI DLC) and at the CRC
   delimiter (then the ACK slot and delimiter); a reader reads the data
   phase one word ahead (its next word queued before its Get: at the data
   rate a bit's rest is too short to put it after). A frame without BRS
   (a host's brs 0, or a sender's) stays at (a, b): the switch is the
   BRS bit read (on_one). GAP: a BRS frame of DLC 0 is ignored by a
   reader (Foreign): its next word (a data byte, or the raw stuff count
   for DLC 0) is queued before DLC's last bit is read. *)
let can_fd_node ?brs ?(tdc = false) ?(name = "can_fd_node") () =
  let can_tx = pin "can_tx" and can_rx = pin "can_rx" in
  let na, nb = match brs with Some (a, b, _, _) -> (a, b) | None -> (360, 120) in
  let nbit = na + nb in
  let fd = brs <> None in
  if tdc && not fd then invalid_arg "can_fd_node: tdc needs brs";
  proc name [ (can_tx, `Out); (can_rx, `In) ] (fun () ->
      let pending = result "pending" 1 and transmitted = result "transmitted" 1 and lostv = var "lostv" 1 in
      let tx_errors = result "tx_errors" 9 and rx_errors = result "rx_errors" 8 in
      let h = Array.init 3 (fun i -> var (Printf.sprintf "h%d" i) 16) in
      let f = Array.init 3 (fun i -> var (Printf.sprintf "f%d" i) 16) in
      let v = var "v" 16 and t = var "t" 16 and u = var "u" 16 and ok = var "ok" 1 in
      let crl = var "crl" 16 and crh = var "crh" 16 and k = var "k" 7 and len = var "len" 7 and have = var "have" 7 and a1 = var "a1" 13 in
      let tx_heads = chan ~to_host:false ~depth:6 "tx_heads" and tx_data = chan ~to_host:false ~depth:64 "tx_data" in
      let rx_heads = chan ~to_host:true ~depth:6 "rx_heads" and rx_data = chan ~to_host:true ~depth:64 "rx_data" in
      let txb = table "txb" (Array.make 64 0) in
      let dlcb = table "dlc_bytes" [| 0; 1; 2; 3; 4; 5; 6; 7; 8; 12; 16; 20; 24; 32; 48; 64 |] in
      let rx_high = is_high can_rx and rx_low = is_low can_rx in
      let bus_idle = stable_for rx_high (11 * nbit) in
      (* with brs a reader arms its read a bit before the bus is idle (11
         bits): a sender's SOF there finds every reader armed (a reader's
         read put after the SOF's edge would wait for the next fall) *)
      let rx_ready = if fd then stable_for rx_high (10 * nbit) else bus_idle in
      let timing = match brs with Some (a, b, a2, b2) -> rate2 ~on_one:true (K a) (K b) (K a2) (K b2) | None -> rate (K na) (K nb) in
      let can = coder ~idle:High ~msb:true ~resync:Fall ~read_from:can_rx ~code:Linecoder.can timing in
      let crc21 = { width = 21; poly = 0x102899; lsb = false } in
      (* the CRC (hi : lo, the state at the top) over the low k bits of x, the top first *)
      let step x k = Crc (crl, Some crh, crc21, x, k) in
      let feed x k = if k <= 8 then [ step (Op (Shl, x, K (8 - k))) k ] else [ step (Op (Shl, Op (Shr, x, K 8), K (16 - k))) (k - 8); step x 8 ] in
      (* [d]: a data-phase word (at the second pair with brs) *)
      let rd ?(raw = false) ?(last = false) ?(d = false) n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last; raw; alt = d && fd } in
      (* with tdc a data-phase word is not checked on can_tx (its read-back
         is a loop delay late): its shadow on can_rx's port checks it *)
      let txw ?(check = `Mon) ?(read = false) ?(raw = false) ?(last = false) ?(d = false) x n =
        let check = if tdc && d && check = `Mon then `No else check in
        Word { v = x; n = K n; drive = true; read; check; rep = false; last; raw; alt = d && fd }
      in
      let put it = Put (can_tx, it, None) in
      (* a sent word, and with tdc its shadow on can_rx's port (Lib.echo:
         the expected levels, stuff bits included; a read on can_rx's
         grid, which follows the bus: the secondary sample point) *)
      let send ?check ?read ?raw ?(last = false) ?(slast = false) ?(d = false) x n =
        put (txw ?check ?read ?raw ~last ~d x n) :: (if tdc then [ Put (can_rx, echo (txw ?raw ~last:slast ~d x n), None) ] else [])
      in
      let abort_rx = if tdc then [ Abort (`Port can_rx) ] else [] in
      let get n = Get (can_tx, v, n) in
      let inc r = Set (r, Op (Add, R r, K 1)) in
      let err_rx =
        [ Push (rx_heads, K 0); Push (rx_heads, K 0); Push (rx_heads, K 0); inc rx_errors;
          If (Op (Eq, R rx_errors, K 0), [ Set (rx_errors, K 255) ], []); Goto "Error_flag" ]
      in
      let err_tx = [ Set (tx_errors, Op (Add, R tx_errors, K 8)); Goto "Error_flag" ] in
      let err = [ If (R transmitted, err_tx, err_rx) ] in
      let flags = if tdc then Op (Or, Ev (Flag can_tx), Ev (Flag can_rx)) else Ev (Flag can_tx) in
      let flag_err = [ If (Op (And, flags, Op (Xor, R lostv, K 1)), err, []) ] in
      (* SOF..IDE read (v): the CRC from here, the head's ID *)
      let got1 =
        [ Set (crh, K 0x8000); Set (crl, K 0) ] @ feed (R v) 14
        @ [ If (Ext (R v, 13, 1), err, []);
            Set (f.(2), Op (Or, Op (Shl, Ext (R v, 0, 1), K 3), Ext (R v, 10, 3)));
            Set (f.(1), Op (Shl, Ext (R v, 2, 8), K 8)); Set (f.(0), K 0) ]
      in
      let got_top5 = feed (R v) 5 @ [ Set (f.(1), Op (Or, R f.(1), Op (Shl, Ext (R v, 0, 5), K 3))) ] in
      (* id_ext[12:0] RRS *)
      let got14 = feed (R v) 14 @ [ Set (f.(1), Op (Or, R f.(1), Ext (R v, 11, 3))); Set (f.(0), Op (Shl, Ext (R v, 1, 10), K 6)) ] in
      (* FDF res BRS ESI DLC (8) *)
      let got_ctl =
        feed (R v) 8
        @ [ If (Op (Ne, Ext (R v, 6, 2), K 2), [ Goto "Foreign" ], []);
            Set (f.(0), Op (Or, R f.(0), Ext (R v, 0, 6))); Set (len, Idx (dlcb, Ext (R v, 0, 4))); Set (k, K 0) ]
      in
      (* the SOF: an arbitration word of 1 (it cannot lose), read back *)
      let sof = send ~check:`Arb ~read:true (K 0) 1 in
      let got_sof = [ Wait ([ (Result can_tx, None) ], None); get 1 ] in
      (* the head off the queue; the first arbitration word (ID, bit 12, IDE) into a1 *)
      let fetch =
        [ Pop (tx_heads, h.(0)); Pop (tx_heads, h.(1)); Pop (tx_heads, h.(2));
          (* id (11) = h2[2:0] h1[15:8] *)
          Set (a1, Op (Or, Op (Shl, Ext (R h.(2), 0, 3), K 10), Op (And, Op (Shr, R h.(1), K 6), K 0x3FC)));
          If (Ext (R h.(2), 3, 1), [ Set (a1, Op (Or, R a1, K 3)) ], []);
          Set (have, K 0); Set (pending, K 1) ]
      in
      let wait_got ~lost n = [ Wait ([ (Flag can_tx, Some lost); (Result can_tx, None) ], None); get n ] in
      (* t := FDF 1, res 0, BRS, ESI (passive), DLC *)
      let ctl =
        [ Set (t, Op (Ltu, K 127, R tx_errors)); Set (u, Op (Ltu, K 127, R rx_errors)); Set (t, Op (Shl, Op (Or, R t, R u), K 4));
          Set (t, Op (Or, R t, Ext (R h.(0), 0, 4))); Set (t, Op (Or, R t, Op (Shl, Ext (R h.(0), 5, 1), K 5))); Set (t, Op (Or, R t, K 0x80)) ]
      in
      (* the control word sent: FDF res BRS ESI DLC (t); with brs two
         words, the switch at BRS: FDF res BRS, then (after [ctl2]) ESI DLC *)
      (* reading it: FDF res BRS (ctl_rd1), ESI DLC[3:1] (ctl_rd2), then Rxb_ctl *)
      let ctl_rd1 = if fd then [ put (rd 3) ] else [ put (rd 8) ] in
      let ctl_rd2 = if fd then [ put (rd ~d:true 4) ] else [] in
      let rx_ctl = if fd then "Rxb_ctl" else "Rx_ctl" in
      let ctl1 = if fd then send (Op (Shr, R t, K 5)) 3 else [ put (txw (R t) 8) ] in
      let ctl2 = if fd then send ~d:true (Ext (R t, 0, 5)) 5 else [] in
      [ { tr_name = "node";
          blocks =
            [ { name = "Start"; body = Config (can_tx, can) :: (if tdc then [ Config (can_rx, coder ~msb:true ~resync:Fall ~code:Linecoder.can timing) ] else []) };
              (* the bus idle (11 recessive bits); a frame to send is fetched meanwhile *)
              { name = "Start_w";
                body =
                  [ If (R pending, [ Wait ([ (Level bus_idle, Some "Idle") ], None) ], []);
                    Wait ([ (Level rx_ready, Some "Idle"); (Data tx_heads, None) ], None) ]
                  @ fetch @ [ Goto "Start_w" ] };
              (* armed: a read from the next SOF's edge (from idle the word
                 waits for an edge). A frame to send: its SOF at once (the
                 old board's time; a head fetched now is fetched while its
                 SOF goes) *)
              { name = "Idle";
                body =
                  [ Abort (`Port can_tx) ] @ abort_rx @ [ Set (lostv, K 0);
                    If (R pending, sof @ [ Set (transmitted, K 1); Goto "Load" ], []);
                    put (rd 14);
                    Wait ([ (Level rx_low, Some "Rx1"); (Data tx_heads, None) ], None);
                    Abort (`Port can_tx) ] @ sof @ [ Set (transmitted, K 1) ]
                  @ fetch };
              (* our frame: after the SOF, ID..IDE (bit 12: SRR if extended,
                 else RRS 0) and, extended, the ID's rest, as arbitration
                 words; their read-back (the bus) feeds the CRC *)
              { name = "Load";
                body =
                  send ~check:`Arb ~read:true (R a1) 13
                  @ [ If (Ext (R h.(2), 3, 1), [ Goto "Load_ext" ], []);
                    ] @ ctl @ ctl1
                  @ got_sof @ wait_got ~lost:"Lost1" 13 @ ctl2 @ got1 @ feed (R t) 8 @ [ Goto "Tx_data" ] };
              { name = "Load_ext";
                body =
                  (Set (t, Ext (R h.(1), 3, 5)) :: send ~check:`Arb ~read:true (R t) 5)
                  @ got_sof @ wait_got ~lost:"Lost1" 13 @ got1
                  @ [ (* id_ext[12:0] = h1[2:0] h0[15:6], RRS 0 *)
                      Set (t, Op (Or, Op (Shl, Ext (R h.(1), 0, 3), K 10), Ext (R h.(0), 6, 10))); Set (t, Op (Shl, R t, K 1));
                    ] @ send ~check:`Arb ~read:true (R t) 14 @ [ ]
                  @ wait_got ~lost:"Lost2" 5 @ got_top5
                  @ ctl @ ctl1
                  @ wait_got ~lost:"Lost3" 14 @ ctl2 @ got14 @ feed (R t) 8 };
              { name = "Tx_data"; body = [ Set (len, Idx (dlcb, Ext (R h.(0), 0, 4))); Set (k, K 0) ] };
              { name = "Tx_byte";
                body =
                  [ If (Op (Eq, R k, R len), [ Goto "Tx_crc" ], []);
                    (* the bytes come off tx_data as they go, into the table for a retry *)
                    If (Op (Ltu, R k, R have), [ Set (t, Idx (txb, R k)) ], [ Pop (tx_data, t); Store (txb, R k, R t); inc have ]);
                  ] @ send ~d:true (R t) 8 @ feed (R t) 8 @ [ inc k; Goto "Tx_byte" ] };
              (* the stuff count (0000), the CRC, raw; CRC delimiter, ACK,
                 ACK delimiter read back (raw), the EOF *)
              { name = "Tx_crc";
                body =
                  send ~d:true ~raw:true (K 0) 4 @ feed (K 0) 4
                  @ send ~d:true ~raw:true (R crh) 16 @ [ Set (t, Op (Shr, R crl, K 11)) ] @ send ~d:true ~raw:true (R t) 5
                  @ (if fd then
                       (* the CRC delimiter (its sample point the switch back), then ACK and its delimiter read back *)
                       (* the shadow's last: the CRC delimiter (can_rx's port idle after it) *)
                       send ~d:true ~check:`No ~raw:true ~slast:true (K 1) 1
                       @ [ put (txw ~check:`No ~read:true ~raw:true (K 0b11) 2);
                         put (txw ~raw:true ~last:true (K 0x7F) 7);
                         Wait ([ (Result can_tx, None) ], None); get 2;
                         If (Op (Ne, R v, K 0b01), [ If (Op (Eq, Ext (R v, 1, 1), K 1), [ Set (tx_errors, Op (Add, R tx_errors, K 8)); Goto "Error_flag" ], err_tx) ], []) ]
                     else
                       [ put (txw ~check:`No ~read:true ~raw:true (K 0b111) 3);
                         put (txw ~raw:true ~last:true (K 0x7F) 7);
                         Wait ([ (Result can_tx, None) ], None); get 3;
                         If (Op (Ne, R v, K 0b101), [ If (Op (Eq, Ext (R v, 1, 1), K 1), [ Set (tx_errors, Op (Add, R tx_errors, K 8)); Goto "Error_flag" ], err_tx) ], []) ])
                  @ [
                      Wait ([ (Taken can_tx, None) ], None) ]
                  @ flag_err
                  @ [ Set (pending, K 0); If (Op (Ne, R tx_errors, K 0), [ Set (tx_errors, Op (Sub, R tx_errors, K 1)) ], []); put (rd ~raw:true ~last:true 2); Goto "Intermission" ] };
              (* lost: the word goes on as a read (its queued word dropped),
                 and repeats unless the next read is queued by its end: put
                 before its get (after IDE: the extended ID's top 5, or the
                 control field's first 5 and 3 more; a loss in a word's last
                 bit is not followed) *)
              { name = "Lost1";
                body =
                  (if fd then
                     (* FDF res BRS (3) or the extended ID's top 5 as 3 and 2 *)
                     (abort_rx @ [ Set (transmitted, K 0); Set (lostv, K 1) ]) @ [ put (rd 3); get 13;
                       If (Ext (R v, 0, 1), [ put (rd 2) ] @ got1 @ [ get 3; Set (u, R v); get 2; Set (v, Op (Or, Op (Shl, R u, K 2), R v)); put (rd 14) ] @ got_top5 @ [ Goto "Rx_ext3" ], []) ]
                     @ ctl_rd2 @ got1 @ [ Goto "Rxb_ctl" ]
                   else
                     (abort_rx @ [ Set (transmitted, K 0); Set (lostv, K 1) ]) @ [ put (rd 5); get 13; If (Ext (R v, 0, 1), got1 @ [ Goto "Rx_ext2" ], []) ]
                     @ got1 @ [ get 5; Set (u, R v); put (rd 3); get 3; Set (v, Op (Or, Op (Shl, R u, K 3), R v)); Goto "Rx_ctl_b" ]) };
              { name = "Lost2"; body = (abort_rx @ [ Set (transmitted, K 0); Set (lostv, K 1) ]) @ [ put (rd 14); get 5 ] @ got_top5 @ [ Goto "Rx_ext3" ] };
              { name = "Lost3"; body = abort_rx @ [ Set (transmitted, K 0); Set (lostv, K 1) ] @ ctl_rd1 @ [ get 14 ] @ ctl_rd2 @ got14 @ [ Goto rx_ctl ] };
              (* ---- reading a frame: each word put once the one before has
                 read (with brs the data phase one word ahead) ---- *)
              { name = "Rx1"; body = [ Set (transmitted, K 0); get 14 ] };
              { name = "Rx_id"; body = [ If (Ext (R v, 0, 1), [ put (rd 5) ] @ got1 @ [ Goto "Rx_ext2" ], []) ] @ ctl_rd1 @ ctl_rd2 @ got1 @ [ Goto rx_ctl ] };
              { name = "Rx_ext2"; body = [ get 5; put (rd 14) ] @ got_top5 };
              { name = "Rx_ext3"; body = [ get 14 ] @ ctl_rd1 @ ctl_rd2 @ got14 @ [ Goto rx_ctl ] };
              (* DLC 0: the stuff count next, else the data *)
              { name = "Rx_ctl"; body = [ get 8 ] };
              { name = "Rx_ctl_b"; body = [ If (Op (Eq, Ext (R v, 0, 4), K 0), [ put (rd ~raw:true 4) ] @ got_ctl @ [ Goto "Rx_sc" ], []); put (rd 8) ] @ got_ctl };
              { name = "Rx_byte";
                body =
                  [ get 8; inc k;
                    If (Op (Eq, R k, R len), [ put (rd ~raw:true 4); Push (rx_data, R v) ] @ feed (R v) 8 @ [ Goto "Rx_sc" ], []);
                    put (rd 8); Push (rx_data, R v) ] @ feed (R v) 8 @ [ Goto "Rx_byte" ] };
              (* the stuff count (its even parity), the CRC: 16 and 5, raw *)
              { name = "Rx_sc"; body = [ get 4; put (rd ~raw:true 16); Set (ok, Op (Xor, Par (R v), K 1)) ] @ feed (R v) 4 };
              { name = "Rx_crc"; body = [ get 16; put (rd ~raw:true 5); Set (u, R v); get 5; put (rd ~raw:true 1); Goto "Rx_ack" ] };
              (* ---- brs: the control field as FDF res BRS (3, its last
                 read the switch), ESI DLC[3:1] (4) and DLC[0] (1) ---- *)
              { name = "Rxb_ctl";
                body =
                  [ put (rd ~d:true 1); get 3; Set (u, R v); If (Op (Ne, Ext (R v, 1, 2), K 2), [ Goto "Foreign" ], []);
                    get 4; Set (t, R v); put (rd ~d:true 8) (* the first byte (DLC 0: GAP) *); get 1;
                    Set (v, Op (Or, Op (Or, Op (Shl, R u, K 5), Op (Shl, R t, K 1)), R v)) ]
                  @ got_ctl
                  @ [ If (Op (Eq, R len, K 0), [ Goto "Foreign" ], []);
                      If (Op (Eq, R len, K 1), [ put (rd ~raw:true ~d:true 4) ], [ put (rd ~d:true 8) ]) ] };
              (* byte k got; the item two on queued: a byte, the stuff count, CRC[20:5] *)
              { name = "Rxb_byte";
                body =
                  [ get 8; inc k; Set (u, Op (Add, R k, K 1));
                    If (Op (Ltu, R u, R len), [ put (rd ~d:true 8) ], [ If (Op (Eq, R u, R len), [ put (rd ~raw:true ~d:true 4) ], [ put (rd ~raw:true ~d:true 16) ]) ]);
                    Push (rx_data, R v) ] @ feed (R v) 8 @ [ If (Op (Eq, R k, R len), [ Goto "Rxb_sc" ], []); Goto "Rxb_byte" ] };
              { name = "Rxb_sc"; body = [ get 4; put (rd ~raw:true ~d:true 5); Set (ok, Op (Xor, Par (R v), K 1)) ] @ feed (R v) 4 };
              (* CRC[20:5] got: the CRC delimiter queued (the switch back at its sample point), then CRC[4:0] *)
              { name = "Rxb_crc"; body = [ get 16; put (rd ~raw:true ~d:true 1); Set (u, R v); get 5 ] };
              { name = "Rx_ack";
                body =
                  [ Set (ok, Op (And, R ok, Op (And, Op (Eq, R u, R crh), Op (Eq, R v, Op (Shr, R crl, K 11)))));
                    (* the ACK slot: a receiver whose CRC matched drives it dominant *)
                    If (Op (Xor, R ok, K 1), [ put (rd ~raw:true 1); Goto "Rx_nack" ], []);
                    put (txw ~check:`No ~raw:true (K 0) 1);
                    get 1; put (rd ~raw:true 1); If (Op (Eq, R v, K 0), err, []) (* the CRC delimiter *);
                    get 1; put (rd ~raw:true ~last:true 7); If (Op (Eq, R v, K 0), err, []) (* the ACK delimiter *) ]
                  @ flag_err
                  @ [ get 7; put (rd ~raw:true ~last:true 2); If (Op (Ne, Ext (R v, 1, 6), K 0x3F), err, []); Goto "Deliver" ] };
              (* a CRC error: the ACK slot read, the error after the ACK delimiter *)
              (* the ACK delimiter the last read (the error flag after it a
                 thread's turn later, not an underrun) *)
              { name = "Rx_nack"; body = [ get 1; put (rd ~raw:true ~last:true 1); get 1; get 1 ] @ err };
              { name = "Deliver";
                body =
                  [ Push (rx_heads, R f.(0)); Push (rx_heads, R f.(1)); Push (rx_heads, Op (Or, R f.(2), K 0x10));
                    If (Op (Ltu, K 127, R rx_errors), [ Set (rx_errors, K 119) ], [ If (Op (Ne, R rx_errors, K 0), [ Set (rx_errors, Op (Sub, R rx_errors, K 1)) ], []) ]);
                    Goto "Intermission" ] };
              { name = "Intermission";
                body = [ If (R pending, [ Goto "Inter_send" ], []); Wait ([ (Result can_tx, None) ], None); get 2; If (Op (Ne, R v, K 3), err, []); Goto "Idle" ] };
              (* a frame waiting: its SOF after the 3rd bit (a segment from bit 2
                 on; another node's SOF in bit 3 is not followed: ours comes
                 a bit later) *)
              { name = "Inter_send";
                body =
                  [ get 2; If (Op (Ne, R v, K 3), err, []);
                    (* a lost flag of the frame just read stays until an Abort:
                       here, at bit 2's sample point; bit 2's rest and bit 3
                       recessive as a segment (less the 3 cycles from idle) *)
                    Abort (`Port can_tx) ] @ abort_rx @ [ put (Seg { level = `High; len = K 597 }) ] @ sof @ [
                    Set (transmitted, K 1); Set (lostv, K 0); Goto "Load" ] };
              (* a classic frame or res = 1: ignored until the bus is idle *)
              { name = "Foreign"; body = (Abort (`Port can_tx) :: abort_rx) @ [ Goto "Start" ] };
              { name = "Error_flag";
                body = (Abort (`Port can_tx) :: abort_rx) @ [ put (txw ~check:`No ~raw:true ~last:true (K 0) 6); Wait ([ (Taken can_tx, None) ], None); Goto "Start" ] } ] } ])

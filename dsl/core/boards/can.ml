(* CAN 2.0 in the core: dsl/examples/can.ml (benches t_basic.ml can,
   can_arbitration), with the old host names. 60 MHz, 120 cycles a bit,
   sampled at 90; each recessive-to-dominant edge re-times the bit
   (resync Fall). The port is on can_tx, reading can_rx (read_from: the
   transceiver's loop), under Linecoder's CAN code (a stuff bit after 5
   equal) from SOF to the CRC; the CRC delimiter, ACK, EOF and error
   flags are raw words.

   The frame is read in words whose lengths are known one word ahead (a
   port holds 2 items: the next is always queued before the one running
   ends): SOF..IDE (14), then r0 DLC (5) or the extended ID's top 5,
   its rest with RTR r1 (15), r0 DLC (5); then the data and the CRC as
   dlc + 1 words of 8 and one of 7; then the raw CRC delimiter, the ACK
   slot (driven dominant by a receiver whose CRC matched), the ACK
   delimiter and the EOF.

   A sender's arbitration field goes as read words with the `Arb check
   (the SOF alone, then ID..IDE (13) and so on): losing it (the port's
   lost flag) the word goes on as a read and the node reads the winner's
   frame from there (the vars hold the winner's), delivers it and sends
   its own after the intermission. The lost flag stays (flags clear only
   by Abort), so a port flag later in that frame is not taken as an error.
   Won, each arbitration word's read-back is compared with what was sent
   (a dominant bit read recessive: a bit error; the owner's B, r5 W10c);
   the stuff bits in the field are the coder's and not compared (the
   port's `Arb takes only the cells that take a bit). Our EOF is
   monitored to its end (the owner's A): a dominant bit in it is a bit
   error, and the frame is sent (pending cleared) only after it.

   Timing as the old board's: a frame to send is fetched while the bus
   goes idle (or, arriving at an idle bus, while its SOF goes: the SOF is
   put at once, the next word built in its bit); a retry's SOF follows the
   3 intermission bits: 2 read, then (the port aborted: the lost flag
   cleared) the rest a recessive segment (another node's SOF in bit 3
   is not followed: ours comes a bit later). The data go through tables (txd,
   rxd: byte k in word k/2, high half first).

   Host words (a 99-bit value, low word first): w0..w3 data[15:0] ..
   data[63:48] (byte 0 = data[63:56], first on the wire), w4 = id_ext[10:0]
   rtr dlc, w5 = id[8:0] id_ext[17:11], w6 = ide id[10:9].

   Fault confinement (not in the benches, simplified here): an error
   (a stuff, bit, form or CRC error, the port's flags) sends an error
   flag (6 dominant, raw) and counts as in 12.1.4.2 (a transmitter 8, a
   receiver 1); the node then waits for the bus idle (11 recessive bits).
   The old board's rules 2 and 6 (the bits after a flag), overload
   frames, the passive flag and bus-off recovery are not here. *)
open Jscore
open Core
open Lib

let can_node () =
  let can_tx = pin "can_tx" and can_rx = pin "can_rx" in
  proc "can_node" [ (can_tx, `Out); (can_rx, `In) ] (fun () ->
      let pending = result "pending" 1 and transmitted = result "transmitted" 1 and lostv = var "lostv" 1 in
      let tx_errors = result "tx_errors" 9 and rx_errors = result "rx_errors" 8 in
      (* the head's w4 w5 w6; its data (w3 .. w0: bytes 0 1 .. 6 7) in a table *)
      let w4 = var "w4" 16 and w5 = var "w5" 16 and w6 = var "w6" 16 in
      let dt = table "txd" (Array.make 4 0) and a1 = var "a1" 13 in
      (* the frame read: the same layout *)
      let f4 = var "f4" 16 and f5 = var "f5" 16 and f6 = var "f6" 16 in
      let rt = table "rxd" (Array.make 4 0) in
      let v = var "v" 16 and crc = var "crc" 16 and n = var "n" 4 and len = var "len" 4 and k = var "k" 4 in
      let ide = result "ide" 1 and dlc = result "dlc" 4 and t = var "t" 16 in
      let tx_queue = chan ~to_host:false ~depth:16 "tx_queue" and rx_frames = chan ~to_host:true ~depth:16 "rx_frames" in
      let rx_high = is_high can_rx and rx_low = is_low can_rx in
      let bus_idle = stable_for rx_high (11 * 120) in
      let can = coder ~idle:High ~msb:true ~resync:Fall ~read_from:can_rx ~code:Linecoder.can (rate (K 90) (K 30)) in
      let crc15 = { width = 15; poly = 0x4599; lsb = false } in
      (* CRC over the low k bits of x, first the top (MSB first: the op
         takes a byte's top bits) *)
      let feed x k =
        if k <= 8 then [ Crc (crc, None, crc15, Op (Shl, x, K (8 - k)), k) ]
        else [ Crc (crc, None, crc15, Op (Shl, Op (Shr, x, K 8), K (16 - k)), k - 8); Crc (crc, None, crc15, x, 8) ]
      in
      let rd ?(raw = false) ?(last = false) n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last; raw; alt = false } in
      let txw ?(check = `Mon) ?(read = false) ?(raw = false) ?(last = false) x n = Word { v = x; n = K n; drive = true; read; check; rep = false; last; raw; alt = false } in
      let put it = Put (can_tx, it, None) in
      let get n = Get (can_tx, v, n) in
      let err_rx = [ Set (rx_errors, Op (Add, R rx_errors, K 1)); If (Op (Eq, R rx_errors, K 0), [ Set (rx_errors, K 255) ], []); Goto "Error_flag" ] in
      let err_tx = [ Set (tx_errors, Op (Add, R tx_errors, K 8)); Goto "Error_flag" ] in
      let err = [ If (R transmitted, err_tx, err_rx) ] in
      (* a flag set while reading (a stuff error: the code's violation) *)
      (* after a loss the lost flag stays (flags clear only by Abort): not an error *)
      let flag_err = [ If (Op (And, Ev (Flag can_tx), Op (Xor, R lostv, K 1)), err, []) ] in
      (* SOF..IDE read (v): the CRC from here, the fields into f6 f5 f4 *)
      let got1 =
        [ Set (crc, K 0) ] @ feed (R v) 14
        @ [ If (Ext (R v, 13, 1), err, []);
            Set (ide, Ext (R v, 0, 1));
            Set (f6, Op (Or, Op (Shl, R ide, K 2), Ext (R v, 11, 2)));
            Set (f5, Op (Shl, Ext (R v, 2, 9), K 7));
            Set (f4, Op (Shl, Ext (R v, 1, 1), K 4)) ]
      in
      let got_top5 = feed (R v) 5 @ [ Set (f5, Op (Or, R f5, Op (Shl, Ext (R v, 0, 5), K 2))) ] in
      (* id_ext[12:0] rtr r1: f5[1:0] f4[15:5], rtr f4 bit 4 *)
      let got15 = feed (R v) 15 @ [ Set (f5, Op (Or, R f5, Ext (R v, 13, 2))); Set (f4, Op (Or, Op (Shl, Ext (R v, 2, 11), K 5), Op (Shl, Ext (R v, 1, 1), K 4))) ] in
      (* the head off the queue: the data into the table, the first
         arbitration word (ID, bit 12, IDE) into a1 *)
      let fetch =
        List.concat_map (fun i -> [ Pop (tx_queue, t); Store (dt, K i, R t) ]) [ 3; 2; 1; 0 ]
        @ [ Pop (tx_queue, w4); Pop (tx_queue, w5); Pop (tx_queue, w6);
            (* id (11) = w6[1:0] w5[15:7]; bit 12 = ide ? 1 : rtr (w4 bit 4) *)
            Set (a1, Op (Or, Op (Shl, Ext (R w6, 0, 2), K 11), Op (And, Op (Shr, R w5, K 5), K 0x7FC)));
            If (Ext (R w6, 2, 1), [ Set (a1, Op (Or, R a1, K 3)) ], [ Set (a1, Op (Or, R a1, Op (And, Op (Shr, R w4, K 3), K 2))) ]);
            Set (pending, K 1) ]
      in
      (* the SOF: an arbitration word of 1 (it cannot lose), read back *)
      let sof = txw ~check:`Arb ~read:true (K 0) 1 in
      (* a bit we sent dominant that reads recessive is a bit error (ISO
         11898-1 10.11.1; a recessive one read dominant is the port's
         loss): the arbitration words are read back and compared with
         what was sent, the SOF included (the owner's B, r5 W10c) *)
      let bit_err sent = [ If (Op (Ne, R v, sent), err_tx, []) ] in
      let got_sof = [ Wait ([ (Result can_tx, None) ], None); get 1 ] @ bit_err (K 0) in
      let wait_got ?sent ~lost n = [ Wait ([ (Flag can_tx, Some lost); (Result can_tx, None) ], None); get n ] @ match sent with Some x -> bit_err x | None -> [] in
      (* the extended ID's words, as sent: its top 5, then the rest with RTR, r1 *)
      let ext_top5 = Ext (R w5, 2, 5) in
      let ext15 = Op (Or, Op (Shl, Op (Or, Op (Shl, Ext (R w5, 0, 2), K 11), Ext (R w4, 5, 11)), K 2), Op (Shl, Ext (R w4, 4, 1), K 1)) in
      [ { tr_name = "node";
          blocks =
            [ { name = "Start"; body = [ Config (can_tx, can) ] };
              (* the bus idle (11 recessive bits); a frame to send is fetched meanwhile *)
              { name = "Start_w";
                body =
                  [ If (R pending, [ Wait ([ (Level bus_idle, Some "Idle") ], None) ], []);
                    Wait ([ (Level bus_idle, Some "Idle"); (Data tx_queue, None) ], None) ]
                  @ fetch @ [ Goto "Start_w" ] };
              (* armed: a read from the next SOF's edge (rsy: from idle the
                 word waits for an edge). A frame to send: its SOF at once
                 (the old board's time; a frame fetched now is fetched while
                 its SOF goes) *)
              { name = "Idle";
                body =
                  [ Abort (`Port can_tx); Set (lostv, K 0);
                    If (R pending, [ put sof; Set (transmitted, K 1); Goto "Load" ], []);
                    put (rd 14); put (rd 5);
                    Wait ([ (Level rx_low, Some "Rx1"); (Data tx_queue, None) ], None);
                    Abort (`Port can_tx); put sof; Set (transmitted, K 1) ]
                  @ fetch };
              (* our frame: SOF..IDE (bit12: SRR in an extended frame, else
                 RTR) and, extended, the rest of the ID, as arbitration
                 words; their read-back (the bus) feeds the CRC and f *)
              { name = "Load";
                body =
                  [ put (txw ~check:`Arb ~read:true (R a1) 13); Set (ide, Ext (R w6, 2, 1));
                    (* one branch: the schedule check follows each as a path *)
                    If (R ide, [ Goto "Load_ext" ], []);
                    Set (t, Ext (R w4, 0, 4)); put (txw (R t) 5) ]
                  @ got_sof @ wait_got ~sent:(R a1) ~lost:"Lost1" 13 @ got1 @ feed (R t) 5 @ [ Goto "Tx_data" ] };
              { name = "Load_ext";
                body =
                  [ Set (t, Ext (R w5, 2, 5)); put (txw ~check:`Arb ~read:true (R t) 5) ]
                  @ got_sof @ wait_got ~sent:(R a1) ~lost:"Lost1" 13 @ got1
                  @ [ (* id_ext (18) = w5[6:0] w4[15:5]: its top 5 (running), then 13 with rtr, r1 *)
                      Set (t, Op (Or, Op (Shl, Ext (R w5, 0, 2), K 11), Ext (R w4, 5, 11))); Set (t, Op (Shl, R t, K 2));
                      Set (t, Op (Or, R t, Op (Shl, Ext (R w4, 4, 1), K 1)));
                      put (txw ~check:`Arb ~read:true (R t) 15) ]
                  @ wait_got ~sent:ext_top5 ~lost:"Lost2" 5 @ got_top5
                  @ [ Set (t, Ext (R w4, 0, 4)); put (txw (R t) 5) ]
                  @ wait_got ~sent:ext15 ~lost:"Lost3" 15 @ got15 @ feed (R t) 5 };
              (* the data (dlc bytes, 8 at most; none for a remote frame), the CRC, CRC delimiter + ACK + ACK delimiter read back (raw), the EOF *)
              { name = "Tx_data";
                body =
                  [ Set (dlc, Ext (R w4, 0, 4)); If (Op (Ltu, K 8, R dlc), [ Set (dlc, K 8) ], []);
                    If (Op (And, Op (Xor, R ide, K 1), Ext (R w4, 4, 1)), [ Set (dlc, K 0) ], []); If (Op (And, R ide, Ext (R w4, 4, 1)), [ Set (dlc, K 0) ], []);
                    Set (k, K 0) ] };
              { name = "Tx_byte";
                body =
                  [ If (Op (Eq, R k, R dlc), [ Goto "Tx_crc" ], []);
                    (* byte k: table word k/2, its high half first *)
                    Set (t, Idx (dt, Op (Shr, R k, K 1)));
                    If (Ext (R k, 0, 1), [ Set (t, Ext (R t, 0, 8)) ], [ Set (t, Ext (R t, 8, 8)) ]);
                    put (txw (R t) 8) ]
                  @ feed (R t) 8 @ [ Set (k, Op (Add, R k, K 1)); Goto "Tx_byte" ] };
              { name = "Tx_crc";
                body =
                  [ Set (t, Op (Shr, R crc, K 1)); put (txw (R t) 15);
                    put (txw ~check:`No ~read:true ~raw:true (K 0b111) 3);
                    put (txw ~raw:true ~last:true (K 0x7F) 7);
                    Wait ([ (Result can_tx, None) ], None); get 3;
                    (* the CRC delimiter, the ACK (a receiver's dominant), the ACK delimiter; a bit error on our own bits *)
                    If (Op (Ne, R v, K 0b101), [ If (Op (Eq, Ext (R v, 1, 1), K 1), [ Set (tx_errors, Op (Add, R tx_errors, K 8)); Goto "Error_flag" ], err_tx) ], []);
                    Wait ([ (Taken can_tx, None) ], None) ]
                  @ flag_err
                  @ [ put (rd ~raw:true ~last:true 2);
                      (* our EOF sampled (the owner's A, r5 W10c): a dominant
                         bit in it (the monitored word's flag, at each
                         bit's sample point, the last at 6 x 120 + 90 from
                         its start) is a bit error, and the frame is sent
                         only at its end (840 cycles) *)
                      Wait ([ (Flag can_tx, Some "Tx_eof") ], Some (Within (7 * 120), None));
                      Set (pending, K 0); If (Op (Ne, R tx_errors, K 0), [ Set (tx_errors, Op (Sub, R tx_errors, K 1)) ], []); Goto "Intermission" ] };
              { name = "Tx_eof"; body = err_tx };
              (* lost: the word goes on as a read, its queued word
                 dropped: a read in its place, then on as a receiver *)
              { name = "Lost1"; body = [ Set (transmitted, K 0); Set (lostv, K 1); put (rd 5); get 13; Goto "Rx_id" ] };
              { name = "Lost2"; body = [ Set (transmitted, K 0); Set (lostv, K 1); put (rd 15); get 5 ] @ got_top5 @ [ Goto "Rx_ext2" ] };
              { name = "Lost3"; body = [ Set (transmitted, K 0); Set (lostv, K 1); put (rd 5); get 15 ] @ got15 @ [ Goto "Rx_ext3" ] };
              (* ---- reading a frame (ours lost, or another's) ---- *)
              { name = "Rx1"; body = [ Set (transmitted, K 0); get 14 ] };
              { name = "Rx_id"; body = got1 @ [ If (R ide, [ put (rd 15); get 5 ] @ got_top5 @ [ Goto "Rx_ext2" ], []); put (rd 8); get 5 ] @ feed (R v) 5 @ [ Goto "Rx_dlc" ] };
              { name = "Rx_ext2"; body = [ put (rd 5); get 15 ] @ got15 };
              { name = "Rx_ext3"; body = [ put (rd 8); get 5 ] @ feed (R v) 5 @ [ Goto "Rx_dlc" ] };
              (* v: r0 dlc; the data words of 8 (dlc of them, then the CRC's top 8) and the CRC's low 7 *)
              { name = "Rx_dlc";
                body =
                  [ Set (dlc, Ext (R v, 0, 4)); Set (f4, Op (Or, R f4, R dlc));
                    Set (len, R dlc); If (Op (Ltu, K 8, R len), [ Set (len, K 8) ], []);
                    If (Ext (R f4, 4, 1), [ Set (len, K 0) ], []);
                    Store (rt, K 0, K 0); Store (rt, K 1, K 0); Store (rt, K 2, K 0); Store (rt, K 3, K 0); Set (k, K 0) ] };
              { name = "Rx_byte";
                body =
                  [ If (Op (Eq, R k, R len), [ put (rd 7); Goto "Rx_crc" ], []); put (rd 8); get 8 ] @ feed (R v) 8
                  @ [ (* byte k: table word k/2 (0: data[63:48]), the high half first *)
                      If (Ext (R k, 0, 1), [ Set (t, Op (Or, Idx (rt, Op (Shr, R k, K 1)), R v)) ], [ Set (t, Op (Shl, R v, K 8)) ]);
                      Store (rt, Op (Shr, R k, K 1), R t);
                      Set (k, Op (Add, R k, K 1)); Goto "Rx_byte" ] };
              { name = "Rx_crc";
                body =
                  [ put (rd ~raw:true 1); get 8; Set (t, Op (Shl, R v, K 7)); get 7; Set (t, Op (Or, R t, R v));
                    Set (v, Op (Shr, R crc, K 1)); Set (n, Op (Eq, R t, R v));
                    (* the ACK slot: a receiver whose CRC matched drives it dominant *)
                    If (Op (Xor, R n, K 1), [ Goto "Rx_nack" ], []);
                    put (txw ~check:`No ~raw:true (K 0) 1);
                    put (rd ~raw:true 1);
                    get 1; If (Op (Eq, R v, K 0), err, []) (* the CRC delimiter *);
                    put (rd ~raw:true ~last:true 7);
                    get 1; If (Op (Eq, R v, K 0), err, []) (* the ACK delimiter *) ]
                  @ flag_err
                  @ [ get 7; put (rd ~raw:true ~last:true 2); If (Op (Ne, Ext (R v, 1, 6), K 0x3F), err, []);
                      (* the frame counts at the 6th EOF bit: fewer than 8 bytes sit at f's bottom: move them up *)
                      Goto "Deliver" ] };
              (* a CRC error: the ACK slot read (recessive), then the error after the ACK delimiter *)
              { name = "Rx_nack"; body = [ put (rd ~raw:true 1); get 1; put (rd ~raw:true 1); get 1; Wait ([ (Result can_tx, None) ], None); get 1 ] @ err };
              { name = "Deliver";
                body =
                  List.map (fun i -> Push (rx_frames, Idx (rt, K i))) [ 3; 2; 1; 0 ] @ [ Push (rx_frames, R f4); Push (rx_frames, R f5); Push (rx_frames, R f6) ]
                  @ [ If (Op (Ltu, K 127, R rx_errors), [ Set (rx_errors, K 119) ], [ If (Op (Ne, R rx_errors, K 0), [ Set (rx_errors, Op (Sub, R rx_errors, K 1)) ], []) ]);
                      Goto "Intermission" ] };
              (* 3 recessive bits; a pending frame goes then *)
              (* 2 recessive bits read after the EOF (put in its last bit: in
                 time to go on its grid; a dominant one: an
                 overload, here an error); the 3rd: Idle, armed for a SOF
                 (a pending frame goes then) *)
              { name = "Intermission";
                body = [ If (R pending, [ Goto "Inter_send" ], []); Wait ([ (Result can_tx, None) ], None); get 2; If (Op (Ne, R v, K 3), err, []); Goto "Idle" ] };
              (* a frame waiting: its SOF after the 3rd bit (a segment from bit 2
                 on; a SOF of another node in bit 3 is not followed: ours
                 comes a bit later) *)
              { name = "Inter_send";
                body =
                  [ get 2; If (Op (Ne, R v, K 3), err, []);
                    (* a lost flag of the frame just read stays until an Abort:
                       here, at bit 2's sample point; bit 2's rest and bit 3
                       recessive as a segment (less the 3 cycles from idle) *)
                    Abort (`Port can_tx); put (Seg { level = `High; len = K 147 }); put sof;
                    Set (transmitted, K 1); Set (lostv, K 0); Goto "Load" ] };
              { name = "Error_flag";
                body = [ Abort (`Port can_tx); put (txw ~check:`No ~raw:true ~last:true (K 0) 6); Wait ([ (Taken can_tx, None) ], None); Goto "Start" ] } ] } ])

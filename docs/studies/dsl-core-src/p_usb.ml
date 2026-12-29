(* dsl/fanout/usb_ls.ml (USB 1.1 low-speed device link layer, 40 cycles a
   bit) in core + library, on today's chip (default package): NRZI by the
   port's line-code table, the SYNC by the port's hunt, bit stuffing in
   software (one 1-bit item a bit: no stuffing in the port without
   r4-usbfs F2), the handshake and DATA heads as constant words (the
   library proves at build time that SYNC + PID never stuffs), the reply
   timed exactly from the EOP's end (a cond stamp + AT: the 2..6.5-bit
   turnaround is a deadline the schedule check sees).

   Routines are a library pattern: a return index in a var and a
   dispatch at the routine's end (no CALL in the core). *)
open Dslcore
open Core
open Lib

let proc = P_uart.proc
let bt n = 40 * n

(* SYNC (00000001) then the PID byte, LSB first, as one 16-bit word; and
   the ones it ends with (the stuffing run); a build error if it would
   stuff *)
let head_word pid =
  let byte = ((lnot pid land 0xF) lsl 4) lor pid in
  let w = 0x80 lor (byte lsl 8) in
  let run = ref 0 in
  for i = 0 to 15 do
    if (w lsr i) land 1 = 1 then (incr run; if !run >= 6 then invalid_arg "head_word: stuffs") else run := 0
  done;
  (w, !run)

let ack = 0x2 and nak = 0xA and stall = 0xE and data0 = 0x3 and data1 = 0xB and setup = 0xD and out_ = 0x1 and in_ = 0x9

let device () =
  let dp = pin "dp" and dm = pin "dm" in
  proc "usb_device" [ (dp, `Io, 0); (dm, `Io, 1) ] (fun () ->
      (* hot vars first: the lowering puts the most used in registers *)
      let b = var "b" 1 and run = var "run" 3 and acc = var "acc" 16 and n = var "n" 5 and ret = var "ret" 4 and crc = var "crc" 16 and txv = var "txv" 16 in
      let c8 = var "c8" 4 and t0 = var "t0" 16 in
      let pid = var "pid" 8 and addr = var "addr" 7 and endp = var "endp" 4 and out_count = var "out_count" 4 in
      let my_addr = var "my_addr" 7 and op = var "op" 2 and arg = var "arg" 7 and cmdw = var "cmdw" 9 in
      let stall0 = var "stall0" 1 and halt1 = var "halt1" 1 and was_setup = var "was_setup" 1 and good = var "good" 1 in
      let ep0_out_toggle = var "ep0_out_toggle" 1 and ep0_in_toggle = var "ep0_in_toggle" 1 and ep1_toggle = var "ep1_toggle" 1 in
      let ep0_ready = var "ep0_ready" 1 and ep0_len = var "ep0_len" 4 and ep1_ready = var "ep1_ready" 1 and ep1_len = var "ep1_len" 4 in
      let i = var "i" 4 in
      let ep0_data = table "ep0_data" (Array.make 8 0) and ep1_data = table "ep1_data" (Array.make 8 0) in
      let commands = chan ~to_host:false "commands" and ep0_in = chan ~to_host:false ~depth:18 "ep0_in" and ep1_in = chan ~to_host:false ~depth:18 "ep1_in" in
      let out_bytes = chan ~to_host:true ~depth:32 "out_bytes" and events = chan ~to_host:true "events" in
      (* conditions; entries 0-3 carry stamps *)
      let not_se0 = levels2 dp dm (fun a b -> a || b) in
      let se0 = levels2 dp dm (fun a b -> (not a) && not b) in
      let se0_seen = stable_for se0 13 in
      let dp_high = is_high dp in
      let bus_reset = stable_for se0 180 in
      let idle_j = levels2 dm dp (fun m p -> m && not p) in
      let suspend = stable_for idle_j 180_000 in
      let usb = coder ~code:(Table "nrzi") ~hunt:true (rate (K 20) (K 20)) in
      let report ev detail = Push (events, Op (Or, K (ev lsl 8), detail)) in
      (* ---- routines ---- *)
      let calls = Hashtbl.create 4 in
      let call r ~cont = let l = try Hashtbl.find calls r with Not_found -> [] in Hashtbl.replace calls r (l @ [ cont ]); [ Set (ret, K (List.length l)); Goto r ] in
      (* a placeholder, replaced once every call is known *)
      let dispatch r = [ Goto ("@ret:" ^ r) ] in
      let resolve blocks =
        let fix = function
          | Goto l when String.length l > 5 && String.sub l 0 5 = "@ret:" ->
              let r = String.sub l 5 (String.length l - 5) in
              (* the packet head's returns (registered last) are the tightest: test them first *)
              List.rev (List.mapi (fun k c -> If (Op (Eq, R ret, K k), [ Goto c ], [])) (try Hashtbl.find calls r with Not_found -> []))
          | st -> [ st ]
        in
        let rec fixl l = List.concat_map (function If (c, a, b) -> [ If (c, fixl a, fixl b) ] | st -> fix st) l in
        List.map (fun bl -> { bl with body = fixl bl.body }) blocks
      in
      (* one bit b read: drop a stuff bit, a stuff error (7 ones) goes to [err], else shift it in *)
      let rx_bit ~again ~err ~take =
        (* the 0 case first, so a 1 (the longer path) falls through to the shift *)
        [ If (Op (Eq, R b, K 0), [ If (Op (Eq, R run, K 6), [ Set (run, K 0); Goto again ], []); Set (run, K 0) ],
            [ Set (run, Op (Add, R run, K 1)); If (Op (Eq, R run, K 7), [ Goto err ], []) ]);
          Set (acc, Op (Or, Op (Shr, R acc, K 1), Op (Shl, R b, K 15))) ] @ take in
      let routines () =
        [ (* n bits into acc's top *)
          { name = "rx_bits"; body = [ Get (dm, b, 1) ] @ rx_bit ~again:"rx_bits" ~err:"Ignore" ~take:[ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "rx_bits" ], []) ] @ dispatch "rx_bits" } ]

      in
      (* the packet's head after the hunt: 2 bits came with the hunt word *)
      let head ~cont =
        (* the call's return index and n are set while the hunt runs, so the work after the first Get is short *)
        let set_ret, goto = match call "rx_bits" ~cont with [ a; b ] -> (a, b) | _ -> assert false in
        [ Put (dm, Word { v = K 0b01; n = K 2; drive = false; read = true; check = `No; rep = false; last = false }, None);
          Put (dm, rx_word ~rep:true 1, None);
          set_ret;
          Set (n, K 6);
          Get (dm, acc, 2);
          Set (run, K 0);
          If (Op (Eq, R acc, K 3), [ Set (run, K 3) ], [ Set (run, Op (Shr, R acc, K 1)) ]);
          Set (acc, Op (Shl, R acc, K 14));
          goto ]
      in
      let pid_ok = Op (Eq, Ext (R pid, 4, 4), Op (Xor, Ext (R pid, 0, 4), K 0xF)) in
      let pid_is p = Op (Eq, Ext (R pid, 0, 4), K p) in
      let eop =
        [ Put (dm, Seg { level = Low; len = K (bt 2) }, None);
          Put (dm, Seg { level = High; len = K (bt 1) }, None);
          Put (dp, Seg { level = Low; len = K 0 }, None) (* the SE0 segment has started: D+ low with it *);
          Put (dm, Seg { level = Released; len = K 0 }, None);
          Put (dp, Seg { level = Released; len = K 0 }, None) ]
      in
      (* 7.1.18: answer 2 bit times after the EOP's end, exactly (stamp + AT) *)
      let respond p =
        let w, _ = head_word p in
        [ Set (t0, Op (Add, R t0, K (bt 2))); Put (dm, tx_word (K w) 16, Some t0) ] @ eop @ [ Goto "Idle" ]
      in
      let end_of_packet ~fail =
        [ Wait ([ (Level se0_seen, None) ], Some (Within (bt 3), fail)); Abort (`Port dm); Abort (`Cond not_se0);
          Wait ([ (Level not_se0, None) ], Some (Within (bt 3), fail)); Stamp (t0, `Rise not_se0) ]
      in
      let next_packet = Wait ([ (Level dp_high, None) ], Some (Within (bt 16), "Idle")) in
      let serve_in ~ep ~halted ~queue ~ready ~len ~data ~toggle =
        let l s = Printf.sprintf "In%d_%s" ep s in
        [ { name = l "go";
            body =
              [ If (R halted, respond stall, []);
                If (Op (And, Op (Xor, R ready, K 1), Op (Xor, Ev (Data queue), K 1)), respond nak, []);
                If (Op (Eq, R ready, K 0),
                    [ Pop (queue, len); Set (i, K 0) ], []);
                Goto (l "fill") ] };
          (* a packet's bytes from the FIFO into the endpoint's buffer, once *)
          { name = l "fill"; body = [ If (R ready, [ Goto (l "send") ], []); If (Op (Eq, R i, R len), [ Set (ready, K 1); Goto (l "send") ], []); Pop (queue, txv); Store (data, R i, R txv); Set (i, Op (Add, R i, K 1)); Goto (l "fill") ] };
          { name = l "send";
            body =
              (let w0, r0 = head_word data0 and w1, r1 = head_word data1 in
               [ Set (t0, Op (Add, R t0, K (bt 2)));
                 If (R toggle, [ Put (dm, tx_word (K w1) 16, Some t0); Set (run, K r1) ], [ Put (dm, tx_word (K w0) 16, Some t0); Set (run, K r0) ]);
                 Set (crc, K 0xFFFF); Set (i, K 0) ]) };
          (* the data phase inline (no return dispatch in the bit loop): bytes, then the CRC *)
          { name = l "byte"; body = [ If (Op (Eq, R i, R len), [ Set (txv, Op (Xor, R crc, K 0xFFFF)); Set (n, K 16); Set (c8, K 1); Goto (l "bit") ], []); Set (txv, Idx (data, R i)); Crc (crc, { width = 16; poly = 0x8005; lsb = true }, R txv, 8); Set (i, Op (Add, R i, K 1)); Set (n, K 8); Set (c8, K 0) ] };
          { name = l "bit";
            body =
              [ Set (b, Op (And, R txv, K 1));
                Put (dm, tx_word (R b) 1, None);
                If (R b, [ Set (run, Op (Add, R run, K 1)); If (Op (Eq, R run, K 6), [ Put (dm, tx_word (K 0) 1, None); Set (run, K 0) ], []) ], [ Set (run, K 0) ]);
                Set (txv, Op (Shr, R txv, K 1));
                Set (n, Op (Sub, R n, K 1));
                If (Op (Ne, R n, K 0), [ Goto (l "bit") ], []);
                If (Op (Eq, R c8, K 0), [ Goto (l "byte") ], []) ] };
          { name = l "eop"; body = eop @ [ next_packet ] @ head ~cont:(l "ack") };
          { name = l "ack"; body = [ Set (pid, Op (Shr, R acc, K 8)) ] @ end_of_packet ~fail:"Idle" @ [ If (Op (And, pid_ok, pid_is ack), [ Set (toggle, Op (Xor, R toggle, K 1)); Set (ready, K 0); report 4 (K ep) ], []); Goto "Idle" ] } ]
      in
      let base_on = [ (Fired bus_reset, "Reset"); (Fired suspend, "Suspended") ] in
      let blocks =
        [ { name = "start"; body = [ Config (dm, usb); On base_on ] };
          { name = "Idle";
            body = [ If (Ev (Data commands), [ Goto "Command" ], []); Wait ([ (Level dp_high, None) ], Some (Within 6000, "Idle")); Goto "Packet" ] };
          { name = "Command"; body = [ Pop (commands, cmdw); Set (op, Op (Shr, R cmdw, K 7)); Set (arg, Op (And, R cmdw, K 0x7F)) ] @ call "apply" ~cont:"Idle" };
          { name = "apply";
            body =
              [ If (Op (Eq, R op, K 0), [ Set (my_addr, R arg) ], []);
                If (Op (Eq, R op, K 1), [ Set (stall0, K 1) ], []);
                If (Op (Eq, R op, K 2), [ Set (halt1, Ext (R arg, 0, 1)); Set (ep1_toggle, K 0) ], []) ]
              @ dispatch "apply" };
          { name = "Packet"; body = head ~cont:"Packet_pid" };
          { name = "Packet_pid";
            body = [ Set (pid, Op (Shr, R acc, K 8)); Set (n, K 16) ] @ call "rx_bits" ~cont:"Packet_crc" };
          (* the token's 11 bits and its CRC5 in one 16-bit read; the PID and CRC checks run after it (the EOP is 2 bits away) *)
          { name = "Packet_crc";
            body =
              [ If (Op (Xor, pid_ok, K 1), [ Goto "Ignore" ], []); If (Op (Ne, Ext (R pid, 0, 2), K 1), [ Goto "Ignore" ], []);
                Set (addr, Op (And, R acc, K 0x7F)); Set (endp, Ext (R acc, 7, 4)); Set (crc, K 0x1F);
                Crc (crc, { width = 5; poly = 0x05; lsb = true }, R acc, 8); Crc (crc, { width = 5; poly = 0x05; lsb = true }, Op (Shr, R acc, K 8), 3);
                Crc (crc, { width = 5; poly = 0x05; lsb = true }, Op (Shr, R acc, K 11), 5) ]
              @ end_of_packet ~fail:"Ignore"
              @ [ If (Op (Ne, R crc, K 0x0C), [ Goto "Idle" ], []); If (Op (Ne, R addr, R my_addr), [ Goto "Idle" ], []);
                  Set (was_setup, pid_is setup);
                  If (Op (And, pid_is setup, Op (Eq, R endp, K 0)), [ Goto "Data" ], []);
                  If (Op (And, pid_is out_, Op (Eq, R endp, K 0)), [ If (Ev (Room out_bytes), [ Goto "Data" ], [ Goto "Busy" ]) ], []);
                  If (pid_is in_, [ Goto "In" ], []);
                  Goto "Ignore" ] };
          { name = "Ignore"; body = [ Abort (`Port dm); Wait ([ (Level se0_seen, None) ], Some (Within 6000, "Idle")); Wait ([ (Level not_se0, None) ], None); Goto "Idle" ] };
          (* the stream's state set before the hunt; n counts a byte's bits (free in the stream) *)
          { name = "Data"; body = [ Set (crc, K 0xFFFF); Set (out_count, K 0); next_packet ] @ head ~cont:"Data_pid" };
          (* the PID stays in acc's top byte; 8 bits later it is acc's low byte (taken with the first data byte) *)
          { name = "Data_pid"; body = [ Set (n, K 8); Abort (`Cond se0_seen); On (base_on @ [ (Fired se0_seen, "Data_end0") ]) ] };
          (* the stream: one bit a pass until SE0 *)
          { name = "Data_bit";
            body =
              [ Get (dm, b, 1) ]
              @ rx_bit ~again:"Data_bit" ~err:"Data_bad"
                  ~take:[ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Data_bit" ], []);
                          If (Op (Eq, R out_count, K 0), [ Set (pid, Op (And, R acc, K 0xFF)) ], []);
                          Set (txv, Op (Shr, R acc, K 8)); Crc (crc, { width = 16; poly = 0x8005; lsb = true }, R txv, 8); Push (out_bytes, R txv);
                          Set (out_count, Op (Add, R out_count, K 1)); Set (n, K 8); Goto "Data_bit" ] };
          { name = "Data_bad"; body = [ On base_on; Set (good, K 0); Abort (`Port dm); Goto "Data_end" ] };
          { name = "Data_end0";
            body =
              [ On base_on; Abort (`Port dm); Set (good, Op (And, Op (Eq, R crc, K 0xB001), Op (And, pid_ok, Op (Eq, Ext (R pid, 0, 3), K 3)))); Abort (`Cond not_se0);
                Wait ([ (Level not_se0, None) ], Some (Within (bt 3), "Data_bad")); Stamp (t0, `Rise not_se0) ] };
          { name = "Data_end"; body = [ If (R was_setup, [ Goto "Setup" ], []); Goto "Out" ] };
          { name = "Setup";
            body =
              [ report 5 (Op (Or, Op (Shl, R good, K 7), R out_count)); If (Op (Eq, R good, K 0), [ Goto "Idle" ], []); If (Op (Xor, pid_is data0, K 1), [ Goto "Idle" ], []);
                Set (ep0_out_toggle, K 1); Set (ep0_in_toggle, K 1); Set (stall0, K 0); Set (ep0_ready, K 0) ]
              @ respond ack };
          { name = "Out";
            body =
              [ report 6 (Op (Or, Op (Shl, R good, K 7), R out_count)); If (Op (Eq, R good, K 0), [ Goto "Idle" ], []); If (R stall0, respond stall, []);
                If (Op (Eq, Ext (R pid, 3, 1), R ep0_out_toggle), [ Set (ep0_out_toggle, Op (Xor, R ep0_out_toggle, K 1)) ], []) ]
              @ respond ack };
          { name = "Busy"; body = [ next_packet; Wait ([ (Level se0_seen, None) ], Some (Within 6000, "Idle")); Abort (`Cond not_se0); Wait ([ (Level not_se0, None) ], None); Stamp (t0, `Rise not_se0) ] @ respond nak };
          { name = "In"; body = [ If (Op (Eq, R endp, K 0), [ Goto "In0_go" ], []); If (Op (Eq, R endp, K 1), [ Goto "In1_go" ], []); Goto "Idle" ] } ]
        @ serve_in ~ep:0 ~halted:stall0 ~queue:ep0_in ~ready:ep0_ready ~len:ep0_len ~data:ep0_data ~toggle:ep0_in_toggle
        @ serve_in ~ep:1 ~halted:halt1 ~queue:ep1_in ~ready:ep1_ready ~len:ep1_len ~data:ep1_data ~toggle:ep1_toggle
        @ [ { name = "Reset";
              body =
                [ Abort (`Port dm); On base_on;
                  Set (my_addr, K 0); Set (stall0, K 0); Set (halt1, K 0); Set (ep0_ready, K 0); Set (ep1_ready, K 0);
                  Set (ep0_out_toggle, K 0); Set (ep0_in_toggle, K 0); Set (ep1_toggle, K 0); report 1 (K 0);
                  Wait ([ (Level not_se0, None) ], None); Goto "Idle" ] };
            { name = "Suspended"; body = [ Abort (`Port dm); On base_on; report 2 (K 0) ] };
            { name = "Asleep";
              body = [ Wait ([ (Level dp_high, None) ], Some (Within 30000, "Asleep_t")); report 3 (K 0); Goto "Idle" ] };
            { name = "Asleep_t"; body = [ If (Ev (Data commands), [ Goto "Wake" ], []); Goto "Asleep" ] };
            { name = "Wake"; body = [ Pop (commands, cmdw); Set (op, Op (Shr, R cmdw, K 7)); Set (arg, Op (And, R cmdw, K 0x7F)) ] @ call "apply" ~cont:"Wake2" };
            { name = "Wake2";
              body =
                [ If (Op (Ne, R op, K 3), [ Goto "Asleep" ], []); Wait ([], Some (Within 30000, "")); Wait ([], Some (Within 30000, "")); Wait ([], Some (Within 30000, "")); Wait ([], Some (Within 30000, ""));
                  Put (dm, Seg { level = Low; len = K 0 }, None);
                  Set (i, K 0) ] };
            { name = "Wake_k"; body = [ Wait ([], Some (Within 30000, "")); Set (i, Op (Add, R i, K 1)); If (Op (Ne, R i, K 20), [ Goto "Wake_k" ], []); Put (dm, Seg { level = Released; len = K 0 }, None); Goto "Asleep" ] } ]
        @ routines ()
      in
      [ { tr_name = "serve"; blocks = resolve blocks } ])

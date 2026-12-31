(* dsl/fanout/usb_ls.ml (USB 1.1 low-speed device link layer, 40 cycles a
   bit) in the core, on today's chip: NRZI by the port's code table, the
   SYNC's end by the port's hunt, bit stuffing in software (one 1-bit item
   a bit), the handshake and DATA heads as constant words (built here,
   checked never to stuff), the reply timed from a stamp taken where the
   EOP's J is seen. From the study's prototype (dsl-core-src/p_usb.ml).

   Host names (the old process's): FIFOs commands, ep0_in / ep1_in (68-bit
   values: 5 words, low first: bytes 0-1 .. 6-7, then the length), out_bytes,
   events; pins dp, dm; transaction serve.

   D+: the old board copies D- inverted onto D+ (a chip copy the RTL has
   not got); here D+ is a port of its own that gets the same transmit
   items as D- (the same rate, the same start: in lockstep), the head's
   first bit flipped (head2), so its NRZI is D-'s complement, and its
   EOP segments.

   Routines are a library pattern: a return index in a var and a dispatch
   at the routine's end (no CALL in the core). *)
open Jscore
open Core
open Lib

let bt n = 40 * n

(* SYNC (00000001) then the PID byte, LSB first, as one 16-bit word, and the
   ones it ends with (the stuffing run); a build error if it would stuff *)
let head_word pid =
  let byte = ((lnot pid land 0xF) lsl 4) lor pid in
  let w = 0x80 lor (byte lsl 8) in
  let run = ref 0 in
  for i = 0 to 15 do
    if (w lsr i) land 1 = 1 then (incr run; if !run >= 6 then invalid_arg "head_word: stuffs") else run := 0
  done;
  (w, !run)

let ack = 0x2 and nak = 0xA and stall = 0xE and data0 = 0x3 and data1 = 0xB and setup = 0xD and out_ = 0x1 and in_ = 0x9
let crc16 = { width = 16; poly = 0x8005; lsb = true }
let crc5 = { width = 5; poly = 0x05; lsb = true }

let device () =
  let dp = pin "dp" and dm = pin "dm" in
  proc "usb_device" [ (dp, `Io); (dm, `Io) ] (fun () ->
      let b = var "b" 1 and run = var "run" 3 and acc = var "acc" 16 and n = var "n" 5 and ret = var "ret" 4 and crc = var "crc" 16 and txv = var "txv" 16 in
      let c8 = var "c8" 4 and t0 = var "t0" 16 in
      let pid = var "pid" 8 and addr = var "addr" 7 and endp = var "endp" 4 and out_count = var "out_count" 4 in
      let my_addr = var "my_addr" 7 and op = var "op" 2 and arg = var "arg" 7 and cmdw = var "cmdw" 9 in
      let stall0 = var "stall0" 1 and halt1 = var "halt1" 1 and was_setup = var "was_setup" 1 and good = var "good" 1 in
      let ep0_out_toggle = var "ep0_out_toggle" 1 and ep0_in_toggle = var "ep0_in_toggle" 1 and ep1_toggle = var "ep1_toggle" 1 in
      let ep0_ready = var "ep0_ready" 1 and ep0_len = var "ep0_len" 4 and ep1_ready = var "ep1_ready" 1 and ep1_len = var "ep1_len" 4 in
      let i = var "i" 4 in
      let ep0_data = table "ep0_data" (Array.make 4 0) and ep1_data = table "ep1_data" (Array.make 4 0) in
      let commands = chan ~to_host:false "commands" and ep0_in = chan ~to_host:false ~depth:10 "ep0_in" and ep1_in = chan ~to_host:false ~depth:10 "ep1_in" in
      let out_bytes = chan ~to_host:true ~depth:32 "out_bytes" and events = chan ~to_host:true "events" in
      let not_se0 = levels2 dp dm (fun a b -> a || b) in
      (* SE0 held: not_se0's complement through the held entry's LUT (no SE0 entry of its own) *)
      let se0_for n = entry (Sentry not_se0.k) ~mode:(Held (n - 1)) (fun a _ _ _ -> not a) in
      (* 30 cycles of SE0 (of the EOP's 80): a token's EOP (the answer is timed from it) *)
      let se0_seen = se0_for 30 in
      (* SE0 now: the end of a data packet's bits (the read line's until:
         the repeating 1-bit read stops at the EOP, its last bit's result
         deposited before) *)
      let se0 = entry (Sentry not_se0.k) (fun a _ _ _ -> not a) in
      let dp_high = is_high dp in
      let bus_reset = se0_for 180 in
      let idle_j = levels2 dm dp (fun m p -> m && not p) in
      let suspend = stable_for idle_j 180_000 in
      let usb = coder ~code:Linecoder.nrzi ~hunt:true ~until:se0 ~idle:Released (rate (K 20) (K 20)) in
      let usb_p = coder ~code:Linecoder.nrzi ~idle:Released (rate (K 20) (K 20)) in
      let report ev detail = Push (events, Op (Or, K (ev lsl 8), detail)) in
      (* both lines: D- and its complement on D+ *)
      let put2 ?at it = [ Put (dm, it, at); Put (dp, it, at) ] in
      (* a packet's head word on both lines, At t0. Each line's coder
         starts a packet from its idle level, High for both (a coded
         line's Released, core.ml), so D+ gets the head with its first
         bit (the SYNC's first 0) flipped: its first cell stays high where
         D-'s falls, and from there every cell is D-'s complement (NRZI
         complements share their changes) *)
      let head2 w = [ Put (dm, tx_word (K w) 16, Some t0); Put (dp, tx_word (K (w lxor 1)) 16, Some t0) ] in
      (* ---- routines ---- *)
      let calls = Hashtbl.create 4 in
      let call r ~cont = let l = try Hashtbl.find calls r with Not_found -> [] in Hashtbl.replace calls r (l @ [ cont ]); [ Set (ret, K (List.length l)); Goto r ] in
      let dispatch r = [ Goto ("@ret:" ^ r) ] in
      let resolve blocks =
        let fix = function
          | Goto l when String.length l > 5 && String.sub l 0 5 = "@ret:" ->
              let r = String.sub l 5 (String.length l - 5) in
              (* the last return unconditional: ret is one of the indices *)
              (match List.rev (List.mapi (fun k c -> (k, c)) (try Hashtbl.find calls r with Not_found -> [])) with
              | [] -> []
              | (_, last) :: others -> List.map (fun (k, c) -> If (Op (Eq, R ret, K k), [ Goto c ], [])) others @ [ Goto last ])
          | st -> [ st ]
        in
        let rec fixl l = List.concat_map (function If (c, a, b) -> [ If (c, fixl a, fixl b) ] | st -> fix st) l in
        List.map (fun bl -> { bl with body = fixl bl.body }) blocks
      in
      (* one bit b read: drop a stuff bit, a stuff error (7 ones) goes to [err], else shift it in *)
      let rx_bit ~again ~err ~take =
        [ If (Op (Eq, R b, K 0), [ If (Op (Eq, R run, K 6), [ Set (run, K 0); Goto again ], []); Set (run, K 0) ],
            [ Set (run, Op (Add, R run, K 1)); If (Op (Eq, R run, K 7), [ Goto err ], []) ]);
          Set (acc, Op (Or, Op (Shr, R acc, K 1), Op (Shl, R b, K 15))) ] @ take in
      let routines () =
        [ { name = "rx_bits"; body = [ Get (dm, b, 1) ] @ rx_bit ~again:"rx_bits" ~err:"Ignore" ~take:[ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "rx_bits" ], []) ] @ dispatch "rx_bits" } ]
      in
      (* a packet's head. The hunting word is put while the line idles (J):
         tport hs prefills its history with the idle level (0 on a released
         line) and the first read of a fresh word decodes as 1, so the
         pattern is a 1, the SYNC's seven 0s and its last 1 (9 reads; a palindrome,
         so wire order and tport's newest-at-bit-0 agree); the word's 9 bits are the 9 reads after it: the PID and
         the next field's first bit, into acc's top (acc[15:7]); run: the
         ones they end with (the PID ends with at most 4) *)
      let hunt_put =
        [ Put (dm, Word { v = K 0b100000001; n = K 9; drive = false; read = true; check = `No; rep = false; last = false; raw = false; alt = false }, None);
          Put (dm, rx_word ~rep:true 1, None) ]
      in
      let head_get =
        let rec ones k = if k = 5 then Set (run, K 5) else If (Ext (R acc, 8 - k, 1), [ ones (k + 1) ], [ Set (run, K k) ]) in
        [ Get (dm, acc, 9); ones 0; Set (acc, Op (Shl, R acc, K 7)) ]
      in
      let pid_of_head = Op (And, Op (Shr, R acc, K 7), K 0xFF) in
      let pid_ok = Op (Eq, Ext (R pid, 4, 4), Op (Xor, Ext (R pid, 0, 4), K 0xF)) in
      let pid_is p = Op (Eq, Ext (R pid, 0, 4), K p) in
      (* EOP: SE0 for 2 bits, J for 1, released *)
      let eop =
        [ Put (dm, Seg { level = `Low; len = K (bt 2) }, None); Put (dp, Seg { level = `Low; len = K (bt 3) }, None);
          Put (dm, Seg { level = `High; len = K (bt 1) }, None);
          Put (dm, Seg { level = `Released; len = K 0 }, None); Put (dp, Seg { level = `Released; len = K 0 }, None) ]
      in
      (* 7.1.18: answer 2 bit times after the EOP's end (the stamp t0) *)
      (* 2 bit times after the J's start, and the 12 cycles the reference (the old interpreter) answers later *)
      let turnaround = bt 2 + 12 in
      (* [ready]: t0 is the answer's time already (a token's EOP: eop_seen) *)
      let respond_head ?(ready = false) p =
        let w, _ = head_word p in
        (if ready then [] else [ Set (t0, Op (Add, R t0, K turnaround)) ]) @ head2 w
      in
      (* the bookkeeping after the answer is queued (it is due 80 cycles after the stamp) *)
      let respond ?ready ?(after = []) p = respond_head ?ready p @ after @ eop @ [ Goto "Idle" ] in

      let end_of_packet ~fail =
        [ Wait ([ (Level se0_seen, None) ], Some (Within (bt 3), Some fail)); Abort (`Port dm);
          Wait ([ (Level not_se0, None) ], Some (Within (bt 3), Some fail)); Stamp t0 ]
      in
      (* a token's EOP in two halves, its checks between: the SE0 seen (the
         stamp: the J's start is 2 bit times after the SE0's, which se0_seen
         sees 30 cycles in, both through the same synchroniser), then the J *)
      let eop_seen ~fail = [ Wait ([ (Level se0_seen, None) ], Some (Within (bt 3), Some fail)); Stamp t0; Set (t0, Op (Add, R t0, K (bt 2 - 30 + turnaround))) ] in
      let eop_done = [ Wait ([ (Level not_se0, None) ], Some (Within (bt 3), Some "Idle")) ] in
      let next_packet ~fail = Wait ([ (Level dp_high, None) ], Some (Within (bt 16), Some fail)) in
      let byte_of data = Op (And, Op (Shr, Idx (data, Op (Shr, R i, K 1)), Op (Shl, Op (And, R i, K 1), K 3)), K 0xFF) in
      let serve_in ~ep ~halted ~queue ~ready ~len ~data ~toggle =
        let l s = Printf.sprintf "In%d_%s" ep s in
        [ { name = l "go";
            body =
              [ If (R halted, respond ~ready:true stall, []);
                If (Op (And, Op (Xor, R ready, K 1), Op (Xor, Ev (Data queue), K 1)), respond ~ready:true nak, []);
                (* a new packet: its 4 data words, then its length *)
] };
          { name = l "send";
            body =
              (let w0, r0 = head_word data0 and w1, r1 = head_word data1 in
               [ If (R toggle, head2 w1 @ [ Set (run, K r1) ], head2 w0 @ [ Set (run, K r0) ]);
                 (* a new packet: its 4 data words, then its length (after the head is queued: it is due 80 cycles after the stamp) *)
                 If (Op (Eq, R ready, K 0),
                     List.concat (List.init 4 (fun k -> [ Pop (queue, txv); Store (data, K k, R txv) ])) @ [ Pop (queue, len); Set (ready, K 1) ], []);
                 Set (crc, K 0xFFFF); Set (i, K 0) ]) };
          { name = l "byte";
            body =
              [ If (Op (Eq, R i, R len), [ Set (txv, Op (Xor, R crc, K 0xFFFF)); Set (n, K 16); Set (c8, K 1); Goto (l "bit") ], []);
                Set (txv, byte_of data); Crc (crc, None, crc16, R txv, 8); Set (i, Op (Add, R i, K 1)); Set (n, K 8); Set (c8, K 0) ] };
          { name = l "bit";
            body =
              [ Set (b, Op (And, R txv, K 1)) ] @ put2 (tx_word (R b) 1)
              @ [ If (R b, [ Set (run, Op (Add, R run, K 1)); If (Op (Eq, R run, K 6), put2 (tx_word (K 0) 1) @ [ Set (run, K 0) ], []) ], [ Set (run, K 0) ]);
                  Set (txv, Op (Shr, R txv, K 1));
                  Set (n, Op (Sub, R n, K 1));
                  If (Op (Ne, R n, K 0), [ Goto (l "bit") ], []);
                  If (Op (Eq, R c8, K 0), [ Goto (l "byte") ], []) ] };
          { name = l "eop"; body = eop @ hunt_put @ [ next_packet ~fail:"Idle_t" ] @ head_get };
          { name = l "ack"; body = [ Set (pid, pid_of_head) ] @ end_of_packet ~fail:"Idle" @ [ If (Op (And, pid_ok, pid_is ack), [ Set (toggle, Op (Xor, R toggle, K 1)); Set (ready, K 0); report 4 (K ep) ], []); Goto "Idle" ] } ]
      in
      (* a bus reset or a suspend: one ~on entry (packages with 2 have one
         left for se0_seen), the handler tells them apart by their levels
         (they exclude each other: SE0 against J) *)
      let reset_or_suspend = entry ~b:(Sentry suspend.k) (Sentry bus_reset.k) (fun a _ b _ -> a || b) in
      let base_on = [ (Fired reset_or_suspend, "Base") ] in
      let blocks =
        [ { name = "start"; body = [ Config (dm, usb); Config (dp, usb_p); Abort (`Cond reset_or_suspend); On base_on ] };
          { name = "Idle";
            body = [ If (Ev (Data commands), [ Goto "Command" ], []) ] @ hunt_put @ [ Wait ([ (Level dp_high, None) ], Some (Within 6000, Some "Idle_t")); Goto "Packet" ] };
          { name = "Idle_t"; body = [ Abort (`Port dm); Goto "Idle" ] };
          { name = "Command"; body = [ Pop (commands, cmdw); Set (op, Op (Shr, R cmdw, K 7)); Set (arg, Op (And, R cmdw, K 0x7F)) ] @ call "apply" ~cont:"Idle" };
          { name = "apply";
            body =
              [ If (Op (Eq, R op, K 0), [ Set (my_addr, R arg) ], []);
                If (Op (Eq, R op, K 1), [ Set (stall0, K 1) ], []);
                If (Op (Eq, R op, K 2), [ Set (halt1, Ext (R arg, 0, 1)); Set (ep1_toggle, K 0) ], []) ]
              @ dispatch "apply" };
          { name = "Packet"; body = head_get @ [ Set (pid, pid_of_head); Set (n, K 15) ] @ call "rx_bits" ~cont:"Packet_crc" };
          (* the token's 11 bits and its CRC5 in one 16-bit read; the PID and CRC checks after it *)
          { name = "Packet_crc";
            body =
              (* the read stops with the token's last bit: the EOP comes on
                 a cond, and a read left running would overrun at the
                 SE0's second cell unless the Abort beat it (a race with
                 the external event the schedule check cannot bound) *)
              [ Abort (`Port dm);
                If (Op (Xor, pid_ok, K 1), [ Goto "Ignore" ], []); If (Op (Ne, Ext (R pid, 0, 2), K 1), [ Goto "Ignore" ], []);
                Set (addr, Op (And, R acc, K 0x7F)); Set (endp, Ext (R acc, 7, 4)); Set (crc, K 0x1F);
                Crc (crc, None, crc5, R acc, 8); Crc (crc, None, crc5, Op (Shr, R acc, K 8), 3); Crc (crc, None, crc5, Op (Shr, R acc, K 11), 5) ]
              (* the checks and the dispatch between the EOP's halves (the
                 answer is due 80 cycles after the J's start). The work
                 before the Wait may make the RTL's Stamp later than the
                 event (its window): the answer's At is from that stamp, so
                 its time to the At stays what the check proves *)
              @ eop_seen ~fail:"Ignore"
              @ [ (* the CRC5 residue, reflected (LSB first: bit 0 is x^4): 01100 -> 0x06 *)
                  If (Op (Ne, R crc, K 0x06), [ Goto "Idle_eop" ], []); If (Op (Ne, R addr, R my_addr), [ Goto "Idle_eop" ], []);
                  Set (was_setup, pid_is setup);
                  If (Op (Eq, R endp, K 0), [ If (Op (Or, pid_is setup, pid_is out_), eop_done @ [ If (Op (Or, R was_setup, Ev (Room out_bytes)), [ Goto "Data" ], [ Goto "Busy" ]) ], []) ], []);
                  If (pid_is in_, [ If (Op (Eq, R endp, K 0), eop_done @ [ Goto "In0_go" ], []); If (Op (Eq, R endp, K 1), eop_done @ [ Goto "In1_go" ], []) ], []);
                  Goto "Idle_eop" ] };
          { name = "Idle_eop"; body = eop_done @ [ Goto "Idle" ] };
          { name = "Ignore"; body = [ Abort (`Port dm); Wait ([ (Level se0_seen, None) ], Some (Within 6000, Some "Idle")); Wait ([ (Level not_se0, None) ], None); Goto "Idle" ] };
          { name = "Data"; body = [ Set (crc, K 0xFFFF); Set (out_count, K 0) ] @ hunt_put @ [ next_packet ~fail:"Idle_t" ] @ head_get };
          (* the first byte's bit 0 came with the head *)
          (* the data's end: the read stopped by until (no preemption:
             every bit's result is taken, then the SE0, in that order) *)
          { name = "Data_pid"; body = [ Set (n, K 7) ] };
          { name = "Data_bit";
            body =
              [ Wait ([ (Result dm, None); (Level se0, Some "Data_end0") ], None); Get (dm, b, 1) ]
              @ rx_bit ~again:"Data_bit" ~err:"Data_bad"
                  ~take:[ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Data_bit" ], []);
                          If (Op (Eq, R out_count, K 0), [ Set (pid, Op (And, R acc, K 0xFF)) ], []);
                          Set (txv, Op (Shr, R acc, K 8)); Crc (crc, None, crc16, R txv, 8); Push (out_bytes, R txv);
                          Set (out_count, Op (Add, R out_count, K 1)); Set (n, K 8); Goto "Data_bit" ] };
          (* a bad packet is reported, never answered (Setup / Out with
             good = 0), so it does not pass the answer's code: its At
             would be from a stale stamp on paths the schedule check
             cannot tell apart *)
          { name = "Data_bad";
            body =
              [ Set (good, K 0); Abort (`Port dm);
                If (R was_setup, [ report 5 (R out_count); Goto "Idle" ], []); report 6 (R out_count); Goto "Idle" ] };
          { name = "Data_end0";
            body =
              [ Abort (`Port dm); Set (good, Op (And, Op (Eq, R crc, K 0xB001), Op (And, pid_ok, Op (Eq, Ext (R pid, 0, 3), K 3))));
                Wait ([ (Level not_se0, None) ], Some (Within (bt 3), Some "Data_bad")); Stamp t0 ] };
          { name = "Data_end"; body = [ If (R was_setup, [ Goto "Setup" ], []); Goto "Out" ] };
          { name = "Setup";
            body =
              (let ev = report 5 (Op (Or, Op (Shl, R good, K 7), R out_count)) in
               [ If (Op (Eq, R good, K 0), [ ev; Goto "Idle" ], []); If (Op (Xor, pid_is data0, K 1), [ ev; Goto "Idle" ], []) ]
               @ respond ack ~after:[ ev; Set (ep0_out_toggle, K 1); Set (ep0_in_toggle, K 1); Set (stall0, K 0); Set (ep0_ready, K 0) ]) };
          { name = "Out";
            body =
              (let ev = report 6 (Op (Or, Op (Shl, R good, K 7), R out_count)) in
               [ If (Op (Eq, R good, K 0), [ ev; Goto "Idle" ], []); If (R stall0, respond stall ~after:[ ev ], []) ]
               @ respond ack
                   ~after:[ ev; If (Op (Eq, Ext (R pid, 3, 1), R ep0_out_toggle), [ Set (ep0_out_toggle, Op (Xor, R ep0_out_toggle, K 1)) ], []) ]) };
          { name = "Busy"; body = [ next_packet ~fail:"Idle"; Wait ([ (Level se0_seen, None) ], Some (Within 6000, Some "Idle")); Wait ([ (Level not_se0, None) ], None); Stamp t0 ] @ respond nak };
          ]
        @ serve_in ~ep:0 ~halted:stall0 ~queue:ep0_in ~ready:ep0_ready ~len:ep0_len ~data:ep0_data ~toggle:ep0_in_toggle
        @ serve_in ~ep:1 ~halted:halt1 ~queue:ep1_in ~ready:ep1_ready ~len:ep1_len ~data:ep1_data ~toggle:ep1_toggle
        @ [ { name = "Base"; body = [ If (Ev (Level bus_reset), [ Goto "Reset" ], []); Goto "Suspended" ] };
            { name = "Reset";
              body =
                [ Abort (`Port dm); Abort (`Cond reset_or_suspend); On base_on;
                  Set (my_addr, K 0); Set (stall0, K 0); Set (halt1, K 0); Set (ep0_ready, K 0); Set (ep1_ready, K 0);
                  Set (ep0_out_toggle, K 0); Set (ep0_in_toggle, K 0); Set (ep1_toggle, K 0); report 1 (K 0);
                  Wait ([ (Level not_se0, None) ], None); Goto "Idle" ] };
            { name = "Suspended"; body = [ Abort (`Port dm); Abort (`Cond reset_or_suspend); On base_on; report 2 (K 0) ] };
            { name = "Asleep"; body = [ Wait ([ (Level dp_high, None) ], Some (Within 60000, Some "Asleep_t")); report 3 (K 0); Goto "Idle" ] };
            { name = "Asleep_t"; body = [ If (Ev (Data commands), [ Goto "Wake" ], []); Goto "Asleep" ] };
            { name = "Wake"; body = [ Pop (commands, cmdw); Set (op, Op (Shr, R cmdw, K 7)); Set (arg, Op (And, R cmdw, K 0x7F)) ] @ call "apply" ~cont:"Wake2" };
            { name = "Wake2";
              body = [ If (Op (Ne, R op, K 3), [ Goto "Asleep" ], []); delay 120_000; Put (dm, Seg { level = `Low; len = K 0 }, None); delay 600_000; Put (dm, Seg { level = `Released; len = K 0 }, None); Goto "Asleep" ] } ]
        @ routines ()
      in
      [ { tr_name = "serve"; blocks = resolve blocks } ])

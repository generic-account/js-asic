(* dsl/fanout/lin.ml (LIN 2.2A node through a transceiver: lin_tx = TXD,
   lin_rx = RXD, dominant 0) in the core. Host names as the old file's:
   param bit_cycles, frames (44 bits: words frames, frames#1, frames#2: Core.Host),
   event; var bit_time (the host reads the measured bit); FIFOs tx_data
   (64 bits: 4 words an element, the first data byte in the low byte),
   schedule (32 bits: 2 words), rx_bytes, status (code(4) bytes(4)
   PID(8); codes Received 0, Sent 1, No_response 2, Incomplete 3,
   Checksum_error 4, Framing_error 5, Bit_error 6, Sync_error 7,
   Parity_error 8, Bus_idle 9, Wake_up 10); transactions run_schedule,
   serve, wake; run_schedule's and serve's fail code Bad_param 0 (W5d:
   bit_cycles outside 2600..5700, the range the schedule check is given
   for the line's Rate, Lib.require; was a trusted registry hint).

   How the old behaviour maps (no new statement or field):
   - every byte is a 10-bit character (start, 8 LSB first, stop); what
     we send is a word read back from lin_rx and checked (`Mon), a
     mismatch the tx port's flag (an On: Bit_error);
   - the commander times each slot from its break exactly: the 32-bit
     clock (Lib_async), the break word put At its time; the PID's
     read-back word At its start on lin_rx, a repeating read word behind
     it that re-arms at each start bit (the response's characters);
   - the responder watches lin_rx's edges (an Edges port: exact edge
     times): a low past 11 nominal bits is a break (a 32-bit deadline
     from the fall); the sync byte's 5 falls give the bit time (spans of
     2 bits each under 2^16 cycles: bit times under 32768, over 1.8
     kbit/s); the PID is read on a word At its start (the sync's stop
     bit then the PID back to back, as a commander sends the header);
     a published response continues the PID's grid exactly (At);
   - T_response_max (14 (N + 1) bit times from the header's end), the
     slots, the 4 s bus idle: 32-bit deadlines on the waits; the clock
     is synced after each character's Put (a Put waits for its turn):
     characters under 2^16 cycles (bit times under 6553: 9.2 kbit/s
     and up at 60 MHz);
   - a break while reading characters shows as a framing error first
     (reported, then the break: the old order). *)
open Jscore
open Core
open Lib
open Lib_async

let ms = 60_000

(* a slot's break At at least this far from the sync before it: the
   commander's code from its sync (or a slot that overran) to the break's
   Put, at the image's slots (was 128: on the RTL the wait to tb - 64
   expired at once and the break word was late @T, cycle 295) *)
let slot_lead = 1000


(* ID -> PID (2.3.1.3): P0 = ID0 ^ ID1 ^ ID2 ^ ID4, P1 = not (ID1 ^ ID3 ^ ID4 ^ ID5) *)
let protect x id = [ Set (x, Op (Or, id, Op (Shl, Par (Op (And, id, K 0x17)), K 6))); Set (x, Op (Or, R x, Op (Shl, Op (Xor, Par (Op (And, id, K 0x3A)), K 1), K 7))) ]

let node () =
  let tx = pin "lin_tx" and rx = pin "lin_rx" in
  proc "lin_node" [ (tx, `Out); (rx, `In) ] (fun () ->
      let bit_cycles = param "bit_cycles" 16 and event = param "event" 1 in
      let f0 = param "frames" 16 and f1 = param (Host.name "frames" 1) 16 and f2 = param (Host.name "frames" 2) 16 in
      let bit_time = result "bit_time" 16 and half = var "half" 16 in
      let tx_data = chan ~to_host:false "tx_data" and schedule = chan ~to_host:false "schedule" in
      let rx_bytes = chan ~depth:64 ~to_host:true "rx_bytes" and status = chan ~to_host:true "status" in
      let pid = var "pid" 8 and count = var "count" 4 and classic = var "classic" 1 and publish = var "publish" 1 and fresh = var "fresh" 1 in
      let sum = var "sum" 16 and b = var "b" 16 and n = var "n" 4 and i = var "i" 4 and w = var "w" 16 and x = var "x" 16 and el = var "el" 16 and eh = var "eh" 16 in
      let es = table "frame" (Array.make 4 0) (* the 4 entries of frames, 11 bits each *) in
      let data = table "data" (Array.make 4 0) in
      let k = clock () in
      let tb = var32 "tb" and tp = var32 "tp" and th = var32 "th" and dd = var32 "dd" and ph = var "ph" 2 and q = var "q" 16 and r = var "r" 16 and z = var32 "z" and p = var32 "p" and brk = var32 "brk" in
      let low = is_low rx and wake_low = stable_for (is_low rx) 9_000 (* 150 us *) in
      let high = is_high rx in
      let lrate = half_rate bit_time half in
      let need_bc = require bit_cycles ~lo:2600 ~hi:5700 0 in
      let tx_c = coder ~idle:High ~read_from:rx lrate and rx_c = coder ~start_on:Fall lrate and edges = coder (Edges Both) in
      let report code = Push (status, Op (Or, K (code lsl 12), Op (Or, Op (Shl, R n, K 8), R pid))) in
      let set_half = [ Set (half, Op (Shr, R bit_time, K 1)) ] in
      let mon v nb = Word { v; n = K nb; drive = true; read = false; check = `Mon; rep = false; last = true; raw = false; alt = false } in
      let char v = let wv, nb = char_word v in mon wv nb in
      let stop_bad = Op (Eq, char_stop w, K 0) in
      (* 2.3.1.5: a sum with the carry added back in; classic from 0, enhanced from the PID *)
      let add_byte v = [ Set (sum, Op (Add, R sum, v)); Set (sum, Op (Add, Op (And, R sum, K 0xFF), Op (Shr, R sum, K 8))) ] in
      let start_sum = [ If (R classic, [ Set (sum, K 0) ], [ Set (sum, R pid) ]) ] in
      let diagnostic id = Op (Eq, Op (And, id, K 0x3E), K 0x3C) in
      (* b := data byte i *)
      let byte_i = [ Set (b, Idx (data, Op (Shr, R i, K 1))); If (Op (And, R i, K 1), [ Set (b, Op (Shr, R b, K 8)) ], []); Set (b, Op (And, R b, K 0xFF)) ] in
      let pop_data = List.concat (List.init 4 (fun j -> [ Pop (tx_data, x); Store (data, K j, R x) ])) in
      let b2 = var "b2" 16 and b10 = var32 "b10" and b24 = var32 "b24" in
      (* b2, b10, b24: 2 (16 bits: bit times under 2^15), 10 and 24 bit times (32 bits), from bit_time *)
      let bit_times = [ Set (b2, Op (Shl, R bit_time, K 1)) ] @ of16 b10 (R b2) @ shl32 b10 2 @ add32e k b10 b10 (R b2) @ add32 k b24 b10 b10 @ add32e k b24 b24 (R b2) @ add32e k b24 b24 (R b2) in
      (* ---- shared by both roles (one copy: [role] 1 the commander, 0 the
         responder): from the PID's end [th], the response (count, classic,
         pid set) ---- *)
      let role = var "role" 1 in
      let shared =
      let f = code "f:go" in
      (* p := 2 (N + 1) bit times; z := th + 10 (N + 1) (the response's end); dd := z + 4 (N + 1): T_response_max (2.3.2) *)
      times f k p ~cnt:i (Op (Add, R count, K 1)) (R b2);
      emit f
        (copy32 z p @ shl32 z 2 @ add32 k z z p @ add32 k z th z @ add32 k dd z p @ add32 k dd dd p
        @ start_sum @ [ Set (n, K 0); If (R publish, [ Goto "f:Respond" ], []) ]);
      label f "f:Byte";
      wait_until ~exact:false f k [ (Result rx, Some "f:got") ] dd ~expired:"f:Late";
      label f "f:got";
      emit f
        ([ Get (rx, w, 10); If (stop_bad, [ report 5; Goto "f:exit" ], []); Set (b, char_data w) ]
        @ add_byte (R b)
        @ [ If (Op (Eq, R n, R count), [ Goto "f:Check" ], []); Push (rx_bytes, R b); Set (n, Op (Add, R n, K 1)); Goto "f:Byte" ]);
      label f "f:Check";
      emit f [ If (Op (Eq, Op (And, R sum, K 0xFF), K 0xFF), [ report 0 ], [ report 4 ]); Goto "f:exit" ];
      label f "f:Late";
      emit f [ If (Op (Eq, R n, K 0), [ report 2 ], [ report 3 ]); Goto "f:exit" ];
      (* no response space: the response continues the header's (commander) or the PID's (responder) grid *)
      (* the sum as the bytes go (the checksum is last); a sync after each
         Put: a Put waits for its character's turn (the clock needs one
         every 2^16 cycles: characters under 65536 cycles) *)
      label f "f:Respond";
      (* the commander's first byte continues the header; the responder's starts At the PID's end *)
      emit f
        [ Abort (`Port rx) (* the PID's repeating read: our own bytes are not read *); Set (i, K 0);
          If (R role, [ Goto "f:resp" ], byte_i @ add_byte (R b) @ copy32 dd th @ [ Set (ph, K 3); Goto "f:wait" ]) ];
      label f "f:resp0";
      emit f ([ Put (tx, char (R b), Some k.t) ] @ sync k @ [ Set (i, K 1) ]);
      label f "f:resp";
      emit f ([ If (Op (Eq, R i, R count), [ Goto "f:resp_" ], []) ] @ byte_i @ add_byte (R b) @ [ Put (tx, char (R b), None) ] @ sync k @ [ Set (i, Op (Add, R i, K 1)); Goto "f:resp" ]);
      label f "f:resp_";
      emit f (Put (tx, char (Op (Xor, Op (And, R sum, K 0xFF), K 0xFF)), None) :: sync k);
      emit f (copy32 dd z);
      emit f [ Set (ph, K 0); Goto "f:wait" ];
      label f "f:sent";
      emit f [ Set (fresh, K 0); Set (n, R count); report 1; Goto "f:exit" ];
      label f "f:BitErr";
      emit f [ Abort (`Port tx); report 6 ];
      label f "f:exit";
      emit f [ If (R role, [ Goto "c:Next" ], [ Goto "r:Idle" ]) ];
      (* the waits with no event, one loop: an At at dd (Lib_async.at32: the At's T k.t, the response's end waited to), then on by [ph] *)
      label f "f:wait";
      at32 f k dd;
      emit f
        [ If (Op (Eq, R ph, K 0), [ Wait ([], Some (At_t k.t, None)); Goto "f:sent" ], []);
          If (R role, [], [ If (Op (Eq, R ph, K 3), [ Goto "f:resp0" ], []); Goto "r:Pid" ]);
          If (Op (Eq, R ph, K 1), [ Goto "c:brk" ], []); Goto "c:pid" ];
      (* both roles' start: the bit time's range checked (fail Bad_param 0), the tx coder *)
      label f "f:init";
      emit f (need_bc @ [ Set (bit_time, R bit_cycles) ] @ set_half @ [ Config (tx, tx_c); If (R role, [ Goto "c:init2" ], [ Goto "r:init2" ]) ]);
      blocks f
      in
      (* ---------------- commander ---------------- *)
      let c = code "c:init" in
      emit c [ Set (role, K 1); Goto "f:init" ];
      label c "c:init2";
      emit c ([ Config (rx, rx_c) ] @ bit_times @ clock_start k @ add32e k tb k.c (K slot_lead));
      label c "c:Next";
      emit c
        ([ On []; Abort (`Port tx); Abort (`Port rx); Pop (schedule, el); Pop (schedule, eh) ]
        @ protect pid (Op (And, R el, K 0x3F))
        @ [ Set (count, Op (Add, Op (And, Op (Shr, R el, K 6), K 7), K 1));
            Set (publish, Ext (R el, 9, 1));
            Set (classic, Op (Or, Ext (R el, 10, 1), diagnostic (Op (And, R el, K 0x3F))));
            If (R publish, pop_data, []) ]
        (* the slot: its break at tb (at once if the slot before overran) *)
        @ sync k @ add32e k dd k.c (K slot_lead) @ [ if_lt32 tb dd (copy32 tb dd) [] ] @ copy32 dd tb);
      emit c [ Set (ph, K 1); Goto "f:wait" ];
      label c "c:brk";
      emit c
        ([ On [ (Flag tx, "f:BitErr") ];
           (* 2.3.1.1, 2.3.1.2: 13 dominant bits, the delimiter, the sync byte, the PID *)
           Put (tx, mon (K 0x2000) 14, Some k.t); Put (tx, char (K 0x55), None) ]
        @ sync k
        @ [ Put (tx, char (R pid), None) ]
        @ sync k
        (* tp: the PID's start, 24 bits after the break's (2 + 2 x 10 + 2); th: the header's end *)
        @ add32 k tp tb b24 @ add32 k th tp b10
        (* the next slot from this break *)
        @ of16 z (R eh) @ shl32 z 6 @ add32 k tb tb z
        @ [ If (R publish, [ Goto "f:go" ], []) ]
        @ copy32 dd tp);
      emit c [ Set (ph, K 2); Goto "f:wait" ];
      label c "c:pid";
      (* the PID read back, then each response character from its start bit *)
      emit c [ Put (rx, rx_word 10, Some k.t); Put (rx, rx_word ~rep:true 10, None); Get (rx, w, 10); Goto "f:go" ];
      let commander = blocks c in
      (* ---------------- responder ---------------- *)
      let c = code "r:init" in
      emit c
        [ Set (role, K 0); Goto "f:init" ];
      label c "r:init2";
      emit c
        ([ Config (rx, edges); Set (fresh, K 0);
            Store (es, K 0, Op (And, R f0, K 0x7FF));
            Store (es, K 1, Op (Or, Op (Shr, R f0, K 11), Op (Shl, Op (And, R f1, K 0x3F), K 5)));
            Store (es, K 2, Op (Or, Op (Shr, R f1, K 6), Op (Shl, Op (And, R f2, K 1), K 10)));
            Store (es, K 3, Op (And, Op (Shr, R f2, K 1), K 0x7FF)) ]
        @ clock_start k);
      (* 2.3.1.1: 11 nominal bit times of dominant are a break *)
      times c k brk ~cnt:i (K 11) (R bit_cycles);
      label c "r:Idle";
      emit c ([ On []; Abort (`Port tx); Abort (`Port rx); Config (rx, edges) ] @ sync k @ [ If (Ev (Level low), add32 k dd k.c brk @ [ Goto "r:Low" ], []) ]);
      label c "r:High";
      emit c (set32 z (4000 * ms) @ add32 k dd k.c z);
      wait_until ~exact:false c k [ (Result rx, Some "r:fell") ] dd ~expired:"r:Bus_idle";
      label c "r:fell";
      emit c ([ Get (rx, x, 16) ] @ sync k @ stamp32 k dd (R x) @ add32 k dd dd brk);
      label c "r:Low";
      wait_until ~exact:false c k [ (Result rx, Some "r:rose") ] dd ~expired:"r:Break";
      label c "r:rose";
      emit c ([ Get (rx, x, 16) ] @ sync k @ [ Goto "r:High" ]);
      label c "r:Bus_idle";
      emit c [ report 9; Abort (`Port rx) ];
      label c "r:Asleep" (* a wake-up pulse is 250 us to 5 ms dominant; a responder sees one of 150 us *);
      emit c [ Wait ([ (Level wake_low, None) ], None); report 10; Wait ([ (Level high, None) ], None); Goto "r:Idle" ];
      label c "r:BadBit" (* the sync byte's bit time out of range *);
      emit c [ report 7; Goto "r:Idle" ];
      label c "r:Break";
      emit c
        ([ Set (n, K 0);
           Get (rx, x, 16) (* the delimiter's rise *);
           If (Ev (Data tx_data), pop_data @ [ Set (fresh, K 1) ], []);
           (* 2.3.1.2: the sync byte's start to its fifth fall is 8 bits *)
           Get (rx, w, 16) ]
        (* 4 spans of 2 bits: q the sum of span / 4, r of span mod 4; the bit time (q + r / 4) / 2, exact *)
        @ [ Set (q, K 0); Set (r, K 0) ]
        @ List.concat (List.init 4 (fun _ -> [ Get (rx, x, 16); Get (rx, x, 16); Set (b, Op (Sub, R x, R w)); Set (w, R x); Set (q, Op (Add, R q, Op (Shr, R b, K 2))); Set (r, Op (Add, R r, Op (And, R b, K 3))) ]))
        @ [ Set (q, Op (Shr, Op (Add, R q, Op (Shr, R r, K 2)), K 1));
            Set (b, Op (Add, Op (Shr, R bit_cycles, K 3), Op (Shr, R bit_cycles, K 6))) (* 14.1 % *);
            Set (x, Op (Sub, R bit_cycles, R b));
            Set (b, Op (Add, R bit_cycles, R b));
            If (Op (Ltu, R q, R x), [ Goto "r:BadBit" ], []);
            If (Op (Ltu, R b, R q), [ Goto "r:BadBit" ], []);
            (* the same limits as constants (bit_cycles 2600..5700: q in
               2236..6501 passed the two above): the bounds the schedule
               check takes for the measured bit's Rate *)
            If (Op (Ltu, R q, K 2236), [ Goto "r:BadBit" ], []);
            If (Op (Geu, R q, K 6502), [ Goto "r:BadBit" ], []);
            Set (bit_time, R q) ]
        @ set_half @ bit_times
        @ [ Abort (`Port rx); Config (rx, rx_c); Config (tx, tx_c) ]
        (* the PID from 2 bits after the sync's last fall (its stop bit, then the PID) *)
        @ sync k @ stamp32 k tp (R w) @ add32e k tp tp (R b2) @ add32 k th tp b10
        @ copy32 dd tp);
      emit c [ Set (ph, K 1); Goto "f:wait" ];
      label c "r:Pid";
      emit c
        ([ Put (rx, rx_word 10, Some k.t); Put (rx, rx_word ~rep:true 10, None); Get (rx, w, 10); If (stop_bad, [ report 5; Goto "r:Idle" ], []); Set (pid, char_data w) ]
        @ protect x (Op (And, R pid, K 0x3F))
        @ [ If (Op (Ne, R pid, R x), [ report 8; Goto "r:Idle" ], []);
            Set (publish, K 0);
            Set (i, K 1) ]);
      (* the entries 1, 2, 3 (subscribed), then 0 (published): the first listed with the PID's ID *)
      label c "r:entry";
      emit c
        [ Set (w, Idx (es, R i));
          If
            ( Op (And, Ext (R w, 10, 1), Op (Eq, Op (And, R w, K 0x3F), Op (And, R pid, K 0x3F))),
              [ Set (count, Op (Add, Op (And, Op (Shr, R w, K 6), K 7), K 1));
                Set (classic, Op (Or, Ext (R w, 9, 1), diagnostic (Op (And, R pid, K 0x3F))));
                If (R i, [ Goto "f:go" ], [ Goto "r:publish" ]) ],
              [] );
          If (R i, [], [ Goto "r:Idle" ]);
          Set (i, Op (And, Op (Add, R i, K 1), K 3));
          Goto "r:entry" ];
      label c "r:publish";
      emit c
        (* event triggered (2.3.3.2): only with new data *)
        [ If (Op (And, R event, Op (Xor, R fresh, K 1)), [ Goto "r:Idle" ], []); Set (publish, K 1); On [ (Flag tx, "f:BitErr") ]; Goto "f:go" ];
      let responder = blocks c in
      (* network management: a dominant pulse of 1 ms wakes the cluster *)
      let wake =
        [ { name = "w:go";
            body =
              [ Config (tx, coder ~idle:High (rate (K 1500) (K 1500))); Stamp x; Set (x, Op (Add, R x, K 16)); Put (tx, Seg { level = `Low; len = K 0 }, Some x) ]
              @ after x (K ms)
              @ [ Put (tx, Seg { level = `High; len = K 0 }, Some x) ] } ]
      in
      (* a label is its transaction's (core.ml): both hold every block, each
         its own role's entry first; the compiler keeps one copy of the
         identical code (Core_lower.merge_blocks) *)
      [ { tr_name = "run_schedule"; blocks = commander @ responder @ shared }; { tr_name = "serve"; blocks = responder @ commander @ shared }; { tr_name = "wake"; blocks = wake } ])

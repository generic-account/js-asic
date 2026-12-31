(* dsl/fanout/modbus.ml (Modbus RTU master over two-wire RS-485: one
   request and its reply a transaction) in the core. Host names as the
   old file's: params baud_divisor no_parity t1_5 t3_5 response_timeout
   turnaround length (t1_5, t3_5 24 bits, the timeouts 32: two words
   each, Core.Host.name), FIFOs request / reply, result received,
   var rx_address, pins tx de rx, transaction transact; fail codes in
   the old order: Bad_length 0, Bus_busy 1, No_response 2, Frame_error
   3, Parity_error 4, Crc_error 5, Too_short 6, Too_long 7,
   Wrong_function 8, Exception_response 9, Underrun 10.

   Every character is 11 bits (SL 2.5.1: start, 8 data LSB first, even
   parity and a stop bit, or no parity and two stop bits: the parity
   bit's place is a 1). The silences (1.5 and 3.5 characters), the
   response timeout and the turnaround are host values past 16 bits:
   the 32-bit software clock (Lib_async: stamps, waits in chunks, exact
   deadlines). DE is a port on the tx line's grid: high 1 us before the
   first start bit, then a word of 1s a character, then low exactly as
   the last stop bit ends. The reply's characters come from a repeating
   read word started at each start bit's fall (start_on). *)
open Jscore
open Core
open Lib
open Lib_async

let ms = 60_000

let master () =
  let tx = pin "tx" and de = pin "de" and rx = pin "rx" in
  proc "master" [ (tx, `Out); (de, `Out); (rx, `In) ] (fun () ->
      let div = param "baud_divisor" 16 and no_parity = param "no_parity" 1 in
      let t1_5 = param32 "t1_5" and t3_5 = param32 "t3_5" and response_timeout = param32 "response_timeout" and turnaround = param32 "turnaround" in
      let length = param "length" 8 in
      let request = chan ~depth:256 ~to_host:false "request" and reply = chan ~depth:256 ~to_host:true "reply" in
      let received = result "received" 16 in
      let byte = var "byte" 8 and crc16 = var "crc16" 16 and address = var "address" 8 and fn = var "fn" 8 in
      let n = var "n" 16 and rx_address = result "rx_address" 8 and rx_fn = var "rx_fn" 8 and w = var "w" 16 and left = var "left" 8 in
      let broken = var "broken" 1 and parity_bad = var "parity_bad" 1 and in_frame = var "in_frame" 1 in
      let bt = var "bt" 16 and half = var "half" 16 in
      let k = clock () in
      let c11 = var32 "c11" and two = var32 "two" and tg = var32 "tg" and prev = var32 "prev" and dl = var32 "dl" and dexp = var32 "dexp" and rf = var32 "rf" in
      let high = is_high rx and fall = falls rx in
      let crc = { width = 16; poly = 0x8005; lsb = true } in
      let rate = half_rate bt half in
      let ones = Word { v = K 0x7FF; n = K 11; drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false } in
      (* a character on tx, its 1s on de; the CRC over it; the grid moves on *)
      let char ?at ?(crc_it = true) v =
        let wv = Op (Or, Op (Or, Op (Shl, v, K 1), Op (Shl, Op (Or, Par v, R no_parity), K 9)), K 0x400) in
        (* de's word first: the one before it ends first (de leads tx by 1 us) *)
        [ Put (de, ones, None); Put (tx, Word { v = wv; n = K 11; drive = true; read = false; check = `No; rep = false; last = true; raw = false; alt = false }, at) ]
        @ (if crc_it then [ Crc (crc16, None, crc, v, 8) ] else [])
        (* the tx Put waited for its turn: the character before this one
           started (the first: this one's start is near), the clock from
           there (its Put may wait over 2^16 cycles) *)
        @ (match at with Some _ -> sub32e k rf tg (K 4096) | None -> sub32 k tg c11 @ sub32e k rf { hi = k.rh; lo = k.rl } (K 4096))
        @ sync_from k rf
        @ add32 k tg tg c11
      in
      let fin e = [ Abort (`Port rx); End e ] in
      let c = code "init" in
      emit c
        ([ Set (bt, R div); If (Op (Ltu, R bt, K 200), [ Set (bt, K 200) ], []); Set (half, Op (Shr, R bt, K 1));
           Config (tx, coder ~idle:High rate); Config (de, coder ~idle:Low rate); Config (rx, coder ~start_on:Fall rate);
           If (Op (Or, Op (Ltu, R length, K 2), Op (Ltu, K 254, R length)), [ End (Some 0) ], []) ]
        @ times11 k c11 ~two (R bt)
        @ clock_start k
        (* the bus idle for 3.5 characters first, within 1 s *)
        @ set32 dl (1000 * ms) @ add32 k dexp k.c dl);
      label c "busy0";
      wait_until c k [ (Level high, None) ] dexp ~expired:"bus_busy";
      emit c (add32 k dl k.c t3_5 @ [ Abort (`Cond fall) ]);
      wait_until c k [ (Fired fall, Some "busy0") ] dl ~expired:"quiet";
      label c "bus_busy";
      emit c [ End (Some 1) ];
      label c "quiet";
      (* the request: DE 1 us before the first start bit, the characters back to back *)
      emit c
        ([ Pop (request, address); Pop (request, fn) ]
        @ sync k @ add32e k tg k.c (K 40) (* AT by T - 5; DE within 64 cycles of the old reference *)
        @ [ Put (de, Seg { level = `High; len = K 60 }, Some tg.lo); Set (crc16, K 0xFFFF) ]
        @ add32e k tg tg (K 60)
        @ char ~at:tg.lo (R address) @ char (R fn)
        @ [ Set (left, Op (Sub, R length, K 2)) ]);
      label c "req";
      emit c
        ([ If (Op (Eq, R left, K 0), [ Goto "req_crc" ], []);
           If (Ev (Data request), [], [ Abort (`Port tx); Abort (`Port de); Put (de, Seg { level = `Low; len = K 0 }, None); End (Some 10) ]);
           Pop (request, byte) ]
        @ char (R byte) @ [ Set (left, Op (Sub, R left, K 1)); Goto "req" ]);
      label c "req_crc";
      emit c
        ([ Set (w, R crc16) ] @ char ~crc_it:false (Ext (R w, 0, 8)) @ char ~crc_it:false (Ext (R w, 8, 8))
        @ [ Put (de, Seg { level = `Low; len = K 0 }, None) ]
        (* the run after the send ends at the last stop bit's read: the response timeout counts from there *)
        @ sub32e k tg tg (Op (Sub, R bt, R half)));
      wait_until c k [] tg ~expired:"sent";
      label c "sent";
      emit c (add32 k dexp k.c response_timeout @ [ If (Op (Eq, R address, K 0), [ Goto "broadcast" ], []); Put (rx, rx_word ~rep:true 11, None) ]);
      label c "Listen";
      emit c [ Set (crc16, K 0xFFFF); Set (n, K 0); Set (parity_bad, K 0); Set (broken, K 0); Set (in_frame, K 0) ];
      label c "Char";
      emit c [ If (R in_frame, [ Goto "Char_f" ], []) ];
      (* no character of a frame in yet: the response timeout *)
      wait_until c k [ (Result rx, Some "got") ] dexp ~expired:"Timed_out";
      label c "Char_f";
      (* in a frame: 3.5 characters of silence (to the next start bit) end it *)
      emit c (add32 k dl prev t3_5);
      wait_until c k [ (Fired fall, Some "fell") ] dl ~expired:"Check";
      label c "fell";
      emit c [ Wait ([ (Result rx, Some "got") ], None) ];
      label c "got";
      emit c
        ([ Get (rx, w, 11); Abort (`Cond fall) ] @ sync k
        @ [ (* a stop bit 0 (or the second, without parity): a framing error *)
            If (Op (Or, Op (Eq, Ext (R w, 10, 1), K 0), Op (And, R no_parity, Op (Eq, Ext (R w, 9, 1), K 0))),
              [ Set (broken, K 1); Set (in_frame, K 1) ] @ copy32 prev k.c @ [ Goto "Char" ], []);
            (* over 1.5 characters since the last one: the frame is spoilt *)
            If (R in_frame, sub32 k k.c prev @ [ if_lt32 t1_5 { hi = k.rh; lo = k.rl } [ Set (broken, K 1) ] [] ], []);
            Set (in_frame, K 1) ]
        @ copy32 prev k.c
        @ [ If (Op (And, Op (Xor, R no_parity, K 1), Par (Ext (R w, 1, 9))), [ Set (parity_bad, K 1) ], []);
            Set (byte, Ext (R w, 1, 8));
            Crc (crc16, None, crc, R byte, 8);
            If (Op (Eq, R n, K 0), [ Set (rx_address, R byte) ], []);
            If (Op (Eq, R n, K 1), [ Set (rx_fn, R byte) ], []);
            (* only our slave's bytes go to the host *)
            If (Op (Eq, R rx_address, R address), [ If (Op (Ltu, R n, K 256), [ Push (reply, R byte) ], []) ], []);
            Set (n, Op (Add, R n, K 1));
            Goto "Char" ]);
      label c "Timed_out";
      emit c (fin (Some 2));
      label c "Check";
      emit c
        ([ If (Op (Eq, R n, K 0), [ Goto "Listen" ], []) (* noise *);
           If (Op (Ne, R rx_address, R address), [ Goto "Listen" ], []) (* another slave's: keep waiting *);
           Set (received, R n);
           If (R broken, fin (Some 3), []);
           If (R parity_bad, fin (Some 4), []);
           If (Op (Ltu, K 256, R n), fin (Some 7), []);
           If (Op (Ltu, R n, K 4), fin (Some 6), []);
           If (Op (Ne, R crc16, K 0), fin (Some 5), []) (* the CRC over a frame and its CRC is 0 *);
           If (Op (Eq, R rx_fn, Op (Or, R fn, K 0x80)), fin (Some 9), []);
           If (Op (Ne, R rx_fn, R fn), fin (Some 8), []) ]
        @ fin None);
      label c "broadcast";
      emit c (add32 k dl k.c turnaround);
      wait_until c k [] dl ~expired:"done";
      label c "done";
      emit c (fin None);
      [ { tr_name = "transact"; blocks = blocks c } ])

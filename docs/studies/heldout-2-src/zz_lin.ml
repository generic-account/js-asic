(* LIN 2.2A node through a LIN transceiver: lin_tx (TXD) and lin_rx (RXD),
   dominant = 0. One process. The host runs it either as
   the commander (it runs the schedule: headers, its own responses, and
   reads the others') or as a responder (it finds each header, measures the
   baud rate from the sync byte, and publishes or subscribes).

     break (>= 13 dominant) | delimiter | sync 0x55 | PID | data 1..8 | checksum
     \__________________ header (commander) ____________/ \___ response ____/

   Every byte is a UART character (2.3.1): start bit 0, 8 bits LSB first,
   stop bit 1. A sender may leave space between the bytes of a response, so
   each byte is received on its own start bit.

   Section numbers are those of the LIN 2.2A specification. *)
open Protodsl.Proto

let%pin lin_tx = output
let%pin lin_rx = input

(* Bit time in cycles: the commander's nominal one, or what a responder
   measured from the sync byte. *)
let%param bit_cycles = bits 16 (* nominal: 60 MHz / baud, e.g. 3125 for 19200 baud *)
let%var bit_time = bits 16

(* 20 kbit/s maximum, allowing 14% oscillator tolerance. *)
let lin =
  line ~tx:lin_tx ~rx:lin_rx ~bit_order:Lsb_first (Timing.period (cycles_of ~min:(cycles 2500) bit_time))

(* ---------------- Host interface ---------------- *)

(* Data of the frames this node publishes: 8 bytes, the first on the wire
   in bits 7..0. Received data bytes go to rx_bytes as they arrive; then a
   status word tells the host whether to keep them. *)
let%from_host tx_data = bits 64
let%to_host rx_bytes = bits 8 ~depth:64
let%to_host status = bits 16 (* code(4), data bytes(4), PID(8) *)

(* Constructor order is the host status code. *)
type status =
  | Received | Sent | No_response | Incomplete | Checksum_error | Framing_error
  | Bit_error (* 2.7: readback mismatch *)
  | Sync_error | Parity_error | Bus_idle | Wake_up

(* ---------------- Frames ---------------- *)

let%var pid = bits 8 and count = bits 4 and classic = bits 1 and data = bits 64
let%var sum = bits 8 and wide = bits 9 and b = bits 8 and n = bits 4

let report event = push status (code event ~width:4 @: n @: pid)

(* 2.3.1.3: P0 = ID0 ^ ID1 ^ ID2 ^ ID4, P1 = not (ID1 ^ ID3 ^ ID4 ^ ID5). *)
let protect id =
  let i k = id.:[k, k] in
  ~:(i 1 ^: i 3 ^: i 4 ^: i 5) @: (i 0 ^: i 1 ^: i 2 ^: i 4) @: id

(* 2.3.1.5: the diagnostic frames always use the classic checksum. *)
let diagnostic id = (id ==:. 0x3C) |: (id ==:. 0x3D)

(* 2.3.1.5: a sum with the carry added back in ("sum with carry"); the
   enhanced checksum starts with the PID, the classic one with 0. The
   checksum sent is the inverted sum, so a receiver's sum over the data and
   the checksum is 0xFF.
   GAP: crc cannot add with end-around carry. Accumulate each byte in steps. *)
let start_sum = sum := mux2 classic (zero 8) pid
let add_byte x = seq [ wide := (gnd @: sum) +: (gnd @: x); sum := wide.:[7, 0] +: (zero 7 @: msb wide) ]
let byte i = data.:[(8 * i) + 7, 8 * i]
let add_data = seq (List.init 8 (fun i -> branch (count >:. i) [ add_byte (byte i) ]))

(* 2.3.1.1, 2.3.1.2: a break of 13 dominant bits, a delimiter of 1 bit, and
   the sync byte. Only the commander sends a header. *)
let header =
  [ reserved (zero 13); reserved vdd;
    chars ~stop:1 [ reserved (of_int ~width:8 0x55); field pid ] ]

(* 2.3.1.4: one to eight data bytes, then the inverted sum. *)
let response = chars ~stop:1 [ field data ~bits:(count @: zero 3); field (~:sum) ]

(* ---------------- Reading a response (both roles) ---------------- *)

(* 2.3.2: T_response_max = 1.4 x T_response_nominal = 14 x (N + 1) bit
   times from the end of the header.
   GAP: elapsed times one wait. For deadlines across steps we still arm
   stable with a flag, here and for the commander's slot. *)
let%var resp_on = bits 1 and resp_max = bits 24 and t14 = bits 20 and k = bits 4

let late = stable resp_on ~for_:(cycles_of resp_max)

type state =
  (* both *)
  | Listen | Byte | Check | Late
  (* commander *)
  | Next | Respond
  (* responder *)
  | Idle | Asleep | Break | Pid | Publish

(* GAP: no multiply in a step, not even by a small var: 14 x (N + 1) x T_bit
   is done by hand, shifts and adds. *)
let response_limit =
  seq
    [ t14 := (bit_time @: zero 4) -: (zero 3 @: bit_time @: gnd) (* 16 T - 2 T *);
      k := count +:. 1;
      resp_max := zero 24;
      branch k.:[0, 0] [ resp_max := resp_max +: (zero 4 @: t14) ];
      branch k.:[1, 1] [ resp_max := resp_max +: (zero 3 @: t14 @: gnd) ];
      branch k.:[2, 2] [ resp_max := resp_max +: (zero 2 @: t14 @: zero 2) ];
      branch k.:[3, 3] [ resp_max := resp_max +: (gnd @: t14 @: zero 3) ] ]

(* [count], [classic] and [pid] are set; [exit] is where the role goes on. *)
let listen ~exit state =
  let finish code = seq [ resp_on := gnd; report code; goto exit ] in
  match state with
  | Listen -> [ n := zero 4; start_sum; response_limit; resp_on := vdd; goto Byte ]
  | Byte ->
      [ receive lin [ chars ~stop:1 ~else_:[ finish Framing_error ] [ field b ] ];
        add_byte b;
        branch (n ==: count) [ goto Check ] (* the byte after the data is the checksum *);
        push rx_bytes b;
        n := n +:. 1;
        goto Byte ]
  | Check -> [ branch (sum ==:. 0xFF) [ finish Received ] ~else_:[ finish Checksum_error ] ]
  | Late -> [ branch (n ==:. 0) [ finish No_response ] ~else_:[ finish Incomplete ] ]
  | _ -> []

(* ---------------- Commander ---------------- *)

(* The schedule table, one entry per frame slot, which the host
   pushes again and again:
     bits 31..16: slot length in units of 64 cycles (about 1 us), at least 1
     bit 10: classic checksum (a LIN 1.x frame)
     bit 9: we publish the response (its data: the next word of tx_data)
     bits 8..6: data bytes - 1
     bits 5..0: frame ID
   A slot is timed from the start of its break: the next slot's entry and
   data are made ready while the slot before runs out, so from its end to
   the next break is the same short run every slot, whose cycles
   ([slot_end]) the slot's length leaves out. *)
let%from_host schedule = bits 32
let%var entry = bits 32 and publish = bits 1 and slot_len = bits 22 and slot_on = bits 1

(* From the cycle [wait] sees the slot over to the store into [slot_on]
   that times the next one (the wait acts in the cycle after; the store's
   own cycle). *)
let slot_end = 2

let commander = function
  | Next ->
      [ pop schedule ~into:entry;
        pid := protect entry.:[5, 0];
        count := (gnd @: entry.:[8, 6]) +:. 1;
        publish := entry.:[9, 9];
        classic := entry.:[10, 10] |: diagnostic entry.:[5, 0];
        branch publish [ pop tx_data ~into:data; start_sum; add_data ];
        n := zero 4;
        wait (stable slot_on ~for_:(cycles_of slot_len)) (* the slot before; at once if its frame overran it *);
        slot_on := vdd;
        slot_len := (entry.:[31, 16] @: zero 6) -:. slot_end;
        send lin [ monitored ~else_:[ report Bit_error; goto Next ] header ];
        branch publish [ goto Respond ] ~else_:[ goto Listen ] ]
  | Respond (* no response space: the response continues the header's bit grid *) ->
      [ send lin [ monitored ~else_:[ report Bit_error; goto Next ] [ response ] ];
        n := count;
        report Sent;
        goto Next ]
  | s -> listen ~exit:Next s

(* The first slot's wait (no slot before it) passes at once. *)
let%transaction run_schedule =
  [ bit_time := bit_cycles; slot_len := zero 22; slot_on := vdd; resp_on := gnd; machine Next ~on:[ (late, Late) ] commander ]

(* ---------------- Responder ---------------- *)

(* The frames this node takes part in: 4 entries of 11 bits,
     bit 10: in use;  bit 9: classic checksum;  bits 8..6: data bytes - 1;  bits 5..0: ID.
   Entry 0 is the frame we publish (data: the newest word of tx_data, the
   last one again if none came); entries 1..3 are frames we subscribe to.
   With [event] set, entry 0 is event triggered (2.3.3.2): we answer only
   when tx_data had a new word.
   GAP: no table indexed by a run-time value. A full LIN node config is a
   table of 64 IDs; [mux id (split_lsb frames)] costs 64 cycles plus 64
   selects of the wide param, so this is 4 entries matched one by one. *)
let%param frames = bits 44 and event = bits 1
let%var fresh = bits 1

let entry_of i = frames.:[(11 * i) + 10, 11 * i]
let listed i = msb (entry_of i) &: ((entry_of i).:[5, 0] ==: pid.:[5, 0])
let take i = seq [ count := (gnd @: (entry_of i).:[8, 6]) +:. 1; classic := (entry_of i).:[9, 9] |: diagnostic pid.:[5, 0] ]

(* 2.3.1.1: a responder takes 11 nominal bit times of dominant as a break,
   wherever it is in a frame (a break ends the frame in progress). Physical layer:
   a responder without a crystal is within 14 % before it measures the
   sync byte; 1/8 + 1/64 is 14.1 %. *)
let%var break_len = bits 20
let break_seen = stable (is lin_rx low) ~for_:(cycles_of break_len)
let tolerance = (zero 3 @: bit_cycles.:[15, 3]) +: (zero 6 @: bit_cycles.:[15, 6])

(* 2.3.1.2: from the start of 0x55 to its fifth falling edge is eight bits.
   Add up the four spans edge to edge (each wait's ~elapsed counts from the
   wait before it), then divide the total by eight (in place: a compare
   holds a computed operand whole, see the branch). The registers hold 32
   words, so one span at a time. *)
let%var t = bits 19 and span = bits 21
let measured = span.:[20, 3]
let next_span = seq [ wait (falls lin_rx) ~elapsed:t; span := span +: uresize t 21 ]

let responder = function
  | Idle -> [ resp_on := gnd; wait (stable (is lin_rx high) ~for_:(ms 4000)); report Bus_idle; goto Asleep ]
  | Asleep (* a wake-up pulse is 250 us to 5 ms dominant; a responder sees one of 150 us *) ->
      [ wait (stable (is lin_rx low) ~for_:(us 150)); report Wake_up; wait (is lin_rx high); goto Idle ]
  | Break ->
      [ resp_on := gnd;
        n := zero 4;
        wait (is lin_rx high) (* the break delimiter *);
        branch (has_data tx_data) [ pop tx_data ~into:data; fresh := vdd ];
        span := zero 21;
        wait (falls lin_rx);
        next_span;
        next_span;
        next_span;
        next_span;
        (* divided in place: a compare holds a computed operand whole, and
           the shifted span's 2 words and the bound's would need 3 temps *)
        span := uresize measured 21;
        branch
          ((span <: uresize (bit_cycles -: tolerance) 21) |: (span >: uresize (bit_cycles +: tolerance) 21))
          [ report Sync_error; goto Idle ];
        bit_time := span.:[15, 0];
        wait (is lin_rx high) (* the sync byte's stop bit *);
        goto Pid ]
  | Pid ->
      [ receive lin [ chars ~stop:1 ~else_:[ report Framing_error; goto Idle ] [ field pid ] ];
        branch (pid <>: protect pid.:[5, 0]) [ report Parity_error; goto Idle ];
        branch (listed 0) [ take 0; goto Publish ];
        branch (listed 1) [ take 1; goto Listen ];
        branch (listed 2) [ take 2; goto Listen ];
        branch (listed 3) [ take 3; goto Listen ];
        goto Idle ]
  | Publish (* no response space: the response continues the PID's bit grid *) ->
      [ branch (event &: ~:fresh) [ goto Idle ];
        start_sum;
        add_data;
        send lin [ monitored ~else_:[ report Bit_error; goto Idle ] [ response ] ];
        fresh := gnd;
        n := count;
        report Sent;
        goto Idle ]
  | s -> listen ~exit:Idle s

let%transaction serve =
  [ bit_time := bit_cycles;
    (* 11 T, a term at a time: each shifted term is 2 temps, held whole *)
    break_len := zero 4 @: bit_cycles;
    break_len := break_len +: (gnd @: bit_cycles @: zero 3);
    break_len := break_len +: (zero 3 @: bit_cycles @: gnd);
    resp_on := gnd;
    machine Idle ~on:[ (break_seen, Break); (late, Late) ] responder ]

(* Network management: wake the cluster: a dominant pulse of 250 us to 5 ms. *)
let%transaction wake = [ drive lin_tx low; hold (ms 1); drive lin_tx high ]

let%process lin_node = [ run_schedule; serve; wake ]

let%program lin_board = chip ~engines:Chip.[ full ] [ place lin_node [ lin_tx => uo 0; lin_rx => ui 0 ] ]
let programs = [ ("lin", lin_board) ]

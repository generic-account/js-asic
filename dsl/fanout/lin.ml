(* LIN 2.2A node through a LIN transceiver: lin_tx (TXD) and lin_rx (RXD),
   dominant = 0. One process, two transactions: the host runs it either as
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

let lin = line ~tx:lin_tx ~rx:lin_rx ~bit_order:Lsb_first (Timing.period (cycles_of bit_time))

(* ---------------- Host interface ---------------- *)

(* Data of the frames this node publishes: 8 bytes, the first on the wire
   in bits 7..0. Received data bytes go to rx_bytes as they arrive; then a
   status word tells the host whether to keep them. *)
let%from_host tx_data = bits 64
let%to_host rx_bytes = bits 8 ~depth:64
let%to_host status = bits 16 (* code(4), data bytes(4), PID(8) *)

(* Status codes *)
let received = 0 (* a response read; its data bytes are in rx_bytes *)
let sent = 1
let no_response = 2 (* 2.3.2: nothing within T_response_max *)
let incomplete = 3 (* some bytes, then T_response_max ran out *)
let checksum_error = 4
let framing_error = 5 (* a stop bit read as 0 *)
let bit_error = 6 (* what we sent read back different (2.7) *)
let sync_error = 7 (* responder: sync byte outside the clock tolerance *)
let parity_error = 8 (* responder: PID parity wrong; the frame is ignored *)
let bus_idle = 9 (* responder: 4 s without activity: go to sleep (network management) *)
let wake_up = 10 (* responder: a wake-up pulse while asleep (network management) *)

(* ---------------- Frames ---------------- *)

let%var pid = bits 8 and count = bits 4 and classic = bits 1 and data = bits 64
let%var sum = bits 8 and wide = bits 9 and b = bits 8 and n = bits 4

let report code = push status (of_int ~width:4 code @: n @: pid)

(* One character: start bit, the item, stop bit. *)
let char ~bad x = seq [ expect gnd ~else_:bad (* start *); x; expect vdd ~else_:bad (* stop *) ]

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
   GAP: [crc] is the only check item and a carry sum is not a CRC, so the
   checksum is computed in steps: the data must sit in vars (no [stream]
   from the FIFO), and the reader checks after the frame. *)
let start_sum = sum := mux2 classic (zero 8) pid
let add_byte x = seq [ wide := (gnd @: sum) +: (gnd @: x); sum := wide.:[7, 0] +: (zero 7 @: msb wide) ]
let byte i = data.:[(8 * i) + 7, 8 * i]
let add_data = seq (List.init 8 (fun i -> branch (count >:. i) [ add_byte (byte i) ]))

(* 2.3.1.1, 2.3.1.2: a break of 13 dominant bits, a delimiter of 1 bit, and
   the sync byte. Only the commander sends a header. *)
let header =
  [ reserved (zero 13); reserved vdd; char ~bad:[] (reserved (of_int ~width:8 0x55)); char ~bad:[] (field pid) ]

(* 2.3.1.4: count bytes of [data], then the checksum. Sent only (a reader
   takes the bytes one by one).
   GAP: no character framing for a multi-byte item: [field data ~bits:(count @: zero 3)]
   would send 64 bits with no start and stop bits, so each byte is its own
   [char] under a [branch]. And a receive keeps one bit grid for the whole
   frame, but a LIN sender may leave space between bytes, so the reader
   cannot use this frame: [listen] receives byte by byte instead. *)
let response =
  seq
    [ seq (List.init 8 (fun i -> branch (count >:. i) [ char ~bad:[] (field (byte i)) ]));
      char ~bad:[] (field (~:sum)) ]

(* ---------------- Reading a response (both roles) ---------------- *)

(* 2.3.2: T_response_max = 1.4 x T_response_nominal = 14 x (N + 1) bit
   times, from the end of the header. Its watchdog is a 1-bit var that is 1
   while we read a response: [late] holds once it has been 1 that long. *)
let%var resp_on = bits 1 and resp_max = bits 24 and t14 = bits 20 and k = bits 4

(* GAP: no timer that runs alongside the steps ("this long after point X").
   A [stable] over a 1-bit var that goes 0 then 1 at X is the only way;
   used here and for the commander's frame slot. *)
let late = stable resp_on ~for_:(cycles_of resp_max)

type state =
  (* both *)
  | Listen | Byte | Check | Late
  (* commander *)
  | Next | Respond | Slot_end
  (* responder *)
  | Idle | Asleep | Break | Sync_low | Sync_high | Pid | Publish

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
      [ wait (is lin_rx low);
        receive lin [ char ~bad:[ finish framing_error ] (field b) ];
        add_byte b;
        branch (n ==: count) [ goto Check ] (* the byte after the data is the checksum *);
        push rx_bytes b;
        n := n +:. 1;
        goto Byte ]
  | Check -> [ branch (sum ==:. 0xFF) [ finish received ] ~else_:[ finish checksum_error ] ]
  | Late -> [ branch (n ==:. 0) [ finish no_response ] ~else_:[ finish incomplete ] ]
  | _ -> []

(* ---------------- Commander ---------------- *)

(* The schedule table, one entry per frame slot, which the host
   pushes again and again:
     bits 31..16: slot length in units of 64 cycles (about 1 us)
     bit 10: classic checksum (a LIN 1.x frame)
     bit 9: we publish the response (its data: the next word of tx_data)
     bits 8..6: data bytes - 1
     bits 5..0: frame ID
   A slot is timed from the start of its break. *)
let%from_host schedule = bits 32
let%var entry = bits 32 and publish = bits 1 and slot_len = bits 22 and slot_on = bits 1

let commander = function
  | Next ->
      [ pop schedule ~into:entry;
        slot_on := vdd (* the slot starts now *);
        slot_len := entry.:[31, 16] @: zero 6;
        pid := protect entry.:[5, 0];
        count := (gnd @: entry.:[8, 6]) +:. 1;
        publish := entry.:[9, 9];
        classic := entry.:[10, 10] |: diagnostic entry.:[5, 0];
        start_sum;
        branch publish [ pop tx_data ~into:data; add_data ];
        send lin [ monitored ~else_:[ report bit_error; goto Slot_end ] header ];
        branch publish [ goto Respond ] ~else_:[ goto Listen ] ]
  | Respond (* no response space: the response continues the header's bit grid *) ->
      [ send lin [ monitored ~else_:[ report bit_error; goto Slot_end ] [ response ] ];
        n := count;
        report sent;
        goto Slot_end ]
  | Slot_end ->
      [ wait (stable slot_on ~for_:(cycles_of slot_len)) (* at once if the frame overran the slot *);
        slot_on := gnd;
        goto Next ]
  | s -> listen ~exit:Slot_end s

let%transaction run_schedule =
  [ bit_time := bit_cycles; slot_on := gnd; resp_on := gnd; machine Next ~on:[ (late, Late) ] commander ]

(* ---------------- Responder ---------------- *)

(* The frames this node takes part in: 4 entries of 11 bits,
     bit 10: in use;  bit 9: classic checksum;  bits 8..6: data bytes - 1;  bits 5..0: ID.
   Entry 0 is the frame we publish (data: the newest word of tx_data, the
   last one again if none came); entries 1..3 are frames we subscribe to.
   With [event] set, entry 0 is event triggered (2.3.3.2): we answer only
   when tx_data had a new word.
   GAP: no table indexed by a run-time value. A full LIN node config is a
   table of 64 IDs; [mux id (split_lsb frames)] costs 63 cycles plus 64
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
let%var break_len = bits 20 and tolerance = bits 16 and lo = bits 16 and hi = bits 16
let%var ticks = bits 16 and edges = bits 4

let break_seen = stable (is lin_rx low) ~for_:(cycles_of break_len)

(* 2.3.1.2: the sync byte is 0x55: with its start and stop bits, ten bits
   that alternate 0 1 0 1 ... From the first fall to the fifth (8
   transitions) is 8 bit times.
   GAP: no way to measure a time. We count it: a tick is a 5-cycle wait
   that times out, then 3 cycles of steps (an add and store, a goto), so 8
   cycles a tick, and 8 bits of ticks is one bit time in cycles. The edge
   path costs about a tick too, so each of the 8 edges is off by a few
   cycles. This leans on every step's stated cost. *)
let tick = ticks := ticks +:. 1

let responder = function
  | Idle -> [ resp_on := gnd; wait (stable (is lin_rx high) ~for_:(ms 4000)); report bus_idle; goto Asleep ]
  | Asleep (* a wake-up pulse is 250 us to 5 ms dominant; a responder sees one of 150 us *) ->
      [ wait (stable (is lin_rx low) ~for_:(us 150)); report wake_up; wait (is lin_rx high); goto Idle ]
  | Break ->
      [ resp_on := gnd;
        n := zero 4;
        wait (is lin_rx high) (* the break delimiter *);
        branch (has_data tx_data) [ pop tx_data ~into:data; fresh := vdd ];
        ticks := zero 16;
        edges := zero 4;
        wait (is lin_rx low) (* the sync byte's start bit *);
        goto Sync_low ]
  | Sync_low ->
      [ wait (is lin_rx high) ~timeout:(cycles 5) ~else_:[ tick; goto Sync_low ];
        tick;
        edges := edges +:. 1;
        goto Sync_high ]
  | Sync_high ->
      [ wait (is lin_rx low) ~timeout:(cycles 5) ~else_:[ tick; goto Sync_high ];
        tick;
        edges := edges +:. 1;
        branch (edges ==:. 8) [ goto Pid ];
        goto Sync_low ]
  | Pid ->
      [ branch ((ticks <: lo) |: (ticks >: hi)) [ report sync_error; goto Idle ];
        bit_time := ticks;
        wait (is lin_rx high) (* the sync byte's stop bit *);
        wait (is lin_rx low);
        receive lin [ char ~bad:[ report framing_error; goto Idle ] (field pid) ];
        branch (pid <>: protect pid.:[5, 0]) [ report parity_error; goto Idle ];
        branch (listed 0) [ take 0; goto Publish ];
        branch (listed 1) [ take 1; goto Listen ];
        branch (listed 2) [ take 2; goto Listen ];
        branch (listed 3) [ take 3; goto Listen ];
        goto Idle ]
  | Publish (* no response space: the response continues the PID's bit grid *) ->
      [ branch (event &: ~:fresh) [ goto Idle ];
        start_sum;
        add_data;
        send lin [ monitored ~else_:[ report bit_error; goto Idle ] [ response ] ];
        fresh := gnd;
        n := count;
        report sent;
        goto Idle ]
  | s -> listen ~exit:Idle s

let%transaction serve =
  [ bit_time := bit_cycles;
    break_len := (gnd @: bit_cycles @: zero 3) +: (zero 3 @: bit_cycles @: gnd) +: (zero 4 @: bit_cycles) (* 11 T *);
    tolerance := (zero 3 @: bit_cycles.:[15, 3]) +: (zero 6 @: bit_cycles.:[15, 6]);
    lo := bit_cycles -: tolerance;
    hi := bit_cycles +: tolerance;
    resp_on := gnd;
    machine Idle ~on:[ (break_seen, Break); (late, Late) ] responder ]

(* Network management: wake the cluster: a dominant pulse of 250 us to 5 ms. *)
let%transaction wake = [ drive lin_tx low; hold (ms 1); drive lin_tx high ]

let%process lin_node = [ run_schedule; serve; wake ]

let%program lin_board = chip [ place lin_node [ lin_tx => uo 0; lin_rx => ui 0 ] ]

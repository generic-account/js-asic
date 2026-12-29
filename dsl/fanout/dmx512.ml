(* DMX512-A (ANSI E1.11) through an RS-485 transceiver: a transmitter (a
   controller's output port) and a receiver (a fixture taking its slots),
   each on its own engine, so one chip can be both (e.g. a merger).

     BREAK | MAB | START code | slot 1 | slot 2 | ... | slot n (n <= 512) | mark | BREAK ...

   250 kbit/s. Every slot is 11 bits: a start bit 0, 8 bits LSB first, 2
   stop bits 1. Timing values are E1.11 Table 6 (transmitted / received). *)
open Protodsl.Proto

let%pin dmx_tx = output and dmx_de = output (* driver data and enable *)
let%pin dmx_rx = input

let dmx = line ~tx:dmx_tx ~rx:dmx_rx ~bit_order:Lsb_first (Timing.period (us 4))

(* ---------------- Transmitter ---------------- *)

(* Per packet the host pushes the number of slots into tx_lengths and
   the bytes (the START code, then 0..512 slots) into tx_slots: a packet
   starts only once it is all queued, so it never runs dry midway. *)
type tx_error = Bad_length

let%param break_extra = bits 16 and mab_extra = bits 16 (* cycles on top of the minimums *)
let%from_host tx_lengths = bits 16
let%from_host tx_slots = bits 8 ~depth:513
let%var length = bits 16 and since_break = bits 1 (* a timer: restarts at each BREAK *)

(* GAP: a frame cannot hold a level for a run-time number of cycles.
   Drive BREAK and mark after break separately, then send all slots. *)
let%transaction transmit =
  [ drive dmx_de high;
    since_break := vdd;
    forever
      [ pop tx_lengths ~into:length;
        branch (length >:. 512) [ fail Bad_length ];
        wait (has_data tx_slots ~words:(length +:. 1));
        wait (stable since_break ~for_:(us 1204));
        drive dmx_tx low;
        since_break := vdd;
        hold (cycles_of (uresize break_extra 17 +:. 5520)) (* 92 us minimum *);
        drive dmx_tx high;
        hold (cycles_of (uresize mab_extra 17 +:. 720)) (* 12 us minimum *);
        send dmx [ chars ~stop:2 [ stream tx_slots ~words:(length +:. 1) ] ] ] ]

let%process transmitter = [ transmit ]

(* ---------------- Receiver ---------------- *)

(* The fixture's slots: [footprint] slots from [first_slot] (the DMX start
   address, 1..512), of packets with START code [start_code] (0 for dimmer
   data, E1.11 8.5). Their values go to rx_slots; after each packet a
   status word says how many slots it had. *)
let%param first_slot = bits 16 and footprint = bits 16 and start_code = bits 8
let%to_host rx_slots = bits 8 ~depth:512
let%to_host rx_status = bits 16 (* code(4), slots seen or START code(12) *)
let%var slot_no = bits 16 and last_slot = bits 16 and code_in = bits 8 and value = bits 8 and active = bits 1

type status = Packet | Framing_error | Short_mab | No_data | Other_code

let report event x = push rx_status (code event ~width:4 @: x)
let slots_seen = slot_no.:[11, 0]

(* A receiver takes a low of 88 us as a BREAK, at any point. *)
let break_seen = stable (is dmx_rx low) ~for_:(us 88)

type rx_state = Waiting | Mab | Start | Slot | Low_stop | Timeout

(* Only the first stop bit is required on receive. *)
let read_slot x = receive dmx [ chars ~stop:1 ~else_:[ goto Low_stop ] [ field x ] ]

let fixture = function
  | Waiting -> [ wait break_seen; goto Mab ]
  | Timeout ->
      [ report No_data (mux2 active slots_seen (zero 12)); active := gnd; goto Waiting ]
  | Mab ->
      [ branch active [ report Packet slots_seen ] (* a BREAK ends the packet before it *);
        active := gnd;
        slot_no := zero 16;
        wait (is dmx_rx high) (* the BREAK ends *);
        (* a MAB of 8 us is legal (E1.11 Table 6, received): its start
           bit falls 480 cycles after the rise, when an 8 us timeout has
           just expired, so the short-MAB window ends 3 cycles earlier
           (docs/verification-oracles.md, the DMX512 sweep) *)
        wait (is dmx_rx low) ~timeout:(ns 7950) ~else_:[ goto Start ];
        report Short_mab (zero 12);
        goto Waiting ]
  | Start ->
      [ read_slot code_in;
        branch (code_in <>: start_code) [ report Other_code (zero 4 @: code_in); goto Waiting ];
        active := vdd;
        goto Slot ]
  | Slot ->
      [ read_slot value;
        slot_no := slot_no +:. 1;
        branch ((slot_no >=: first_slot) &: (slot_no <: last_slot)) [ push rx_slots value ];
        branch (slot_no ==:. 512) [ report Packet slots_seen; active := gnd; goto Waiting ];
        goto Slot ]
  | Low_stop (* a BREAK starts as a slot of 0s with a stop bit 0; it was a
                framing error if the line goes high before 88 us *) ->
      [ wait (is dmx_rx high); report Framing_error slots_seen; active := gnd; goto Waiting ]

let%transaction receive_packets =
  [ active := gnd;
    last_slot := first_slot +: footprint;
    machine Waiting ~on:[ (break_seen, Mab); (stable (is dmx_rx high) ~for_:(ms 1000), Timeout) ] fixture ]

let%process receiver = [ receive_packets ]

let%program dmx512_board =
  chip [ place transmitter [ dmx_tx => uo 0; dmx_de => uo 1 ]; place receiver [ dmx_rx => ui 0 ] ]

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

(* A slot as both sides see it: the receiver checks the first stop bit
   only (a short mark could make a second one the next start bit), so the
   transmitter sends the second after it. *)
let slot ~bad x = seq [ expect gnd ~else_:bad (* start *); x; expect vdd ~else_:bad (* stop *) ]

(* ---------------- Transmitter ---------------- *)

(* Per packet the host pushes its bytes (the START code, then 0..512 slots)
   into tx_slots, and then the number of slots into tx_lengths: a packet
   starts only once it is all queued, so it never runs dry midway.
   GAP: no condition on how full a FIFO is (has_data says only "at least
   one"), so a second FIFO serves as the "packet complete" flag. *)
type tx_error = Bad_length

let%param break_extra = bits 16 and mab_extra = bits 16 (* cycles on top of the minimums *)
let%from_host tx_lengths = bits 16
let%from_host tx_slots = bits 8 ~depth:513
let%var length = bits 16 and sent = bits 16 and since_break = bits 1

type tx_state = Packet | Slots

(* GAP: [reserved] needs a constant, so a BREAK and MAB of run-time length
   are driven by hand, as the minimum plus the host's extra. *)
let%transaction transmit =
  [ drive dmx_de high (* the line marks: tx idles high *);
    since_break := vdd;
    machine Packet (function
      | Packet ->
          [ pop tx_lengths ~into:length;
            branch (length >:. 512) [ fail Bad_length ];
            wait (stable since_break ~for_:(us 1204)) (* BREAK to BREAK at least 1204 us *);
            since_break := gnd;
            drive dmx_tx low (* BREAK: at least 92 us *);
            since_break := vdd;
            hold (us 92);
            hold (cycles_of break_extra);
            drive dmx_tx high (* MARK AFTER BREAK: at least 12 us *);
            hold (us 12);
            hold (cycles_of mab_extra);
            send dmx [ slot ~bad:[] (stream tx_slots); reserved vdd ] (* the START code *);
            sent := zero 16;
            branch (length ==:. 0) [ goto Packet ];
            goto Slots ]
      | Slots (* no mark between slots: each continues the bit grid *) ->
          [ send dmx [ slot ~bad:[] (stream tx_slots); reserved vdd ];
            sent := sent +:. 1;
            branch (sent ==: length) [ goto Packet ] (* the mark before the next BREAK *);
            goto Slots ]) ]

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

(* Status codes *)
let packet = 0 (* a packet ended (BREAK or 512 slots); slots seen *)
let framing_error = 1 (* a stop bit 0 that was not a BREAK; at slot *)
let short_mab = 2 (* MAB under 8 us *)
let no_data = 3 (* 1 s with no BREAK or no slot *)
let other_code = 4 (* a packet with another START code (text, RDM, ...): ignored *)

let report code x = push rx_status (of_int ~width:4 code @: x)
let slots_seen = slot_no.:[11, 0]

(* A receiver takes a low of 88 us as a BREAK, at any point. *)
let break_seen = stable (is dmx_rx low) ~for_:(us 88)

type rx_state = Waiting | Mab | Start | Slot | Low_stop

let fixture = function
  | Waiting (* for a BREAK, which [~on] catches *) ->
      [ wait (stable (is dmx_rx high) ~for_:(ms 1000)); report no_data (zero 12); wait (is dmx_rx low); goto Waiting ]
  | Mab ->
      [ branch active [ report packet slots_seen ] (* a BREAK ends the packet before it *);
        active := gnd;
        slot_no := zero 16;
        wait (is dmx_rx high) (* the BREAK ends *);
        wait (is dmx_rx low) ~timeout:(us 8) ~else_:[ goto Start ];
        report short_mab (zero 12);
        goto Waiting ]
  | Start ->
      [ wait (is dmx_rx low) ~timeout:(ms 1000) ~else_:[ report no_data (zero 12); goto Waiting ];
        receive dmx [ slot ~bad:[ goto Low_stop ] (field code_in) ];
        branch (code_in <>: start_code) [ report other_code (zero 4 @: code_in); goto Waiting ];
        active := vdd;
        goto Slot ]
  | Slot ->
      [ wait (is dmx_rx low) ~timeout:(ms 1000) ~else_:[ report no_data slots_seen; active := gnd; goto Waiting ];
        receive dmx [ slot ~bad:[ goto Low_stop ] (field value) ];
        slot_no := slot_no +:. 1;
        branch ((slot_no >=: first_slot) &: (slot_no <: last_slot)) [ push rx_slots value ];
        branch (slot_no ==:. 512) [ report packet slots_seen; active := gnd; goto Waiting ];
        goto Slot ]
  | Low_stop (* a BREAK starts as a slot of 0s with a stop bit 0; it was a
                framing error if the line goes high before 88 us *) ->
      [ wait (is dmx_rx high); report framing_error slots_seen; active := gnd; goto Waiting ]

let%transaction receive_packets =
  [ last_slot := first_slot +: footprint; machine Waiting ~on:[ (break_seen, Mab) ] fixture ]

let%process receiver = [ receive_packets ]

let%program dmx512_board =
  chip [ place transmitter [ dmx_tx => uo 0; dmx_de => uo 1 ]; place receiver [ dmx_rx => ui 0 ] ]

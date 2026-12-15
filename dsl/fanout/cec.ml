(* HDMI CEC device (HDMI 1.4b, Supplement 1, "Consumer Electronics
   Control"). One open-drain line with a pull-up. Each bit starts with a
   fall that the initiator drives; the low time gives the value, and
   everyone samples the line 1.05 ms (0.85..1.25) after the fall (CEC 5.2):

     start bit: low 3.7 ms (3.5..3.9), period 4.5 ms (4.3..4.7)
     data bit:  0 low 1.5 ms (1.3..1.7), 1 low 0.6 ms (0.4..0.8),
                period 2.4 ms (2.05..2.75)

     message: start | header block | data blocks ...    (at most 16 blocks)
     block:   8 bits, MSB first | EOM | ACK
     header:  initiator(4) destination(4)

   ACK (CEC 6.x): the initiator sends a 1; a follower that accepts a
   message addressed to it stretches the low time to a 0. For a broadcast
   (destination 15) the sense is inverted: a follower that rejects it
   pulls 0.

   One process: it follows every message, acknowledging those for
   [my_addr] and handing them and broadcasts to the host, and sends the
   host's messages with arbitration on the initiator bits (CEC 9),
   ACK checks and retransmission (CEC 7).

   GAP: no line can carry CEC bits. Each bit's clock is the data line's
   own fall, and the value is the low time (pulse width). [Timing.period]
   free-runs, sends NRZ and has no per-bit fall; [clocked] and [clocked_by]
   need a separate clock pin; Manchester is not this. So every bit is
   written with drive, hold, wait and [:=] from the pin, the bit counter
   and shift register by hand, and frame items ([arbitration], [by_receiver],
   [field], [crc]) cannot be used. *)
open Protodsl.Proto

let%pin cec = open_drain

let%param my_addr = bits 4 (* our logical address; 15: unregistered, broadcasts only *)
let%from_host outgoing = bits 132 (* blocks - 1 (4 bits), then 16 bytes, header first *)
let%to_host incoming = bits 10 (* each block we follow: first block?, EOM, byte *)
let%to_host sent = bits 2 (* each message we send: 0 acknowledged, 1 failed after retries *)

let%var message = bits 128 and last = bits 4 and out = bits 128 and left = bits 4
let%var pending = bits 1 and tries = bits 3 and free = bits 20
let%var n = bits 4 (* the bit of the block: 0..7 data, 8 EOM, 9 ACK *)
let%var value = bits 1 and seen = bits 1 and byte = bits 8 and eom = bits 1 and first = bits 1
let%var sending = bits 1 and for_us = bits 1 and broadcast = bits 1 and acking = bits 1 and acked = bits 1

(* CEC 9.1, signal free time: the line high for 3 bit periods before a
   retransmission, 5 before a new initiator's message, 7 before the
   present initiator's next one. A bit period is 2.4 ms = 144000 cycles. *)
let free_bits k = free := of_int ~width:20 (k * 144_000)
let bus_free = stable (is cec high) ~for_:(cycles_of free)

(* CEC 9.2: arbitration covers the start bit and the initiator address. *)
let arbitrating = first &: (n <:. 4)

type state =
  | Idle | Waiting | Start_bit | Our_bit | Our_rest | Their_start | Their_bit | Sampled | Their_gap
  | Their_window | Notify | Failed

let%transaction device =
  [ machine Idle (function
      | Idle ->
          [ wait (falls cec |: pending |: has_data outgoing);
            branch (is cec low) [ goto Their_start ];
            branch (~:pending &: ~:(has_data outgoing)) [ goto Idle ] (* a glitch *);
            branch (~:pending) [ pop outgoing ~into:(last @: message); pending := vdd; tries := zero 3; free_bits 5 ];
            goto Waiting ]
      | Waiting -> [ wait (falls cec |: bus_free); branch (is cec low) [ goto Their_start ]; goto Start_bit ]
      (* ---- sending: we drive each bit's fall ---- *)
      | Start_bit ->
          [ out := message;
            left := last;
            n := zero 4;
            first := vdd;
            sending := vdd;
            acking := gnd;
            drive cec low;
            hold (us 3700);
            drive cec released;
            hold (us 800);
            (* someone else's start bit overlaps ours: let it go, try later *)
            branch (is cec low) [ sending := gnd; free_bits 5; goto Idle ];
            goto Our_bit ]
      | Our_bit ->
          [ value := mux2 (n <:. 8) (msb out) (mux2 (n ==:. 8) (left ==:. 0) vdd) (* data, EOM, then 1 in the ACK slot *);
            drive cec low;
            branch value [ hold (us 600); drive cec released; hold (us 450) ] ~else_:[ hold (us 1050) ];
            seen := is cec high (* sampled as a follower does *);
            (* we sent 1 and read 0 in the initiator address: we lost; the
               rest of the message is the winner's, and may be for us *)
            branch (value &: ~:seen &: arbitrating) [ sending := gnd; free_bits 5 ];
            goto Sampled ]
      | Our_rest ->
          [ branch value [ hold (us 1350) ] ~else_:[ hold (us 450); drive cec released; hold (us 900) ];
            branch (is cec low) [ goto Failed ] (* a follower's error notification (CEC 7.x) *);
            branch (n <>:. 0) [ goto Our_bit ];
            (* a block ended with its ACK bit *)
            branch (~:acked) [ goto Failed ];
            branch (left ==:. 0) [ push sent (of_int ~width:2 0); pending := gnd; free_bits 7; goto Idle ];
            left := left -:. 1;
            goto Our_bit ]
      | Failed (* CEC 7.1: a message not acknowledged is sent again, at most 5 times *) ->
          [ sending := gnd;
            tries := tries +:. 1;
            free_bits 3;
            branch (tries ==:. 6) [ push sent (of_int ~width:2 1); pending := gnd; free_bits 5 ];
            goto Idle ]
      (* ---- following: someone else drives each bit's fall ---- *)
      | Their_start (* its fall seen *) ->
          [ hold (us 3500);
            branch (is cec high) [ goto Idle ] (* low for under 3.5 ms: not a start bit *);
            wait (rises cec) ~timeout:(us 400) ~else_:[ goto Idle ];
            wait (falls cec) ~timeout:(us 1200) ~else_:[ goto Idle ] (* the first bit: 4.3..4.7 ms after the start *);
            n := zero 4;
            first := vdd;
            sending := gnd;
            for_us := gnd;
            broadcast := gnd;
            free_bits 5;
            goto Their_bit ]
      | Their_bit (* its fall seen *) ->
          [ (* GAP: a follower should not acknowledge when it cannot take the
               block (the host's FIFO is full), but a to_host FIFO has no
               [has_space]: a full FIFO drops the block after we ACKed it. *)
            acking := (n ==:. 9) &: for_us &: ~:broadcast;
            branch acking [ drive cec low ] (* a 0: low until 1.5 ms *);
            hold (us 1050);
            seen := is cec high;
            goto Sampled ]
      (* ---- every bit, at its sample point ---- *)
      | Sampled ->
          [ branch (n <:. 8) [ byte := byte.:[6, 0] @: seen ];
            branch (sending &: (n <:. 8)) [ out := out.:[126, 0] @: gnd ];
            branch (first &: (n ==:. 7)) [ for_us := byte.:[3, 0] ==: my_addr; broadcast := byte.:[3, 0] ==:. 15 ];
            branch (n ==:. 8) [ eom := seen ];
            branch (n ==:. 9) [ acked := mux2 broadcast seen (~:seen) ];
            branch ((n ==:. 9) &: ~:sending &: (for_us |: broadcast)) [ push incoming (concat_msb [ first; eom; byte ]) ];
            branch (n ==:. 9) [ first := gnd ];
            n := mux2 (n ==:. 9) (zero 4) (n +:. 1);
            branch sending [ goto Our_rest ] ~else_:[ goto Their_gap ] ]
      | Their_gap (* the next fall: not before 2.05 ms, not after 2.75 ms *) ->
          [ branch acking
              [ hold (us 450); drive cec released; wait (falls cec) ~timeout:(us 550) ~else_:[ goto Their_window ] ]
              ~else_:[ wait (falls cec) ~timeout:(us 1000) ~else_:[ goto Their_window ] ];
            goto Notify ]
      | Their_window ->
          [ (* no fall: the message ended (or broke off) *)
            wait (falls cec) ~timeout:(us 700) ~else_:[ goto Idle ];
            goto Their_bit ]
      | Notify (* CEC 7.x: a bit period error: hold the line low for 1.5 bit periods *) ->
          [ drive cec low; hold (us 3600); drive cec released; goto Idle ]) ]

let%process cec_device = [ device ]
let%program cec_board = chip [ place cec_device [ cec => uio 0 ] ]

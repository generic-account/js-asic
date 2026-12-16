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
   ACK checks and retransmission (CEC 7). *)
open Protodsl.Proto

let%pin cec = open_drain

(* GAP: the reader takes a fall as a bit start only 2.4 ms (the shorter
   symbol) after the last one, but CEC 5.2 lets a bit be 2.05 ms; and a
   bit period out of range is not reported, so a follower no longer sends
   the error notification (CEC 7.x, low for 3.6 ms). *)
let cec_line =
  line ~tx:cec ~rx:cec
    (Timing.pulses ~zero:[ (low, us 1500); (released, us 900) ] ~one:[ (low, us 600); (released, us 1800) ] ~read:(us 1050) ())

let%param my_addr = bits 4 (* our logical address; 15: unregistered, broadcasts only *)
let%from_host outgoing = bits 132 (* blocks - 1 (4 bits), then 16 bytes, header first *)
let%to_host incoming = bits 10 (* each block we follow: first block?, EOM, byte *)
let%to_host sent = bits 2 (* each message we send: 0 acknowledged, 1 failed after retries *)

let%var message = bits 128 and last = bits 4 and out = bits 128 and left = bits 4
let%var pending = bits 1 and tries = bits 3 and free = bits 20 and width = bits 18
let%var initiator = bits 4 and destination = bits 4 and byte = bits 8 and eom = bits 1 and first = bits 1
let%var sending = bits 1 and won = bits 1 and for_us = bits 1 and broadcast = bits 1 and pull = bits 1
let%var in_message = bits 1

(* CEC 9.1, signal free time: the line high for 3 bit periods before a
   retransmission, 5 before a new initiator's message, 7 before the
   present initiator's next one. A bit period is 2.4 ms = 144000 cycles. *)
let free_bits k = free := of_int ~width:20 (k * 144_000)
let bus_free = stable (is cec high) ~for_:(cycles_of free)

(* A message ends when no fall comes within 2.75 ms of the last bit. *)
let ended = in_message &: stable (is cec high) ~for_:(us 2750)

type state = Idle | Waiting | Start_bit | Their_start | Header | Block | Done | Failed | Ended

(* The frames, for both sides. A block is sent in two transfers, so that
   between them a follower can work out [pull] from the byte it just read.
   The sender reads back what it drives (a follower's error notification
   reads as a 0); CEC 9.2: arbitration covers the initiator address. *)
let header = [ monitored ~else_:[ goto Failed ] [ arbitration ~won [ field initiator ]; field destination ] ]
let data = [ monitored ~else_:[ goto Failed ] [ field byte ] ]

(* [pull]: the follower drives the ACK slot to 0; the initiator expects a 0. *)
let eom_and_ack =
  [ monitored ~else_:[ goto Failed ] [ field eom ];
    by_receiver [ branch pull [ expect gnd ~else_:[ goto Failed ] ] ~else_:[ expect vdd ~else_:[ goto Failed ] ] ] ]

let%transaction device =
  [ machine Idle ~on:[ (ended, Ended) ] (function
      | Idle ->
          [ wait (falls cec |: pending |: has_data outgoing);
            branch (is cec low) [ goto Their_start ];
            branch (~:pending &: ~:(has_data outgoing)) [ goto Idle ] (* a glitch *);
            branch (~:pending) [ pop outgoing ~into:(last @: message); pending := vdd; tries := zero 3; free_bits 5 ];
            goto Waiting ]
      | Waiting -> [ wait (falls cec |: bus_free); branch (is cec low) [ goto Their_start ]; goto Start_bit ]
      (* ---- sending ---- *)
      | Start_bit ->
          [ drive cec low;
            hold (us 3700);
            drive cec released;
            hold (us 800);
            (* someone else's start bit overlaps ours: let it go, try later *)
            branch (is cec low) [ free_bits 5; goto Idle ];
            (initiator @: destination) := message.:[127, 120];
            out := message.:[119, 0] @: zero 8;
            left := last;
            sending := vdd;
            in_message := vdd;
            send cec_line header;
            (* we lost: the rest of the message is the winner's, and may be for us *)
            branch (~:won) [ sending := gnd; free_bits 5 ];
            goto Header ]
      (* ---- following ---- *)
      | Their_start (* its fall seen *) ->
          [ wait (is cec high) ~elapsed:width ~timeout:(us 3900) ~else_:[ goto Idle ];
            branch (width <:. 210_000) [ goto Idle ] (* low for under 3.5 ms: not a start bit *);
            sending := gnd;
            in_message := vdd;
            free_bits 5;
            receive cec_line header;
            goto Header ]
      (* ---- every block, after its 8 bits ---- *)
      | Header ->
          [ byte := initiator @: destination;
            first := vdd;
            broadcast := destination ==:. 15;
            for_us := (destination ==: my_addr) &: (destination <>:. 15);
            goto Block ]
      | Block ->
          [ branch sending [ eom := left ==:. 0; pull := ~:broadcast ]
              ~else_:[ pull := mux2 broadcast (~:(has_room incoming)) (for_us &: has_room incoming) ];
            branch sending [ send cec_line eom_and_ack ] ~else_:[ receive cec_line eom_and_ack ];
            branch (~:sending &: (for_us |: broadcast)) [ push incoming (concat_msb [ first; eom; byte ]) ];
            first := gnd;
            branch eom [ goto Done ];
            branch sending
              [ byte := out.:[127, 120]; out := out.:[119, 0] @: zero 8; left := left -:. 1; send cec_line data ]
              ~else_:[ receive cec_line data ];
            goto Block ]
      | Done ->
          [ in_message := gnd;
            branch sending [ push sent (of_int ~width:2 0); pending := gnd; free_bits 7 ];
            goto Idle ]
      | Failed (* CEC 7.1: a message not acknowledged is sent again, at most 5 times *) ->
          [ in_message := gnd;
            sending := gnd;
            tries := tries +:. 1;
            free_bits 3;
            branch (tries ==:. 6) [ push sent (of_int ~width:2 1); pending := gnd; free_bits 5 ];
            goto Idle ]
      | Ended (* no fall where the next bit was due: the message broke off *) ->
          [ in_message := gnd; sending := gnd; goto Idle ]) ]

let%process cec_device = [ device ]
let%program cec_board = chip [ place cec_device [ cec => uio 0 ] ]

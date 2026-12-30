(* DALI application controller (IEC 62386-101:2014 system, -103 control
   devices), multi-master. It sends the host's forward frames to control
   gear (16 bits) or to control devices (24 bits) at the host's priority,
   reads the backward frame when one is expected, and backs off after a
   collision. A second engine hears every frame on the bus for the host.

     forward:  start | address(8) opcode(8)                (to control gear)
               start | address(8) instance(8) opcode(8)    (to control devices)
     backward: start | data(8)
     then a stop condition: the bus idle (high) for at least 2 bit periods.

   1200 bit/s, bi-phase (Manchester), MSB first: 1 = low then high, the
   start bit is a 1 (101 8.1). The interface: [dali_tx] low pulls the bus
   low, [dali_rx] is the bus level (high = idle). The timing numbers are
   from 101:2014 clause 8 (transmitter and receiver timing) and clause 9
   (multi-master: priorities, collisions), as I remember them. *)
open Protodsl.Proto

let%pin dali_tx = output
let%pin dali_rx = input

(* 833.33 us = 50000 cycles; Te (half a bit) = 416.67 us. *)
let dali = line ~tx:dali_tx ~rx:dali_rx ~coding:Manchester (Timing.period (ns 833_333))

(* Inside a frame the bus never holds a level for more than a bit. *)
let frame_gap = stable (is dali_rx high) ~for_:(us 1250) |: stable (is dali_rx low) ~for_:(us 1250)
let stop_condition = stable (is dali_rx high) ~for_:(us 1700)
let bus_down = stable (is dali_rx low) ~for_:(ms 500) (* bus power failure *)

(* ---------------- Sending commands ---------------- *)

type error = Bus_power_down

let%param priority = bits 3 (* 0..4: DALI priorities 1..5 *)
let%from_host commands = bits 27 (* answer expected, send twice, 24-bit, then the frame's bits *)
let%to_host answers = bits 10 (* status(2), byte(8): one per command *)
let%var wants_answer = bits 1 and twice = bits 1 and long = bits 1 and hi = bits 8 and lo = bits 16
let%var settle = bits 21 and answer = bits 8 and collisions = bits 3 and second = bits 1 and garbled = bits 1

(* 101 9.x: the bus idle this long before a forward frame, by priority:
   13.5..14.7, 14.9..16.1, 16.3..17.7, 17.9..19.3, 19.5..21.1 ms. The
   middle of each window, in cycles (tenths of a ms x 6000). *)
let window tenths = of_int ~width:21 (tenths * 6000)
let settling = mux priority [ window 141; window 155; window 170; window 186; window 203 ]
let bus_settled = stable (is dali_rx high) ~for_:(cycles_of settle)

(* Ok: done (with the answer, if one was expected). Garbled: activity that
   is not a backward frame (e.g. two gear answering at once, which a query
   must count as "yes"). Not_sent: collisions, or a send-twice pair not
   completed within 100 ms. *)
type status = Ok | No_answer | Garbled | Not_sent
type state = Next | Settle | Send | Again | Answer | Window | Backward | Collision | Down
type reading = Read | Broken

let report s = seq [ push answers (code s ~width:2 @: answer); goto Next ]

(* 101 9.x: a transmitter reads the bus back; on a difference it stops,
   sends a break and tries again after the settling time.
   GAP: DALI-2 detects a collision by edge timing (an edge missing or
   outside its window, either half of a bit); [monitored] reads each bit
   back once, at the reader's point, 1/4 bit after the middle. *)
let forward_frame = [ monitored ~else_:[ goto Collision ] [ reserved vdd (* start *); branch long [ field hi ]; field lo ] ]

(* GAP: 101 8.2: a receiver rejects a frame whose half bits are outside
   333..500 us (or double half bits outside 750..1000 us). The DSL's
   Manchester reader takes any transition 3/4 bit after the last middle as
   the next middle and never reports a timing violation, so a garbled
   backward frame (two gear answering) can read as a valid byte. *)
let backward_frame = [ expect vdd ~else_:[ goto Broken ] (* start *); field answer ]

let%transaction control =
  [ settle := settling;
    machine Next ~on:[ (bus_down, Down) ] (function
      | Next ->
          [ pop commands ~into:(concat_msb [ wants_answer; twice; long; hi; lo ]);
            answer := zero 8;
            collisions := zero 3;
            second := gnd;
            goto Settle ]
      | Settle -> [ wait bus_settled; goto Send ]
      | Send ->
          [ send dali forward_frame;
            branch (twice &: ~:second) [ second := vdd; goto Again ];
            branch wants_answer [ goto Answer ];
            report Ok ]
      | Again (* 102 9.x: a "send twice" command again, within 100 ms *) ->
          [ wait bus_settled ~timeout:(ms 100) ~else_:[ report Not_sent ]; goto Send ]
      | Answer (* 101 8.x: a backward frame starts 5.5..10.5 ms after a forward frame; accept 2.4..12.4 ms *) ->
          [ wait (falls dali_rx) ~timeout:(us 2400) ~else_:[ goto Window ];
            report Garbled ]
      | Window -> [ wait (falls dali_rx) ~timeout:(ms 10) ~else_:[ report No_answer ]; goto Backward ]
      | Backward ->
          [ garbled := gnd;
            (* A receive has no timeout: a frame that stops early would wait
               forever for its next bit middle. *)
            machine Read ~on:[ (frame_gap, Broken) ] (function
              | Read -> [ receive dali backward_frame ]
              | Broken -> [ garbled := vdd ]);
            branch garbled [ report Garbled ];
            (* more bits after the 8th: not a backward frame *)
            wait stop_condition ~timeout:(us 2100) ~else_:[ report Garbled ];
            report Ok ]
      | Collision ->
          [ drive dali_tx low;
            hold (us 1300) (* break: 1.2..1.4 ms *);
            drive dali_tx high;
            collisions := collisions +:. 1;
            second := gnd (* a send-twice pair starts again *);
            branch (collisions ==:. 5) [ report Not_sent ];
            goto Settle ]
      | Down -> [ fail Bus_power_down ]) ]

let%process controller = [ control ]

(* ---------------- Hearing the bus ---------------- *)

(* Every frame, whoever sends it: its bytes, then its size in bytes (1 is
   a backward frame, 2 a forward frame to gear, 3 one to control devices;
   0 a fragment). The start bit is skipped with a 1-bit [~hunt]. *)
let%to_host heard = bits 8 and heard_sizes = bits 2
let%var size = bits 2

let%transaction listen =
  [ forever
      [ wait (falls dali_rx);
        receive dali ~hunt:vdd [ stream heard ~until:frame_gap ~count:size ];
        push heard_sizes size ] ]

let%process monitor = [ listen ]

(* the monitor reads the bus on its own pin (ui 1, tied to ui 0 on the
   board): a chip pin is one port (Core.Wiring), and both processes put
   read words on their dali_rx port *)
let%program dali_board =
  chip [ place controller [ dali_tx => uo 0; dali_rx => ui 0 ]; place monitor [ dali_rx => ui 1 ] ]

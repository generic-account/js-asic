(* MIDI 1.0 in/out with running status (MIDI 1.0 Detailed Specification,
   4.2, MMA 1996).

   Hardware (spec "Hardware", p. 1 / electrical spec): 31.25 kbaud +-1 %,
   asynchronous, a start bit, 8 data bits D0 first, a stop bit: 320 us a
   character. 31250 baud = 1920 cycles at 60 MHz, exactly.

   Messages (spec "Data format", Table I/II): a status byte (bit 7 set)
   then data bytes (bit 7 clear). Channel messages 8n, 9n, An, Bn, En take
   2 data bytes, Cn and Dn 1. System common: F1 and F3 1, F2 2, F6 (and
   undefined F4, F5) none, F7 EOX ends a system exclusive F0 ... F7 of any
   number of data bytes. System realtime F8..FF are single bytes.

   Running status (spec "Running status", p. 5): for channel messages a
   transmitter may omit the status byte when it is the same as the last
   one sent; a receiver keeps the last channel status and applies it to
   data bytes that come without one. System exclusive and system common
   messages cancel running status (the receiver then ignores data bytes
   until the next status). Realtime messages (p. 30, "System Real Time
   Messages") may be sent at any time, even between the bytes of another
   message, and do not affect running status. *)
open Protodsl.Proto

let bit = 1920 (* 31250 baud *)

(* ---------------- MIDI OUT ---------------- *)

let%pin midi_out = output
let out_line = line ~tx:midi_out ~bit_order:Lsb_first (Timing.period (cycles bit))

(* The host pushes whole messages, status byte always included, into
   tx_msgs; realtime bytes into tx_rt, which go at the next character
   boundary, ahead of the rest. *)
let%from_host tx_msgs = bits 8 ~depth:64
let%from_host tx_rt = bits 8 ~depth:8
let%var tb = bits 8 and last = bits 8 (* last channel status sent, 0: none *)

let send_b = send out_line [ chars ~stop:1 [ field tb ] ]

let%transaction transmit =
  [ last := zero 8;
    forever
      [ wait (has_data tx_rt |: has_data tx_msgs);
        branch (has_data tx_rt)
          [ pop tx_rt ~into:tb; send_b ]
          ~else_:
            [ pop tx_msgs ~into:tb;
              branch (tb <:. 0x80)
                [ send_b ]
                ~else_:
                  [ branch (tb >=:. 0xF8)
                      [ send_b ] (* realtime: no effect on running status *)
                      ~else_:
                        [ branch (tb >=:. 0xF0)
                            [ last := zero 8; send_b ] (* system common / exclusive: cancels running status *)
                            ~else_:[ branch (tb ==: last) [ (* running status: omitted *) ] ~else_:[ last := tb; send_b ] ] ] ] ] ] ]

let%process midi_tx = [ transmit ]

(* ---------------- MIDI IN ---------------- *)

let%pin midi_in = input
let in_line = line ~rx:midi_in ~bit_order:Lsb_first (Timing.period (cycles bit))

(* Whole messages to the host: status @ data1 @ data2 (0 where none). A
   system exclusive goes as (F0, 0, 0), then (F0, d, 0) per data byte, then
   (F7, 0, 0). Realtime bytes go to rx_rt as they come. *)
let%to_host rx_msgs = bits 24 ~depth:16
let%to_host rx_rt = bits 8 ~depth:8
let%to_host rx_errors = bits 8 (* a character with a bad stop bit *)
let%var rb = bits 8 and st = bits 8 (* the status data bytes go with: running status; 0 none *)
let%var need = bits 2 and have = bits 1 and d1 = bits 8 and common = bits 1

let msg a b c = push rx_msgs (a @: b @: c)

(* a message just completed: running status stays for channel messages,
   system common cancels it *)
let complete = seq [ have := gnd; branch common [ st := zero 8 ] ]

type rst = Rx

let%transaction receive_loop =
  [ st := zero 8;
    machine Rx (fun Rx ->
      [ receive in_line [ chars ~stop:1 ~else_:[ push rx_errors rb; st := zero 8; goto Rx ] [ field rb ] ];
        branch (rb >=:. 0xF8)
          [ push rx_rt rb ]
          ~else_:
            [ branch (rb >=:. 0xF0)
                [ (* system common / exclusive: cancels running status *)
                  st := rb;
                  have := gnd;
                  common := vdd;
                  branch ((rb ==:. 0xF1) |: (rb ==:. 0xF3))
                    [ need := of_int ~width:2 1 ]
                    ~else_:
                      [ branch (rb ==:. 0xF2)
                          [ need := of_int ~width:2 2 ]
                          ~else_:[ need := zero 2; msg rb (zero 8) (zero 8); branch (rb <>:. 0xF0) [ st := zero 8 ] ] ] ]
                ~else_:
                  [ branch (rb >=:. 0x80)
                      [ st := rb; have := gnd; common := gnd; need := mux2 (rb.:[7, 5] ==:. 0b110) (of_int ~width:2 1) (of_int ~width:2 2) ]
                      ~else_:
                        [ (* a data byte *)
                          branch (st ==:. 0xF0)
                            [ msg st rb (zero 8) ]
                            ~else_:
                              [ branch (st <>:. 0)
                                  [ branch have
                                      [ msg st d1 rb; complete ]
                                      ~else_:
                                        [ branch (need ==:. 1) [ msg st rb (zero 8); complete ] ~else_:[ d1 := rb; have := vdd ] ] ]
                                (* else: no status yet, or cancelled: ignored *) ] ] ] ];
        goto Rx ]) ]

let%process midi_rx = [ receive_loop ]

(* MIDI OUT drives the opto-isolated current loop through a buffer; MIDI
   IN comes from the opto-isolator's output (idle high). *)
let%program midi_board = chip [ place midi_tx [ midi_out => uo 0 ]; place midi_rx [ midi_in => ui 0 ] ]

let programs = [ ("midi_board", midi_board) ]

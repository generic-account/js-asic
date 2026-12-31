(* DCC (NMRA S-9.1 electrical, S-9.2 baseline packets): command station
   transmitter and decoder receiver.

   S-9.1: each bit is two half periods of opposite polarity on the track:
     1: 58 us + 58 us (a decoder accepts 52..64 us halves)
     0: >= 100 us each half (95..9900 us; a station sends 100)
   The track is driven by an H-bridge: two complementary outputs. Polarity
   is irrelevant (the decoder sees either).
   S-9.2 packet: preamble >= 14 ones (a decoder needs >= 10, then a 0)
     | 0 | byte | 0 | byte ... | 0 | error byte (XOR of the bytes) | 1
   bytes MSB first. With no command to send, the station sends idle
   packets (FF 00 FF) so the track stays powered and clocked.

   Lines: a pulses line whose symbols start low, so the level 79 us after
   a symbol's start is high for a 1 (in its 2nd half) and low for a 0
   (still in its first): the pulses reader returns that raw level. A
   reader syncs on each fall; with the signal inverted it syncs on the
   middle of each bit instead and, the halves being equal, reads the same
   bits (79 us after the middle of a 1 is the next bit's first half, which
   starts high for both symbols when inverted).

   dcc_core.ml (r5, set 1 on the core): this file with rail B a pin of the
   station (the core has no chip-level copy: a process drives both rails),
   held high here (the old DSL has no second rail in a process: only the
   chip's copy), so the host names match the core station's. *)
open Protodsl.Proto

type error = Bad_length | Bad_checksum | Too_long

let read_at = ns 79_000
let dcc_symbols = Timing.pulses ~zero:[ (low, us 100); (high, us 100) ] ~one:[ (low, us 58); (high, us 58) ] ~read:read_at ()

(* ---------------- Command station ---------------- *)

let%pin rail_a = output and rail_b = output
let%from_host packet_lengths = bits 3 (* bytes in the packet, 2..5, error byte not counted *)
let%from_host packet_bytes = bits 8
let%var byte = bits 8 and chk = bits 8 and left = bits 3

let track = line ~tx:rail_a ~idle:low ~bit_order:Msb_first dcc_symbols

let preamble = reserved (ones 14)
let with_start b = [ reserved gnd; field b ]

type tx_state = Next | Bytes | Idle_packet

let%transaction command_station =
  [ drive rail_b high;
    machine Next (function
      | Next ->
          [ branch (has_data packet_lengths) [ pop packet_lengths ~into:left; chk := zero 8; send track [ preamble ]; goto Bytes ];
            goto Idle_packet ]
      | Bytes ->
          [ pop packet_bytes ~into:byte;
            chk := chk ^: byte;
            left := left -:. 1;
            send track (with_start byte);
            branch (left <>:. 0) [ goto Bytes ];
            send track (with_start chk @ [ reserved vdd (* packet end bit *) ]);
            goto Next ]
      | Idle_packet (* S-9.2: FF 00, error byte FF *) ->
          [ send track
              [ preamble; reserved (of_int ~width:28 0b0_11111111_0_00000000_0_11111111_1) ];
            goto Next ]) ]

let%process station = [ command_station ]

(* ---------------- Decoder ---------------- *)

let%pin track_in = input
let%to_host rx_bytes = bits 8 ~depth:16
let%to_host rx_packets = bits 4 (* status (1 ok, 0 bad checksum) and the byte count incl. the error byte *)
let%var rb = bits 8 and sep = bits 1 and rchk = bits 8 and count = bits 3

let track_rx = line ~rx:track_in ~bit_order:Msb_first dcc_symbols

type rx_state = Hunt | Byte | Done

let%transaction decode =
  [ machine Hunt (function
      | Hunt ->
          [ (* >= 10 ones then the packet start bit *)
            receive track_rx ~hunt:(of_int ~width:11 0b11111111110) [];
            rchk := zero 8;
            count := zero 3;
            goto Byte ]
      | Byte ->
          [ receive track_rx [ field rb; field sep ];
            push rx_bytes rb;
            rchk := rchk ^: rb;
            count := count +:. 1;
            branch sep [ goto Done ];
            (* S-9.2.1 extended packets: at most 6 bytes with the error byte *)
            branch (count ==:. 6) [ push rx_packets (gnd @: count); goto Hunt ];
            goto Byte ]
      | Done -> [ push rx_packets ((rchk ==:. 0) @: count); goto Hunt ]) ]

let%process decoder = [ decode ]

let%program dcc_board =
  chip [ place station [ rail_a => uo 0; rail_b => uo 1 ]; place decoder [ track_in => ui 0 ] ]

let programs = [ ("dcc_core", dcc_board) ]

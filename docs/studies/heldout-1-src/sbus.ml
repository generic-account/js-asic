(* Futaba S.BUS (as published by Futaba and reverse-documented, e.g. the
   "S.BUS protocol" notes used by PX4/ArduPilot): an inverted UART at
   100 000 baud, 8E2 (start, 8 data LSB first, even parity, 2 stop), 25-byte
   frames every 14 ms (7 ms in high-speed mode):

     0x0F | 22 bytes: 16 channels x 11 bits, LSB first, packed | flags | 0x00
     flags: bit 0 ch17, bit 1 ch18, bit 2 frame lost, bit 3 failsafe

   Inverted: the line rests low and a start bit is high. 100 kbaud is 600
   cycles a bit; a frame is 25 x 12 bits = 3 ms.

   The channel packing is the line's: a frame is the bit string
   [0x0F; ch1 (11 bits) .. ch16; flags; 0x00] cut into 8-bit characters,
   which is what [chars] does with items of any width, so the channels
   are a [stream] of 11-bit words inside [chars].

   GAP (inversion): a line has no inverted polarity and [chars] assumes a
   high idle and a low start bit. TX: drive an internal pin and [copy
   ~inverted] it onto the S.BUS pin (costs a second output pin; a copy is
   onto uo/uio only). RX: no input inversion at all; [sbus_rx] assumes the
   usual external inverter; [sbus_rx_raw] reads the inverted line on a
   plain NRZ period line one character at a time (start, 8 data, parity
   read as odd over the inverted bits, 2 stop) and pushes each byte; the
   host then unpacks the 11-bit channels. *)
open Protodsl.Proto
[@@@warning "-8"] (* the nested machines share one state type (r5: built at this tree) *)

let baud = cycles 600

(* ---------------- Transmitter ---------------- *)

let%pin sbus_tx = output (* not inverted; the program copies it, inverted, onto the S.BUS pin *)
let%param high_speed = bits 1 (* 1: a frame every 7 ms, else 14 ms *)
let%from_host tx_channels = bits 11 ~depth:16
let%from_host tx_flags = bits 8
let%var flags_out = bits 8 and since_frame = bits 1

let uart_tx = line ~tx:sbus_tx ~bit_order:Lsb_first (Timing.period baud)
let byte v = of_int ~width:8 v

let frame_tx = [ chars ~parity:`Even ~stop:2 [ reserved (byte 0x0F); stream tx_channels ~words:(of_int ~width:5 16); field flags_out; reserved (byte 0x00) ] ]

let%transaction transmit =
  [ since_frame := vdd;
    forever
      [ wait (has_data tx_channels ~words:(of_int ~width:5 16) &: has_data tx_flags);
        pop tx_flags ~into:flags_out;
        branch high_speed [ wait (stable since_frame ~for_:(ms 7)) ] ~else_:[ wait (stable since_frame ~for_:(ms 14)) ];
        since_frame := vdd;
        send uart_tx frame_tx ] ]

let%process sbus_transmitter = [ transmit ]

(* ---------------- Receiver (after an inverter) ---------------- *)

let%pin sbus_rx = input
let%to_host rx_channels = bits 11 ~depth:16
let%to_host rx_status = bits 10 (* status(2), flags(8): one per frame *)
let%var flags_in = bits 8 and ok = bits 1

let uart_rx = line ~rx:sbus_rx ~bit_order:Lsb_first (Timing.period baud)

(* Between frames the line idles >= 4 ms; inside one it is never idle for
   more than a character (the longest high run is 10 bits). *)
let gap = stable (is sbus_rx high) ~for_:(us 300)

type status = Good | Bad_char | Bad_footer | Lost
type rx_state = Sync | Body | Broken

let report s = push rx_status (code s ~width:2 @: flags_in)

let%transaction receive_frames =
  [ machine Sync (function
      | Sync ->
          [ wait gap;
            (* the header alone, so that the ~on below starts inside a frame *)
            receive uart_rx [ chars ~parity:`Even ~stop:2 ~ok ~else_:[ goto Sync ] [ expect (byte 0x0F) ~else_:[ goto Sync ] ] ];
            branch (~:ok) [ goto Sync ];
            machine Body ~on:[ (gap, Broken) ] (function
              | Body ->
                  [ receive uart_rx
                      [ chars ~parity:`Even ~stop:2 ~ok ~else_:[ report Bad_char; goto Broken ]
                          [ stream rx_channels ~words:(of_int ~width:5 16); field flags_in; expect (byte 0x00) ~else_:[ report Bad_footer; goto Broken ] ] ];
                    branch ok [ report Good ] ~else_:[ report Bad_char ] ]
              | Broken -> [ report Lost ]);
            goto Sync ]) ]

let%process sbus_receiver = [ receive_frames ]

(* ---------------- Receiver on the inverted line itself ---------------- *)

let%pin sbus_inv = input
let%to_host rx_bytes = bits 10 (* first byte of a frame, bad character, byte *)
let%var raw = bits 8 and pok = bits 1 and first = bits 1 and n = bits 5

let raw_rx = line ~rx:sbus_inv ~bit_order:Lsb_first (Timing.period baud)
let gap_inv = stable (is sbus_inv low) ~for_:(us 300)

type raw_state = Raw_sync | Raw_byte

(* even parity over 9 true bits = odd parity over the 8 inverted data bits
   and the inverted parity bit *)
let%transaction receive_raw =
  [ machine Raw_sync (function
      | Raw_sync -> [ wait gap_inv; first := vdd; n := zero 5; goto Raw_byte ]
      | Raw_byte ->
          [ wait (rises sbus_inv) (* a start bit *);
            receive raw_rx
              [ reserved vdd;
                crc ~width:1 ~poly:1 ~xor_out:1 ~ok:pok [ field raw ];
                expect gnd ~else_:[ push rx_bytes (first @: vdd @: ~:raw); goto Raw_sync ];
                expect gnd ~else_:[ push rx_bytes (first @: vdd @: ~:raw); goto Raw_sync ] ];
            push rx_bytes (first @: ~:pok @: ~:raw);
            first := gnd;
            n := n +:. 1;
            branch (n ==:. 25) [ n := zero 5; goto Raw_sync ];
            goto Raw_byte ]) ]

let%process sbus_receiver_raw = [ receive_raw ]

(* uo 0: the UART level; uo 1: the S.BUS (inverted) line. *)
let%program sbus_board =
  chip ~copies:[ copy ~inverted:true ~from:(uo 0) (uo 1) ]
    [ place sbus_transmitter [ sbus_tx => uo 0 ]; place sbus_receiver [ sbus_rx => ui 0 ]; place sbus_receiver_raw [ sbus_inv => ui 1 ] ]

let programs = [ ("sbus", sbus_board) ]

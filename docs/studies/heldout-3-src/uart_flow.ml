(* UART with RTS/CTS hardware flow control, 8N1, LSB first.

   Sources: the UART character is the usual async frame (EIA/TIA-232-F
   signals; as in the TI TL16C550D / TL16C750 data sheets). Flow control
   is the 16550D / 16750 "auto flow control" (TL16C550D data sheet,
   section "Auto-flow control", figures "Auto-CTS" and "Auto-RTS"):
   - Auto-CTS: the transmitter checks CTS before each character; when CTS
     is deasserted it finishes the character it is sending and starts no
     other. So at most the current character after CTS deasserts.
   - Auto-RTS: RTS is deasserted when the receive FIFO reaches its trigger
     level, and asserted again when there is room.
   RTS and CTS are active low at the UART's pins (nRTS, nCTS), as on the
   16550.

   Bit rate: 115200 baud = 520.83 cycles at 60 MHz; 521 cycles is +0.03 %
   off (the 16550's own divisor error at 1.8432 MHz is 0 %, any UART
   tolerates a few %). [bit] is a module value so the speed probe can
   vary it. *)
open Protodsl.Proto

let bit = try int_of_string (Sys.getenv "UART_FLOW_BIT") with Not_found -> 521 (* 115200 baud *)

(* ---------------- Transmitter (auto-CTS) ---------------- *)

let%pin txd = output
let%pin cts_n = input
let tx_line = line ~tx:txd ~bit_order:Lsb_first (Timing.period (cycles bit))
let%from_host tx_bytes = bits 8 ~depth:16
let%var tb = bits 8

(* The CTS check is right before each start bit: the [wait] ends the cycle
   after the engine sees CTS low, and the start bit is the next timed step
   (no step between). A CTS rise seen after that is for the next
   character (TL16C550D: "the transmitter completes the current
   character"). *)
let%transaction transmit =
  [ forever [ pop tx_bytes ~into:tb; wait (is cts_n low); send tx_line [ chars ~stop:1 [ field tb ] ] ] ]

let%process uart_tx = [ transmit ]

(* ---------------- Receiver (auto-RTS) ---------------- *)

let%pin rxd = input
let%pin rts_n = output
let rx_line = line ~rx:rxd ~bit_order:Lsb_first (Timing.period (cycles bit))
let%to_host rx_bytes = bits 8 ~depth:16
let%to_host rx_errors = bits 8 (* the byte read with a bad stop bit *)
let%var rb = bits 8

(* Trigger level: RTS goes high once fewer than [room] entries are free
   (12 of 16 full, the 16550's highest RX trigger is 14). The partner may
   still send the character it is in and, if it saw RTS late, one more:
   4 entries cover that. GAP: only one ~words threshold per FIFO, so no
   hysteresis (16750: deassert at the trigger, assert when emptied); RTS
   is asserted again as soon as [room] entries are free. *)
let room = 4

type rst = Open | Rx | Check | Throttled | T_rx | T_done

(* While throttled, characters the partner still sends are received.
   Once rx has been idle for a whole character (10 bits) the partner has
   stopped (it checks CTS before each start bit), so the [~on] never cuts
   off a character in flight (a cut-off receive drops it); then wait for
   room and assert RTS again.
   GAP (barrel): the barrel condition unit has no channel sources in a
   combined watch, so [has_room &: stable rxd] (one ~on) is refused there;
   split into the idle ~on, then a wait on has_room alone. *)
let idle_char = stable (is rxd high) ~for_:(cycles (10 * bit))

let rx_char next = [ receive rx_line [ chars ~stop:1 ~else_:[ push rx_errors rb; goto next ] [ field rb ] ]; push rx_bytes rb; goto next ]

let%transaction receive_loop =
  [ machine Open (function
      | Open -> [ drive rts_n low; goto Rx ]
      | Rx -> rx_char Check
      | Check -> [ branch (has_room ~words:(of_int ~width:8 room) rx_bytes) [ goto Rx ] ~else_:[ goto Throttled ] ]
      | Throttled ->
          [ drive rts_n high;
            machine T_rx ~on:[ (idle_char, T_done) ] (function T_rx -> rx_char T_rx | T_done -> [] | _ -> []);
            wait (has_room ~words:(of_int ~width:8 room) rx_bytes);
            goto Open ]
      | T_rx | T_done -> []) ]

let%process uart_rx = [ receive_loop ]

let%program uart_flow_board =
  chip [ place uart_tx [ txd => uo 0; cts_n => ui 1 ]; place uart_rx [ rxd => ui 0; rts_n => uo 1 ] ]

let programs = [ ("uart_flow_board", uart_flow_board) ]

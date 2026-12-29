(* IrDA SIR transceiver, 115.2 kbit/s: the encoder/decoder between a
   host's bytes and an IR transceiver module (LED driver input TXD,
   receiver output RXD), i.e. what an IrDA "SIR ENDEC" does.

   Spec: Infrared Data Association, "Serial Infrared Physical Layer
   Specification" (IrPHY), version 1.4 (2001). Written from memory, the
   document not at hand (spec caveat); the numbers are the well-known
   ones:
   - section 5.1 (SIR modulation, "RZI"): UART framing, 1 start bit, 8
     data bits LSB first, 1 stop bit, no parity (IrLAP/IrPHY: "asynchronous
     ... start bit, 8 data bits, stop bit"). A 0 bit is sent as a light
     pulse, a 1 bit as no pulse ("Return to Zero Inverted": the inverse of
     a UART's sense, where the idle 1 is the active level).
   - Table 1 (SIR signalling rates and pulse durations): 115.2 kbit/s:
     bit time 8.68 us; the pulse is 3/16 of a bit, 1.63 us nominal;
     minimum 1.41 us, maximum 2.23 us (3/16 + 0.6 us). Rate tolerance
     +-0.87 %. The 1.63 us pulse is also allowed at every lower rate (the
     "1.6 us" option); at 115.2k it is the 3/16 pulse itself.
   - The transceiver module (e.g. Vishay TFDU4101 data sheet, "TXD: high
     = LED on"; "RXD: active low, a pulse per light pulse") inverts the
     receive side: RXD idles high and goes low for each light pulse.
   1 cycle = 16.67 ns. 115 200 baud = 520.83 cycles: 521 (115 163 baud,
   -0.03 %, inside +-0.87 %). 3/16 of 521 = 97.7: the pulse is 98 cycles
   (1.633 us). *)
open Protodsl.Proto

let%pin txd = output and rxd = input

let bit = 521
let pulse = 98

(* TX: the probed form, written directly. Logically a UART whose 0 is a
   3/16 low pulse and whose 1 is high for the whole bit, on an
   [~inverted:true] line: on the wire (TXD) a 0 is a 98-cycle HIGH pulse
   (LED on) and the line idles low (LED off). The two symbols start at
   different levels, so they form an alphabet (Timing.pulses). *)
let ir_tx =
  line ~tx:txd ~idle:high ~inverted:true ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (low, cycles pulse); (high, cycles (bit - pulse)) ] ~one:[ (high, cycles bit) ] ())

(* RX: RXD is low during a light pulse, so a 0 bit reads low at the start
   of its bit and a 1 reads high throughout: a UART read early. The
   reader resyncs to each start bit's fall (chars) and reads each bit 40
   cycles (0.67 us) after its change: inside the shortest pulse (1.41 us
   = 85 cycles) with margin for the +-0.87 % rate over 10 bits (+-45
   cycles at the stop bit). *)
let ir_rx = line ~rx:rxd ~bit_order:Lsb_first (Timing.period ~sample:(cycles 40) (cycles bit))

let%from_host tx_bytes = bits 8 ~depth:16
let%to_host rx_bytes = bits 8 ~depth:16
let%var b = bits 8 and ok = bits 1 and r = bits 8

type err = Framing

let transmit_on l = [ forever [ pop tx_bytes ~into:b; send l [ chars ~stop:1 [ field b ] ] ] ]

(* WORKAROUND (barrel): the barrel refuses [~inverted] here ("line
   ~inverted with this timing: the port has no invert bit ...; lowered
   on NRZ period lines only"). The same symbols written at their wire
   levels instead: a 0 is a high pulse then low, a 1 low throughout, the
   line idling low (the logical sense is then the alphabet's own). *)
let ir_tx_wire =
  line ~tx:txd ~idle:low ~bit_order:Lsb_first
    (Timing.pulses ~zero:[ (high, cycles pulse); (low, cycles (bit - pulse)) ] ~one:[ (low, cycles bit) ] ())

let%transaction transmit = transmit_on ir_tx_wire

(* WORKAROUND (barrel): [transmit] (a character per frame, a pop between)
   is refused, "needs more than 8 slots": the compiler finds the next
   frame's first item 3 cycles late at any slot count (set 3 gap 1), though
   a chars start bit is never due for its sender (proto.mli Lines: due).
   [n] characters in one frame instead: the host gives the count. *)
let%param n = bits 8
let%transaction transmit_n = [ send ir_tx_wire [ chars ~stop:1 [ stream tx_bytes ~words:n ] ] ]

(* a framing error (stop bit read as a pulse) is counted by the host from
   the flag in bit 8 *)
let%to_host rx_errors = bits 8
let%var nerr = bits 8

let%transaction receive_bytes =
  [ forever
      [ receive ir_rx [ chars ~stop:1 ~ok [ field r ] ];
        branch ok [ push rx_bytes r ] ~else_:[ nerr := nerr +:. 1; push rx_errors nerr ] ] ]

let%process irda_tx = [ transmit_n ]
let%process irda_tx_loop = [ transmit ]
let%process irda_rx = [ receive_bytes ]
let%program irda_board = chip [ place irda_tx [ txd => uo 0 ]; place irda_rx [ rxd => ui 0 ] ]

(* the byte loop and the direct form ([ir_tx], ~inverted) are built for
   the neutral target only: the barrel target refuses them as the program
   (slots) or the process (~inverted) is declared *)
let irda_board_loop =
  match !target with
  | Neutral -> Some (Declare.program "irda_board_loop" (chip [ place irda_tx_loop [ txd => uo 0 ]; place irda_rx [ rxd => ui 0 ] ]))
  | Barrel _ -> None

let irda_board_inv =
  match !target with
  | Neutral ->
      let tx = Declare.process "irda_tx_loop" [ Declare.transaction "transmit" (transmit_on ir_tx) ] in
      Some (Declare.program "irda_board_inv" (chip [ place tx [ txd => uo 0 ]; place irda_rx [ rxd => ui 0 ] ]))
  | Barrel _ -> None

let programs =
  [ ("irda_board", irda_board) ]
  @ List.filter_map (fun (n, b) -> Option.map (fun b -> (n, b)) b) [ ("irda_board_loop", irda_board_loop); ("irda_board_inv", irda_board_inv) ]

(* Held-out set 4: the IrDA SIR 115.2 kbit/s ENDEC (docs/studies/heldout-4-src/irda.ml,
   its spec notes) in the core. Host names: param n, FIFOs tx_bytes,
   rx_bytes, rx_errors, pins txd rxd; transactions transmit_n (irda_tx),
   transmit (irda_tx_loop: the old direct form, a pop a character),
   receive_bytes (irda_rx).

   TX: RZI at the wire's levels: a 0 is a 98-cycle high pulse (3/16 of the
   521-cycle bit) then low, a 1 low throughout; the line idles low. The
   pulse alphabet is segments (Lib_misc.seg_bits: exact lengths; the
   coder's cells are equal, and 521 / 16 is not whole). Characters go back
   to back on the bit grid while the thread keeps the queue full.
   RX: a UART read early: start on RXD's fall, each bit read 40 cycles
   after its change (inside the shortest pulse, 85 cycles). *)
open Jscore
open Core
open Lib

let bit = 521
let pulse = 98
let zero = [ (`High, pulse); (`Low, bit - pulse) ] and one = [ (`Low, bit) ]

(* a character's 10 bits, LSB first: start 0, 8 data, stop 1 *)
let char v b = [ Set (v, Op (Or, Op (Shl, R b, K 1), K 0x200)) ]
let tx_coder = coder ~idle:Low (rate (K 1) (K 1))

let irda_tx () =
  let txd = pin "txd" in
  proc "irda_tx" [ (txd, `Out) ] (fun () ->
      let n = param "n" 8 and b = var "b" 8 and v = var "v" 10 and cnt = var "cnt" 4 and left = var "left" 8 in
      let tx_bytes = chan ~to_host:false "tx_bytes" in
      [ { tr_name = "transmit_n";
          blocks =
            [ { name = "go"; body = [ Config (txd, tx_coder); Set (left, R n) ] };
              { name = "next"; body = [ If (R left ==: K 0, [ End None ], []); Pop (tx_bytes, b); Set (left, R left -: K 1) ] @ char v b } ]
            @ Lib_misc.seg_bits ~pre:"c" txd ~v ~cnt 10 ~zero ~one
            @ [ { name = "again"; body = [ Goto "next" ] } ] } ])

let irda_tx_loop () =
  let txd = pin "txd" in
  proc "irda_tx_loop" [ (txd, `Out) ] (fun () ->
      let b = var "b" 8 and v = var "v" 10 and cnt = var "cnt" 4 in
      let tx_bytes = chan ~to_host:false "tx_bytes" in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "go"; body = [ Config (txd, tx_coder) ] }; { name = "next"; body = Pop (tx_bytes, b) :: char v b } ]
            @ Lib_misc.seg_bits ~pre:"c" txd ~v ~cnt 10 ~zero ~one
            @ [ { name = "again"; body = [ Goto "next" ] } ] } ])

let irda_rx () =
  let rxd = pin "rxd" in
  proc "irda_rx" [ (rxd, `In) ] (fun () ->
      let w = var "w" 10 and nerr = var "nerr" 8 in
      let rx_bytes = chan ~to_host:true "rx_bytes" and rx_errors = chan ~to_host:true "rx_errors" in
      [ { tr_name = "receive_bytes";
          blocks =
            [ { name = "go"; body = [ Config (rxd, coder ~start_on:Fall (rate (K 40) (K (bit - 40)))); Put (rxd, rx_word ~rep:true 10, None) ] };
              { name = "next";
                body =
                  [ Get (rxd, w, 10);
                    (* the stop bit read as a pulse: a framing error *)
                    If (Ext (R w, 9, 1), [ Push (rx_bytes, Ext (R w, 1, 8)) ], [ Set (nerr, R nerr +: K 1); Push (rx_errors, R nerr) ]);
                    Goto "next" ] } ] } ])

let all = [ ("irda_tx", irda_tx, []); ("irda_tx_loop", irda_tx_loop, []); ("irda_rx", irda_rx, []) ]

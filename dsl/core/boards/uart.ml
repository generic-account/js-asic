(* dsl/examples/uart.ml (8E1, divisor from the host, at least 16) in the
   core. The old process's host names: param baud_divisor, FIFOs tx_data
   / rx_data, pins tx / rx, transactions send_bytes / receive_bytes. *)
open Jscore
open Core
open Lib

(* the bit time: the divisor, at least 16 (cycles_of ~min); read at half *)
let bit_time div bt half = [ Set (bt, R div); If (Op (Ltu, R bt, K 16), [ Set (bt, K 16) ], []); Set (half, Op (Shr, R bt, K 1)) ]
let uart_coder ?start_on ?idle bt half = coder ?start_on ?idle (rate (R half) (Op (Sub, R bt, R half)))

let transmitter () =
  let tx = pin "tx" in
  proc "transmitter" [ (tx, `Out) ] (fun () ->
      let div = param "baud_divisor" 16 and bt = var "bt" 16 and half = var "half" 16 and byte = var "tx_byte" 8 in
      let tx_data = chan ~to_host:false "tx_data" in
      [ { tr_name = "send_bytes";
          blocks =
            [ { name = "init"; body = bit_time div bt half @ [ Config (tx, uart_coder ~idle:High bt half) ] };
              { name = "loop"; body = [ Pop (tx_data, byte); Put (tx, tx_word ~last:true (char_word byte) 11, None); Goto "loop" ] } ] } ])

let receiver () =
  let rx = pin "rx" in
  proc "receiver" [ (rx, `In) ] (fun () ->
      let div = param "baud_divisor" 16 and bt = var "bt" 16 and half = var "half" 16 and w = var "w" 16 in
      let rx_data = chan ~to_host:true "rx_data" in
      let err n = Push (rx_data, K (0x100 lor n)) in
      [ { tr_name = "receive_bytes";
          blocks =
            [ { name = "init";
                body =
                  bit_time div bt half
                  @ [ Config (rx, uart_coder ~start_on:Fall bt half);
                      (* start, 8 data, parity, stop: re-armed at each start fall *)
                      Put (rx, rx_word ~rep:true 11, None) ] };
              { name = "next";
                body =
                  [ Get (rx, w, 11);
                    If (Op (Eq, Ext (R w, 10, 1), K 0), [ err 2; Goto "next" ], []);
                    If (Par (Ext (R w, 1, 9)), [ err 1; Goto "next" ], []);
                    Push (rx_data, Ext (R w, 1, 8));
                    Goto "next" ] } ] } ])

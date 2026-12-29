(* Coded lines in the core: dsl/interp/test/t_paths.ml's Manchester and
   NRZI pairs (tests "manchester", "nrzi"), with the old host names:
   param b, var r, FIFO got (to the host), pins tx / rx; transactions
   m_send / m_receive, nrzi_send / nrzi_receive. The codes are
   Linecoder's (manchester: 1 = low then high, two cells a bit; nrzi: a 0
   changes the level), run by the port's coder (package R5: the bank). *)
open Jscore
open Core
open Lib

(* ---- Manchester, 20 cycles a bit (cells of 10), MSB first ---- *)

let m_sender () =
  let tx = pin "tx" in
  proc "m_sender" [ (tx, `Out) ] (fun () ->
      let b = param "b" 8 in
      [ { tr_name = "m_send";
          blocks =
            [ { name = "send";
                body =
                  [ Config (tx, coder ~idle:High ~msb:true ~code:Linecoder.manchester (rate (K 5) (K 5)));
                    Put (tx, tx_word ~last:true (R b) 8, None) ] } ] } ])

(* the old receive waits for rx's fall (a 1's first half from idle high),
   then reads: here the word starts at that fall (start_on), each fall
   re-times the cell (resync; a Manchester fall is always a cell boundary) *)
let m_receiver () =
  let rx = pin "rx" in
  proc "m_receiver" [ (rx, `In) ] (fun () ->
      let r = var "r" 8 in
      let got = chan ~to_host:true "got" in
      [ { tr_name = "m_receive";
          blocks =
            [ { name = "receive";
                body =
                  [ Config (rx, coder ~msb:true ~start_on:Fall ~resync:Fall ~code:Linecoder.manchester (rate (K 5) (K 5)));
                    Put (rx, rx_word ~last:true 8, None);
                    Get (rx, r, 8);
                    Push (got, R r) ] } ] } ])

(* ---- NRZI, 20 cycles a bit, LSB first: SYNC (0x80) then b ---- *)

let nrzi_sender () =
  let tx = pin "tx" in
  proc "nrzi_sender" [ (tx, `Out) ] (fun () ->
      let b = param "b" 8 in
      [ { tr_name = "nrzi_send";
          blocks =
            [ { name = "send";
                body =
                  [ Config (tx, coder ~idle:High ~code:Linecoder.nrzi (rate (K 10) (K 10)));
                    Put (tx, tx_word ~last:true (word_value ~msb:false [ C (0x80, 8); F (b, 8) ]) 16, None) ] } ] } ])

(* the old receive: wait for rx's fall, then hunt 0, 1 (~hunt:0b10) and
   read 8 bits. A hunting word's n bits are the n after the match: the
   2-bit hunt word reads b's low 2 bits, a 6-bit word the rest *)
let nrzi_receiver () =
  let rx = pin "rx" in
  proc "nrzi_receiver" [ (rx, `In) ] (fun () ->
      let r = var "r" 8 and hi = var "hi" 8 in
      let got = chan ~to_host:true "got" in
      let fall = falls rx in
      [ { tr_name = "nrzi_receive";
          blocks =
            [ { name = "receive";
                body =
                  [ Config (rx, coder ~hunt:true ~code:Linecoder.nrzi (rate (K 10) (K 10))) ]
                  @ wait_edge fall
                  @ [ Put (rx, Word { v = K 0b10; n = K 2; drive = false; read = true; check = `No; rep = false; last = false; raw = false }, None);
                      Put (rx, rx_word ~last:true 6, None);
                      Get (rx, r, 2);
                      Get (rx, hi, 6);
                      Push (got, Op (Or, R r, Op (Shl, R hi, K 2))) ] } ] } ])

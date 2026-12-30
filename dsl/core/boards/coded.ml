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

(* t_fuzz.ml's mskip (r4-fuzz3 F1): a skip of one bit, then d4. The
   output's idle is high (driven: a uo pin); the skip is the line at its
   idle level for a bit (a Seg), then the word, from the segment's level *)
let m_skipper () =
  let o = pin "o" in
  proc "manch_skipper" [ (o, `Out) ] (fun () ->
      let d4 = param "d4" 4 in
      [ { tr_name = "manch_skip";
          blocks =
            [ { name = "send";
                body =
                  [ Config (o, coder ~idle:High ~msb:true ~code:Linecoder.manchester (rate (K 5) (K 5)));
                    Put (o, Seg { level = `High; len = K 20 }, None);
                    Put (o, tx_word ~last:true (R d4) 4, None) ] } ] } ])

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

(* the old receive waits for rx's fall, then hunts 0, 1 (~hunt:0b10) and
   reads 8 bits. Here: resync on both edges, so the read word from idle
   starts at the line's first edge (SYNC's first change; Port_spec /
   tport: an rsy RX word waits for an edge, as es) and each edge re-times
   the bit: the read grid follows the line, not the thread's latency
   (the RTL's WAIT-to-OUT is 9 cycles, the reference's 1: with a fixed
   grid from the Put the reads land on the bit edges). The word hunts
   SYNC (seven 0s, then 1) and reads b. A shorter pattern from a later
   start can match early: tport's hunt history starts as idle_lvl, which
   on an NRZI line reads as changes (0 bits). *)
let nrzi_receiver () =
  let rx = pin "rx" in
  proc "nrzi_receiver" [ (rx, `In) ] (fun () ->
      let r = var "r" 8 in
      let got = chan ~to_host:true "got" in
      [ { tr_name = "nrzi_receive";
          blocks =
            [ { name = "receive";
                body =
                  [ Config (rx, coder ~hunt:true ~resync:Both ~code:Linecoder.nrzi (rate (K 10) (K 10)));
                    Put (rx, Word { v = K 0x80; n = K 8; drive = false; read = true; check = `No; rep = false; last = true; raw = false }, None);
                    Get (rx, r, 8);
                    Push (got, R r) ] } ] } ])

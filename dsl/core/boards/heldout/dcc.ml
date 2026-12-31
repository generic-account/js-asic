(* Held-out set 1: DCC (NMRA S-9.1 / S-9.2) command station and decoder
   (docs/studies/heldout-1-src/dcc.ml, its spec notes; dcc_core.ml: rail B
   a pin of the station) in the core. Host names: station FIFOs
   packet_lengths packet_bytes, pins rail_a rail_b; decoder FIFOs
   rx_bytes rx_packets, pin track_in.

   Station: the dcc code (Linecoder.dcc, a cell 58 us = 3480 cycles: a 1
   is two cells, a 0 four, 116 + 116 us: S-9.1 allows 95..9900 us halves)
   on two ports in lockstep: rail A inverted (a bit starts low), rail B
   plain (its complement), both started At one cycle and always queued
   (idle packets FF 00 FF when the host has none), so every edge is the
   same cycle on both. Bits MSB first: the preamble (14 ones; it ends the
   packet before, the first At t), 0 + byte per byte, 0 + the XOR byte +
   the end 1.
   Decoder: as the old pulses reader: a 1-bit read word re-armed at each
   fall (start_on, rep), read 79 us after it (4736 cycles: a multiple of
   16 past 4095, and so the rest, 992): high is a 1. Either polarity (the old notes). The hunt
   (>= 10 ones, then a 0), bytes and separators in software. *)
open Jscore
open Core
open Lib

let cell = 3480

let station () =
  let ra = pin "rail_a" and rb = pin "rail_b" in
  proc "station" [ (ra, `Out); (rb, `Out) ] (fun () ->
      let lengths = chan ~to_host:false "packet_lengths" and bytes = chan ~to_host:false "packet_bytes" in
      let byte = var "byte" 8 and chk = var "chk" 8 and left = var "left" 3 and t = var "t" 16 in
      let line ~idle code = coder ~idle ~msb:true ~code (rate (K (cell / 2)) (K (cell - (cell / 2)))) in
      let send v n = [ Put (ra, tx_word v n, None); Put (rb, tx_word v n, None) ] in
      (* a packet's preamble ends the packet before: the first one At t *)
      let preamble = send (K 0x3FFF) 14 in
      let idle_bits = 0b0_11111111_0_00000000_0_11111111_1 in
      [ { tr_name = "command_station";
          blocks =
            [ { name = "init"; body = [ Config (ra, line ~idle:Low (Linecoder.inverted Linecoder.dcc)); Config (rb, line ~idle:High Linecoder.dcc);
                    Stamp t; Set (t, Op (Add, R t, K 256)); Put (ra, tx_word (K 0x3FFF) 14, Some t); Put (rb, tx_word (K 0x3FFF) 14, Some t) ] };
              { name = "Next"; body = [ If (Ev (Data lengths), [ Pop (lengths, left); Set (chk, K 0); Goto "Bytes" ], []) ] };
              { name = "Idle_packet"; body = send (K (idle_bits lsr 14)) 14 @ send (K (idle_bits land 0x3FFF)) 14 @ preamble @ [ Goto "Next" ] };
              { name = "Bytes";
                body =
                  [ Pop (bytes, byte); Set (chk, Op (Xor, R chk, R byte)); Set (left, Op (Sub, R left, K 1)) ]
                  @ send (R byte) 9
                  @ [ If (Op (Ne, R left, K 0), [ Goto "Bytes" ], []) ]
                  @ send (Op (Or, Op (Shl, R chk, K 1), K 1)) 10
                  @ preamble @ [ Goto "Next" ] } ] } ])

let decoder () =
  let tin = pin "track_in" in
  proc "decoder" [ (tin, `In) ] (fun () ->
      let rx_bytes = chan ~to_host:true ~depth:16 "rx_bytes" and rx_packets = chan ~to_host:true "rx_packets" in
      let rb = var "rb" 8 and b = var "b" 1 and rchk = var "rchk" 8 and count = var "count" 3 and ones = var "ones" 4 and k = var "k" 4 in
      let get = Get (tin, b, 1) in
      [ { tr_name = "decode";
          blocks =
            [ { name = "init"; body = [ Config (tin, coder ~start_on:Fall (rate (K 4736) (K 992))); Put (tin, rx_word ~rep:true 1, None) ] };
              { name = "Hunt"; body = [ Set (ones, K 0) ] };
              { name = "Hunt_bit";
                body =
                  [ get;
                    If (R b, [ If (Op (Ltu, R ones, K 10), [ Set (ones, Op (Add, R ones, K 1)) ], []); Goto "Hunt_bit" ], []);
                    If (Op (Ltu, R ones, K 10), [ Goto "Hunt" ], []);
                    Set (rchk, K 0); Set (count, K 0) ] };
              { name = "Byte"; body = [ Set (rb, K 0); Set (k, K 8) ] };
              { name = "Byte_bit"; body = [ get; Set (rb, Op (Or, Op (Shl, R rb, K 1), R b)); Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Byte_bit" ], []) ] };
              { name = "Sep";
                body =
                  [ get; Push (rx_bytes, R rb); Set (rchk, Op (Xor, R rchk, R rb)); Set (count, Op (Add, R count, K 1));
                    If (R b, [ Push (rx_packets, Op (Or, Op (Shl, Op (Eq, R rchk, K 0), K 3), R count)); Goto "Hunt" ], []);
                    If (Op (Eq, R count, K 6), [ Push (rx_packets, R count); Goto "Hunt" ], []);
                    Goto "Byte" ] } ] } ])

let all = [ ("station", station, []); ("decoder", decoder, []) ]

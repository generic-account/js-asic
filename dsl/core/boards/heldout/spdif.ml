(* Held-out set 1: S/PDIF (IEC 60958) consumer, 2 channels
   (docs/studies/heldout-1-src/spdif_tx.ml, spdif_txh.ml, spdif_rx.ml,
   their spec notes) in the core. Host names: spdif_tx FIFO tx_subframes
   (28 bits: block start, C U V, audio 24), pin spdif_out; spdif_txh FIFO
   tx_halves (16 NRZI half slots a word); spdif_rx FIFO rx_subframes (32
   bits: preamble 3, polarity, parity ok, C U V, audio), pin spdif_in.

   A half slot is a cell of 10 cycles (3.0 Mbit/s at 60 MHz: the old
   GAP (rate), 2.3 % slow; the receiver follows any rate near it).
   TX: the biphase-mark code (Linecoder.biphase_mark: every slot a change,
   a 1 one more in its middle), LSB first: the preamble a raw word (8
   cells, each 1 a change: B, M or W, the code bypassed), then the 24 audio
   bits, V U C and the parity bit (even over slots 4..31: Par on chip), 16
   + 12 bits, every item queued behind the last. The subframe's last word
   is [last] (the host may stop after any subframe: no underrun), and so
   ends at its parity bit (a word not [last] runs on to the code's next
   constant cell, the next slot's change: before a raw word, an extra
   cell; Port_spec).
   TXH: the host's NRZI half slots (Linecoder.nrzi: a 0 is a change).
   RX: NRZI half slots (Linecoder.nrzi, a cell a half slot: a hunt needs
   a code of one cell a bit, biphase mark is two), re-timed at each edge
   (resync); the first preamble hunted (its halves 0..3: change, none,
   none, change; data never holds a level 3 halves), its halves 4..7 read
   (B, W, M from their changes), then the stream back to back, 16 halves a
   word: slots 4..11, 12..19, 20..27, then 28..31 with the next preamble
   (its first 4 halves checked: else hunt again). A bit is its slot's
   second half (no change: 0), unpacked in software (Lib_misc.odd_bits).
   The preamble pushed as the old one's (h relative, polarity 1), so the
   host's decode is the same. *)
open Jscore
open Core
open Lib

let half = 10

(* idle high: biphase mark and NRZI are levels' changes, either polarity;
   a line high from reset is the pads' level before the first (no change
   at cycle 0) *)
let line ?hunt ?resync ~code () = coder ~idle:High ~msb:false ?hunt ?resync ~code (rate (K (half / 2)) (K (half - (half / 2))))

(* the preambles as raw cells, first sent at bit 0: 1 a change *)
let pre_b = 0x39 and pre_m = 0xC9 and pre_w = 0x69

let raw_word ?(read = false) ?(drive = true) v n = Word { v; n = K n; drive; read; check = `No; rep = false; last = false; raw = true; alt = false }

let spdif_tx () =
  let out = pin "spdif_out" in
  proc "spdif_tx" [ (out, `Out) ] (fun () ->
      let sub = chan ~to_host:false "tx_subframes" in
      let lo = var "lo" 16 and hi = var "hi" 12 in
      let par = Op (Xor, Par (R lo), Par (Ext (R hi, 0, 11))) in
      (* the subframe's preamble, then its 27 bits and parity *)
      let send pre = [ Put (out, pre, None); Put (out, tx_word (R lo) 16, None); Put (out, tx_word ~last:true (Op (Or, Ext (R hi, 0, 11), Op (Shl, par, K 11))) 12, None) ] in
      let pre v = raw_word (K v) 8 in
      let pop = [ Pop (sub, lo); Pop (sub, hi) ] in
      let a = pop @ [ If (Ext (R hi, 11, 1), send (pre pre_b), send (pre pre_m)) ] in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "init"; body = (Config (out, line ~code:Linecoder.biphase_mark ()) :: a) @ [ Goto "W" ] };
              { name = "A"; body = a };
              { name = "W"; body = pop @ send (pre pre_w) @ [ Goto "A" ] } ] } ])

let spdif_txh () =
  let out = pin "spdif_out" in
  proc "spdif_txh" [ (out, `Out) ] (fun () ->
      let halves = chan ~to_host:false "tx_halves" and x = var "x" 16 in
      [ { tr_name = "transmit";
          blocks = [ { name = "init"; body = [ Config (out, line ~code:Linecoder.nrzi ()) ] }; { name = "Next"; body = [ Pop (halves, x); Put (out, tx_word ~last:true (R x) 16, None); Goto "Next" ] } ] } ])

let spdif_rx () =
  let inp = pin "spdif_in" in
  proc "spdif_rx" [ (inp, `In) ] (fun () ->
      let out = chan ~to_host:true "rx_subframes" in
      let h = var "h" 4 and hn = var "hn" 4 and wp = var "wp" 4 and w = var "w" 16 and d0 = var "d0" 16 and d1 = var "d1" 12 in
      let rd = Put (inp, rx_word 16, None) in
      (* halves 4..7 (half 4 first, a 0 a change) to the old h: their
         changes B 0011, W 0110, M 1100, the run's first: B 1, W 2, M 4 *)
      let c = Op (Xor, R h, K 0xF) in
      let rel = Op (Andn, Ext (c, 0, 3), Op (Shl, c, K 1)) in
      let bits_of = Lib_misc.odd_bits ~inv:true w in
      let ok = Op (Eq, Op (Xor, Par (R d0), Par (R d1)), K 0) in
      [ { tr_name = "receive_audio";
          blocks =
            [ { name = "init"; body = [ Config (inp, line ~hunt:true ~resync:Both ~code:Linecoder.nrzi ()) ] };
              { name = "Sync";
                body =
                  [ Put (inp, Word { v = K 0b0110; n = K 4; drive = false; read = true; check = `No; rep = false; last = false; raw = false; alt = false }, None);
                    (* the hunting word's result: the 4 cells after its match, halves 4..7 *)
                    rd; Get (inp, h, 4) ] };
              (* slots 4..11, 12..19, 20..27, then 28..31 and the next preamble *)
              { name = "Body";
                body =
                  [ rd; Get (inp, w, 16) ] @ bits_of
                  @ [ Set (d0, R w); rd; Get (inp, w, 16) ] @ bits_of
                  @ [ Set (d0, Op (Or, R d0, Op (Shl, R w, K 8))); rd; Get (inp, w, 16) ] @ bits_of
                  @ [ Set (d1, R w); rd; Get (inp, w, 16); Set (wp, Ext (R w, 8, 4)); Set (hn, Ext (R w, 12, 4)) ] @ bits_of
                  @ [ Set (d1, Op (Or, R d1, Op (Shl, Ext (R w, 0, 4), K 8)));
                      (* h (3), polarity 1, parity ok, C U V, audio *)
                      Push (out, R d0); Push (out, Op (Or, Op (Or, Ext (R d1, 0, 11), Op (Shl, ok, K 11)), Op (Or, K (1 lsl 12), Op (Shl, rel, K 13))));
                      Set (h, R hn);
                      (* the next preamble's first halves, else hunt again *)
                      If (Op (Ne, R wp, K 0b0110), [ Abort (`Port inp); Goto "Sync" ], []); Goto "Body" ] } ] } ])

let all = [ ("spdif_tx", spdif_tx, []); ("spdif_txh", spdif_txh, []); ("spdif_rx", spdif_rx, []) ]

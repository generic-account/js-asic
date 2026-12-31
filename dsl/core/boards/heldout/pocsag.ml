(* Held-out set 4: POCSAG (docs/studies/heldout-4-src/pocsag.ml, its spec
   notes) in the core. Host names: params div (17 bits: div, div#1)
   batches (pocsag_tx), div addr (21 bits: addr, addr#1) (pocsag_rx), FIFOs
   tx_cw (21 bits: 2 words) rx_out (24 bits: 2 words), table syn_t, pins
   pg_out pg_in; transactions transmit, decode.

   TX: the bit time is the host's [div] cycles, 512 bit/s (117187) and
   1200 (50000) included: past the port's run-time phase (a Rate from
   registers is up to 4095 cycles: the PCFG's 12-bit count, no run-time
   tick), so each bit is a chain of segments (div = q x 2048 + r, worked
   out once: pieces of 2048 and a last of 2048..4095), exact at any bit
   time from 2048 cycles. The preamble, sync and codewords are
   32-bit shift registers sent MSB first; BCH(31,21) by the core's Crc
   (the barrel's CRC op: 8, 8 and 5 bits), the parity by Par; any number
   of batches (the old form's frame held 2).
   RX: an NRZ read line at div (so div <= 8190 here: Lib.require; the
   standard rates are the run-time phase gap; from 2048: 16 bits give
   the thread its codeword's work): the sync codeword's high
   half as a hunting word, its low half compared, then 16 codewords a
   batch as 16-bit words queued ahead; the syndrome by Crc, single-error
   correction by the table of the 31 single-error syndromes. *)
open Jscore
open Core
open Lib

let sync = 0x7CD215D8
let idle = 0x7A89C197
let gpoly = 0x769
let bch = { width = 10; poly = gpoly land 0x3FF; lsb = false }

(* s := the BCH remainder of the 21 bits [d20_13] [d12_5] [d4_0] (msb form: the top 10 bits) *)
let bch21 s a b c = [ Set (s, K 0); Crc (s, None, bch, a, 8); Crc (s, None, bch, b, 8); Crc (s, None, bch, Op (Shl, c, K 3), 5) ]

let pocsag_tx () =
  let out = pin "pg_out" in
  proc "pocsag_tx" [ (out, `Out) ] (fun () ->
      let div = Lib_async.param32 "div" and batches = param "batches" 8 in
      let tx_cw = chan ~to_host:false ~depth:64 "tx_cw" in
      let q = var "q" 8 and r12 = var "r12" 12 and rr = Lib_async.var32 "rr" and qc = var "qc" 8 and b = var "b" 1 in
      let w = Lib_async.var32 "w" and nb = var "nb" 6 and ph = var "ph" 2 and cnt = var "cnt" 6 and nbat = var "nbat" 8 in
      let lo = var "lo" 16 and hi = var "hi" 5 and s = var "s" 16 and k = Lib_async.clock () in
      let c = Lib_async.code "go" in
      let e = Lib_async.emit c and l = Lib_async.label c in
      let seg b len = If (R b, [ Put (out, Seg { level = `High; len }, None) ], [ Put (out, Seg { level = `Low; len }, None) ]) in
      (* div = q x 2048 + r, r in 2048..4095 (div >= 2048): no piece is
         short (the schedule check holds the next item's put to it) *)
      e ([ Config (out, coder ~idle:Low (rate (K 1) (K 1))); Set (q, K 0) ] @ Lib_async.copy32 rr div);
      l "div";
      e [ If (R rr.hi ==: K 0, [ If (Op (Ltu, R rr.lo, K 4096), [ Goto "div_end" ], []) ], []) ];
      e (Lib_async.sub32e k rr rr (K 2048) @ [ Set (q, R q +: K 1); Goto "div" ]);
      l "div_end";
      e (Set (r12, Ext (R rr.lo, 0, 12)) :: Lib.require ~lo:2048 r12 0);
      (* the preamble: 576 bits 1010.. (18 x 32), ph 0 *)
      e [ Set (cnt, K 18); Set (ph, K 0) ];
      l "pre";
      e (Lib_async.set32 w 0xAAAAAAAA @ [ Goto "send" ]);
      l "batch";
      e (Lib_async.set32 w sync @ [ Set (cnt, K 17); Set (ph, K 1); Goto "send" ]);
      l "cw";
      e ([ Pop (tx_cw, lo); Pop (tx_cw, hi) ] @ bch21 s (Op (Or, R hi <<: 3, R lo >>: 13)) (Ext (R lo, 5, 8)) (Ext (R lo, 0, 5))
        @ [ Set (w.hi, Op (Or, R hi <<: 11, R lo >>: 5)); Set (w.lo, Op (Or, Ext (R lo, 0, 5) <<: 11, R s >>: 5)) (* check << 1 *);
            Set (w.lo, Op (Or, R w.lo, Op (Xor, Par (R w.hi), Par (R w.lo)))); Set (ph, K 2) ]);
      (* 32 bits MSB first, each a segment chain *)
      l "send";
      e [ Set (nb, K 32) ];
      l "bit";
      e ([ Set (b, Ext (R w.hi, 15, 1)) ] @ Lib_async.shl32 w 1 @ [ Set (qc, R q) ]);
      l "piece";
      e [ If (R qc ==: K 0, [ Goto "rest" ], []); seg b (K 2048); Set (qc, R qc -: K 1); Goto "piece" ];
      l "rest";
      e [ seg b (R r12); Set (nb, R nb -: K 1); If (R nb <>: K 0, [ Goto "bit" ], []);
          Set (cnt, R cnt -: K 1);
          If (R ph ==: K 0, [ If (R cnt <>: K 0, [ Goto "pre" ], [ Set (nbat, R batches); Goto "batch" ]) ], []);
          If (R cnt <>: K 0, [ Goto "cw" ], []);
          (* a batch's 16 codewords sent *)
          Set (nbat, R nbat -: K 1); If (R nbat <>: K 0, [ Goto "batch" ], []) ];
      e (Lib_misc.sent out `Low @ [ End None ]);
      [ { tr_name = "transmit"; blocks = Lib_async.blocks c } ])

let single_syndromes =
  let rec rem v = if v < 0x400 then v else (let d = ref 0 in while v lsr (!d + 1) >= 0x400 do incr d done; rem (v lxor (gpoly lsl !d))) in
  Array.init 31 (fun j -> rem (1 lsl j))

let pocsag_rx () =
  let inp = pin "pg_in" in
  proc "pocsag_rx" [ (inp, `In) ] (fun () ->
      let div = Lib_async.param32 "div" and addr = Lib_async.param32 "addr" in
      let rx_out = chan ~to_host:true ~depth:32 "rx_out" in
      let syn_t = table "syn_t" single_syndromes in
      let bt = var "bt" 16 and half = var "half" 16 and hi = var "hi" 16 and lo = var "lo" 16 and s = var "s" 16 and k = var "k" 4 in
      let inmsg = var "inmsg" 1 and st = var "st" 2 and fixed = var "fixed" 1 and j = var "j" 5 and pos = var "pos" 5 and par = var "par" 1 in
      let data_lo = Op (Or, R lo >>: 11, R hi <<: 5) and data_hi = Ext (R hi, 11, 4) in
      let out kind lo16 hi4 = [ Push (rx_out, lo16); Push (rx_out, Op (Or, hi4, Op (Or, K (kind lsl 6), R st <<: 4))) ] in
      let end_msg = If (R inmsg, Set (inmsg, K 0) :: out 3 (K 0) (K 0), []) in
      let rx w = Put (inp, rx_word w, None) in
      let hunt = Word { v = K (sync lsr 16); n = K 16; drive = false; read = true; check = `No; rep = false; last = false; raw = false; alt = false } in
      [ { tr_name = "decode";
          blocks =
            [ { name = "go";
                body = Lib.require ~lo:2048 ~hi:8190 div.lo 0 @ [ If (R div.hi <>: K 0, [ End (Some 0) ], []); Set (bt, R div.lo); Set (half, R bt >>: 1);
                       Config (inp, coder ~msb:true ~hunt:true (Lib_async.half_rate bt half)) ] };
              (* the words are queued one ahead of their Gets (two in the port), so
                 the read grid runs on. The hunting word matches the sync's high
                 half; its result is the 16 reads after the match (tport hs): the
                 low half *)
              { name = "Hunt"; body = [ end_msg; Abort (`Port inp); Put (inp, hunt, None); rx 16; Get (inp, lo, 16); If (R lo <>: K (sync land 0xFFFF), [ Goto "Hunt" ], []); rx 16; Set (k, K 0) ] };
              { name = "Word";
                body =
                  [ (* the next codeword's words, or the sync's (after a batch's 16th) *)
                    Get (inp, hi, 16); rx 16; Get (inp, lo, 16); rx 16 ]
                  @ bch21 s (R hi >>: 8) (Ext (R hi, 0, 8)) (R lo >>: 11)
                  @ [ Set (s, Op (Xor, R s >>: 6, Ext (R lo, 1, 10))); Set (par, Op (Xor, Par (R hi), Par (R lo))); Set (st, K 0);
                      If (R s <>: K 0,
                          [ Set (fixed, K 0); Set (j, K 0) ], [ If (R par, [ Set (st, K 1) ], []); Goto "Use" ]) ] };
              { name = "Fix";
                body =
                  [ If (R s ==: Idx (syn_t, R j), [ Set (pos, R j); Set (fixed, K 1) ], []); Set (j, R j +: K 1); If (R j <>: K 31, [ Goto "Fix" ], []);
                    (* the error at codeword bit pos + 1 *)
                    If (R fixed, [ If (Op (Ltu, R pos, K 15), [ Set (lo, Op (Xor, R lo, Op (Shl, K 2, R pos))) ], [ Set (hi, Op (Xor, R hi, Op (Shl, K 1, Op (Sub, R pos, K 15)))) ]) ], []);
                    (* a single error flips the parity too *)
                    If (Op (And, R fixed, R par), [ Set (st, K 1) ], [ Set (st, K 2) ]) ] };
              { name = "Use";
                body =
                  [ If (R st ==: K 2, [ If (R inmsg, out 2 data_lo data_hi, []); Goto "Next" ], []);
                    If (Op (And, R hi ==: K (idle lsr 16), R lo ==: K (idle land 0xFFFF)), [ end_msg; Goto "Next" ], []);
                    If (Ext (R hi, 15, 1), [ If (R inmsg, out 2 data_lo data_hi, []); Goto "Next" ], []);
                    end_msg;
                    Set (fixed, Op (Eq, Op (Or, Ext (R hi, 0, 15) <<: 1, R lo >>: 15), Op (Or, R addr.lo >>: 5, R addr.hi <<: 11)));
                    Set (fixed, Op (And, R fixed, Op (Eq, Ext (R lo, 13, 2), Ext (R addr.lo, 3, 2))));
                    If (Op (And, R fixed, Op (Eq, Ext (R k, 1, 3), Ext (R addr.lo, 0, 3))), [ Set (inmsg, K 1) ] @ out 1 data_lo data_hi, []) ] };
              { name = "Next"; body = [ Set (k, R k +: K 1); If (R k <>: K 0, [ Goto "Word" ], []) ] };
              (* the sync codeword (its words already queued) *)
              { name = "Sync";
                body = [ Get (inp, hi, 16); rx 16; Get (inp, lo, 16); rx 16;
                         If (Op (Or, R hi <>: K (sync lsr 16), R lo <>: K (sync land 0xFFFF)), [ Goto "Hunt" ], []); Goto "Word" ] } ] } ])

let all = [ ("pocsag_tx", pocsag_tx, []); ("pocsag_rx", pocsag_rx, []) ]

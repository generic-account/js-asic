(* Held-out set 2: RC-5 (RC-5X) infrared, transmitter and receiver
   (docs/studies/heldout-2-src/rc5.ml, its spec notes) in the core. Host
   names: tx FIFO tx_cmd (20 bits: 2 words, low first; repeats(8)
   addr(5) cmd(7)), pin ir_out, transaction send_rc5; rx FIFO rx_codes
   (status(2) toggle addr(5) cmd(7)), pin ir_in, transaction receive_rc5.

   Transmitter: the 36 kHz carrier as bits (no carrier in the core: a
   burst is not a level), as the old board: an NRZ line of 556-cycle
   bits, a carrier period 1 0 0 (1668 cycles), a half-bit 32 periods
   (53376 cycles: 15-bit words of 5 periods); a space is 96 zero bits. The
   frame period (4096 carrier periods, 6832128 cycles start to start) is
   the line's: zero words fill it behind the frame (exact, no timer).

   Receiver: the demodulator's line as raw cells (the coder bypassed),
   one a half-bit (53376 cycles: Rate 26688 + 26688, the tick's multiple
   of 16), re-timed at each fall (a burst's start: the demodulator
   stretches only the burst's end), from the frame's first fall (S1's
   middle): 27 cells in two words, each bit its first half (a Manchester
   word cannot start at a bit's middle; a raw cell before it leaves the
   coder fresh, out of step). *)
open Jscore
open Core
open Lib

let rc5_tx () =
  let ir_out = pin "ir_out" in
  proc "rc5_tx" [ (ir_out, `Out) ] (fun () ->
      let lo = var "lo" 16 and hi = var "hi" 4 and dd = var "dd" 14 and d = var "d" 14 and reps = var "reps" 8 and toggle = var "toggle" 1 and n = var "n" 4 and k = var "k" 11 in
      let tx_cmd = chan ~to_host:false "tx_cmd" in
      let w ?(last = false) v nb = Put (ir_out, tx_word ~last (K v) nb, None) in
      let burst = List.init 6 (fun _ -> w 0b100100100100100 15) @ [ w 0b100100 6 ] in
      let space = List.init 6 (fun _ -> w 0 16) in
      [ { tr_name = "send_rc5";
          blocks =
            [ { name = "start"; body = [ Config (ir_out, coder ~idle:Low ~msb:true (rate (K 278) (K 278))) ] };
              { name = "Tx_next";
                body =
                  [ Pop (tx_cmd, lo); Pop (tx_cmd, hi); Set (toggle, Op (Xor, R toggle, K 1)); Set (reps, Op (Or, Ext (R lo, 12, 4), Op (Shl, R hi, K 4)));
                    (* S1 = 1, S2 = ~cmd6, T, addr(5), cmd(5..0) *)
                    Set (dd, Op (Or, Op (Or, K 0x2000, Op (Shl, Op (Xor, Ext (R lo, 6, 1), K 1), K 12)), Op (Or, Op (Shl, R toggle, K 11), Op (Or, Op (Shl, Ext (R lo, 7, 5), K 6), Ext (R lo, 0, 6))))) ] };
              { name = "Tx_send"; body = [ Set (d, R dd); Set (n, K 14) ] };
              (* a 1: space then burst; a 0: burst then space *)
              { name = "Tx_bit"; body = [ If (Ext (R d, 13, 1), space @ burst, burst @ space); Set (d, Op (Shl, R d, K 1)); Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Tx_bit" ], []) ] };
              (* the period's rest: 5337600 cycles = 600 zero words *)
              { name = "Tx_fill"; body = [ Set (k, K 599) ] };
              { name = "Tx_fill_w"; body = [ w 0 16; Set (k, Op (Sub, R k, K 1)); If (Op (Ne, R k, K 0), [ Goto "Tx_fill_w" ], []); w ~last:true 0 16 ] };
              { name = "Tx_wait"; body = [ If (Op (Eq, R reps, K 0), [ Goto "Tx_next" ], []); Set (reps, Op (Sub, R reps, K 1)); Goto "Tx_send" ] } ] } ])

(* [pick w l]: the bits of w at the positions l, the first the most significant *)
let pick w l = let n = List.length l in List.fold_left (fun acc (i, k) -> let b = Ext (R w, k, 1) in let b = if n - 1 - i = 0 then b else Op (Shl, b, K (n - 1 - i)) in match acc with None -> Some b | Some a -> Some (Op (Or, a, b))) None (List.mapi (fun i k -> (i, k)) l) |> Option.get

let rc5_rx () =
  let ir_in = pin "ir_in" in
  proc "rc5_rx" [ (ir_in, `In) ] (fun () ->
      let rx_codes = chan ~to_host:true "rx_codes" in
      let w1 = var "w1" 14 and w2 = var "w2" 13 and t = var "t" 1 and last_t = var "last_t" 1 and has_last = flag "has_last" in
      let high = is_high ir_in in
      let idle = stable_for high 150_000 (* 2.5 ms *) in
      (* the line high 100 ms with a code kept: forget it (the old machine's ~on) *)
      let quiet = entry (Sentry high.k) ~mode:(Held (6_000_000 - 1)) (fun a _ _ _ -> a) in
      let forget = entry ~b:(Sflag has_last) (Sentry quiet.k) (fun a _ b _ -> a && b) in
      (* each read word hunts its own start edge (after the last read before
         it): w2 starts at A0's middle, an edge of either way; the idle
         line is high, so w1 still starts at S1's fall *)
      let rc5 = coder ~msb:true ~start_on:Both ~resync:Both (rate (K 26688) (K 26688)) in
      let raw n = Word { v = K 0; n = K n; drive = false; read = true; check = `No; rep = false; last = n = 13; raw = true; alt = false } in
      (* cells c0 .. c26 from S1's middle (c_j: w1 bit 13 - j, then w2 bit
         12 - (j - 14)); an RC-5 bit is its first half's level (1 = high):
         S2 c1, T c3, A4..A0 c5..c13, C5..C0 c15..c25 *)
      let s2 = Ext (R w1, 12, 1) in
      let code st =
        Push (rx_codes, Op (Or, Op (Or, K (st lsl 13), Op (Shl, R t, K 12)), Op (Or, Op (Shl, pick w1 [ 8; 6; 4; 2; 0 ], K 7), Op (Or, Op (Shl, Op (Xor, s2, K 1), K 6), pick w2 [ 11; 9; 7; 5; 3; 1 ])))) in
      [ { tr_name = "receive_rc5";
          blocks =
            [ { name = "start"; body = [ Config (ir_in, rc5) ] };
              { name = "Rx_idle"; body = [ Abort (`Port ir_in); On [ (Level forget, "Rx_forget") ]; Wait ([ (Level idle, None) ], None) ] };
              { name = "Rx_frame";
                body =
                  [ Put (ir_in, raw 14, None); Put (ir_in, raw 13, None); Get (ir_in, w1, 14); Get (ir_in, w2, 13);
                    (* S1's second half low: S1 = 1 *)
                    If (Ext (R w1, 13, 1), [ Goto "Rx_err" ], []);
                    Set (t, Ext (R w1, 10, 1));
                    If (Op (And, R has_last, Op (Eq, R last_t, R t)), [ code 1 ], [ code 0 ]);
                    Set (last_t, R t); Set (has_last, K 1); Goto "Rx_idle" ] };
              { name = "Rx_err"; body = [ Set (has_last, K 0); Push (rx_codes, K (2 lsl 13)); Goto "Rx_idle" ] };
              { name = "Rx_forget"; body = [ Set (has_last, K 0); Goto "Rx_idle" ] } ] } ])

let all = [ ("rc5_tx", rc5_tx, []); ("rc5_rx", rc5_rx, []) ]

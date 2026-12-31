(* Held-out set 1: ARINC 429 at 100 kbit/s (docs/studies/heldout-1-src/
   arinc429.ml, its spec notes) in the core. Host names: tx FIFO tx_words
   (31 bits: 2 words, low first), pins a b; rx FIFOs rx_words (32 bits)
   rx_errors, pins rx_a rx_b.

   TX: two ports in lockstep, each under the arinc code (Linecoder.arinc:
   a 1 is high for the first half of the bit, then low; a 0 low): a on
   the word, b on its complement, both put At the same cycle, so their
   cells (300 cycles: half a bit) stay aligned. A word is two 16-bit words
   in wire order: the label reversed (Rev), bits 9..31, the odd parity
   (Par); the next word starts 36 bit times after this one (the NULL gap
   of 4 bit times after bit 32), or as soon as the host gives it.
   (The coder's pin pair, the arinc code's aux on a second pin, is not
   reachable from the core: tport routes the aux to ck_o, which the core
   names only as a Clock_out's clock, and with Clock_out the RTL drives
   the clock wave there, Port_spec the aux: heldout-5-src/set1.md.)
   RX: as the old one, a software bit loop: the first rise of a or b (one
   entry), a read high (Pin), one-hot checked; a bit that does not come
   within 1.5 bit times ends the word. *)
open Jscore
open Core
open Lib

let half = 300 and bit_time = 600

let arinc_tx () =
  let a = pin "a" and b = pin "b" in
  proc "arinc_tx" [ (a, `Out); (b, `Out) ] (fun () ->
      let tx = chan ~to_host:false "tx_words" in
      let lo = var "lo" 16 and hi = var "hi" 16 and tp = var "tp" 16 and s = var "s" 16 in
      let line = coder ~idle:Low ~code:Linecoder.arinc (rate (K (half / 2)) (K (half - (half / 2)))) in
      (* wire word 0: the label MSB first, ARINC bits 9..16; word 1: bits 17..31, parity *)
      let w0 = Op (Or, Rev (Ext (R lo, 0, 8), 8), Op (And, R lo, K 0xFF00)) in
      let par = Op (Xor, Op (Xor, Par (R lo), Par (Ext (R hi, 0, 15))), K 1) in
      let w1 = Op (Or, Ext (R hi, 0, 15), Op (Shl, par, K 15)) in
      let period = 36 * bit_time and margin = 256 in
      let both ?(last = false) ?at v = [ Put (a, tx_word ~last v 16, at); Put (b, tx_word ~last (Op (Xor, v, K 0xFFFF)) 16, at) ] in
      [ { tr_name = "transmit";
          blocks =
            [ { name = "t:init"; body = [ Config (a, line); Config (b, line); Stamp tp; Set (tp, Op (Sub, R tp, K (2 * period))) ] };
              { name = "t:loop";
                body =
                  [ Pop (tx, lo); Pop (tx, hi); Stamp s; Set (hi, w1); Set (lo, w0); Set (tp, Op (Add, R tp, K period));
                    (* the word's start: a period after the last one's (more than
                       [margin] ahead: waited for), or now *)
                    If (Op (Ltu, Op (Sub, Op (Sub, R tp, R s), K (margin + 1)), K (0x8000 - margin - 1)),
                      [ Set (tp, Op (Sub, R tp, K margin)); Wait ([], Some (At_t tp, None)); Set (tp, Op (Add, R tp, K margin)) ],
                      [ Set (tp, Op (Add, R s, K margin)) ]);
                    (* both ports are idle by now (the last word ended a gap ago):
                       the aborts say so to the schedule check *)
                    Abort (`Port a); Abort (`Port b) ]
                  @ both ~at:tp (R lo) @ both ~last:true (R hi) @ [ Goto "t:loop" ] } ] } ])

let arinc_rx () =
  let ra = pin "rx_a" and rb = pin "rx_b" in
  proc "arinc_rx" [ (ra, `In); (rb, `In) ] (fun () ->
      let words = chan ~to_host:true "rx_words" and errs = chan ~to_host:true "rx_errors" in
      let lo = var "lo" 16 and hi = var "hi" 16 and k = var "k" 6 and x = var "x" 1 in
      let null_gap = Lib_async.stable_long ~b:(Spin rb) ~f:(fun a _ b _ -> (not a) && not b) (Spin ra) 1200 in
      let pulse = entry ~b:(Spin rb) (Spin ra) (fun a a' b b' -> (a && not a') || (b && not b')) in
      let host_lo = Op (Or, Rev (Ext (R lo, 0, 8), 8), Op (And, R lo, K 0xFF00)) in
      let ok = Op (Xor, Par (R lo), Par (R hi)) in
      [ { tr_name = "receive_words";
          blocks =
            [ { name = "Gap"; body = [ Lib_misc.after_reset; Wait ([ (Level null_gap, None) ], None) ] };
              { name = "First"; body = wait_edge pulse @ [ Set (k, K 0); Set (lo, K 0); Set (hi, K 0) ] };
              { name = "Bit";
                body =
                  [ If (Op (Eq, Pin ra, Pin rb), [ Push (errs, K 1); Goto "Gap" ], []);
                    Set (x, Pin ra);
                    If (Op (Ltu, R k, K 16), [ Set (lo, Op (Or, R lo, Op (Shl, R x, R k))) ], [ Set (hi, Op (Or, R hi, Op (Shl, R x, Op (Sub, R k, K 16)))) ]);
                    Set (k, Op (Add, R k, K 1));
                    If (Op (Eq, R k, K 32), [ Goto "Done" ], []);
                    Abort (`Cond pulse);
                    Wait ([ (Fired pulse, Some "Bit") ], within 900 "Short") ] };
              { name = "Short"; body = [ Push (errs, K 2); Goto "Gap" ] };
              { name = "Done"; body = [ Push (words, host_lo); Push (words, Op (Or, Ext (R hi, 0, 15), Op (Shl, ok, K 15))); Goto "Gap" ] } ] } ])

let all = [ ("arinc_tx", arinc_tx, []); ("arinc_rx", arinc_rx, []) ]

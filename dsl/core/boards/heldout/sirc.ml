(* Held-out set 4: Sony SIRC with its 40 kHz carrier (docs/studies/heldout-4-src/sirc.ml,
   its spec notes) in the core. Host names: params code (20 bits: code,
   code#1) kind frames, FIFOs codes (24 bits: 2 words) bad, pins ir_led
   ir_in; transactions transmit (sirc_tx), receive_codes (sirc_rx).

   TX: an NRZ line of 500-cycle cells; the carrier is 1 0 0 a period
   (40.000 kHz, 1/3 duty), a burst of k T 24k periods as 15-bit words of 5
   periods (and the rest); a space T a low segment (36000 cycles, exact).
   The 45 ms period (start to start) is exact: each frame is padded with
   dark units to 75 T, and the next header is queued behind them (the
   old form's workaround, which is the core's plain queue rule: no anchor
   needed).
   RX: behind the receiver module (low while a burst lasts): each burst
   measured by deadline Waits on the pin's level (over 1.8 ms a header,
   over 900 us a 1), no burst within 1.5 ms of a burst's end the frame's
   end; 12 / 15 / 20 bits told apart by count. *)
open Jscore
open Core
open Lib

let t_unit = 36_000
let carrier = 0x1249 (* 1 0 0 x 5, the first cell at bit 0 *)

let sirc_tx () =
  let led = pin "ir_led" in
  proc "sirc_tx" [ (led, `Out) ] (fun () ->
      let code = Lib_async.param32 "code" and kind = param "kind" 2 and frames = param "frames" 4 in
      let dlo = var "dlo" 16 and dhi = var "dhi" 4 and n = var "n" 5 and nb = var "nb" 5 and left = var "left" 4 in
      let p = var "p" 7 and u = var "u" 7 in
      let c = Lib_async.code "go" in
      let e = Lib_async.emit c and l = Lib_async.label c in
      (* a burst of [periods] (to [p]); then the block after it *)
      let burst periods =
        let top = Lib_async.gensym "burst" and fin = Lib_async.gensym "burst_end" in
        e [ Set (p, K periods) ];
        l top;
        e [ If (R p <: K 5, [ Goto fin ], []); Put (led, tx_word (K carrier) 15, None); Set (p, R p -: K 5); Goto top ];
        l fin;
        e [ If (R p <>: K 0, [ Put (led, Word { v = K carrier; n = Op (Add, R p <<: 1, R p); drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false }, None) ], []) ]
      in
      let space = Put (led, Seg { level = `Low; len = K t_unit }, None) in
      e [ Config (led, coder ~idle:Low (rate (K 250) (K 250))); Set (left, R frames);
          If (R kind ==: K 0, [ Set (nb, K 12) ], [ If (R kind ==: K 1, [ Set (nb, K 15) ], [ Set (nb, K 20) ]) ]) ];
      l "frame";
      e [ Set (dlo, R code.lo); Set (dhi, R code.hi); Set (n, K 0); Set (u, K 5) ];
      burst (4 * 24);
      e [ space ];
      l "bit";
      burst 24;
      e [ If (Ext (R dlo, 0, 1), [ Set (u, R u +: K 3) ], [ Set (u, R u +: K 2); Goto "bit_sp" ]) ];
      burst 24;
      l "bit_sp";
      e [ space; Set (dlo, Op (Or, R dlo >>: 1, Ext (R dhi, 0, 1) <<: 15)); Set (dhi, R dhi >>: 1); Set (n, R n +: K 1); If (R n <>: R nb, [ Goto "bit" ], []);
          Set (left, R left -: K 1); If (R left ==: K 0, [ Goto "done" ], []) ];
      (* dark units to 75 T: the next header, queued behind them, starts
         45 ms after this one's (the queue keeps the grid exact) *)
      l "pad";
      e [ If (R u ==: K 75, [ Goto "frame" ], []); space; Set (u, R u +: K 1); Goto "pad" ];
      l "done";
      e (Lib_misc.sent led `Low @ [ End None ]);
      [ { tr_name = "transmit"; blocks = Lib_async.blocks c } ])

let header_min = 108_000
let one_min = 54_000

let sirc_rx () =
  let ir = pin "ir_in" in
  proc "sirc_rx" [ (ir, `In) ] (fun () ->
      let codes = chan ~to_host:true ~depth:16 "codes" and bad = chan ~to_host:true ~depth:4 "bad" in
      let rlo = var "rlo" 16 and rhi = var "rhi" 4 and rn = var "rn" 5 in
      let low = is_low ir and high = is_high ir in
      let wait_high_within d l = Wait ([ (Level high, None) ], Some (Within d, Some l)) in
      let shift b = [ Set (rlo, Op (Or, R rlo >>: 1, Ext (R rhi, 0, 1) <<: 15)); Set (rhi, Op (Or, R rhi >>: 1, K (b lsl 3))); Set (rn, R rn +: K 1) ] in
      let push2 lo hi = [ Push (codes, lo); Push (codes, hi) ] in
      [ { tr_name = "receive_codes";
          blocks =
            [ { name = "idle"; body = [ Lib_misc.after_reset ] };
              { name = "Idle"; body = [ Wait ([ (Level low, None) ], None); wait_high_within header_min "hdr"; Goto "Idle" ] };
              (* a burst over 1.8 ms: a header; the frame starts at its end *)
              { name = "hdr"; body = [ Wait ([ (Level high, None) ], None); Set (rlo, K 0); Set (rhi, K 0); Set (rn, K 0) ] };
              { name = "Space"; body = [ Wait ([ (Level low, None) ], Some (Within 90_000, Some "End")); wait_high_within one_min "long" ] @ shift 0 @ [ Goto "Space" ] };
              { name = "long"; body = [ wait_high_within (header_min - one_min) "hdr" ] @ shift 1 @ [ Goto "Space" ] };
              { name = "End";
                body =
                  [ If (R rn ==: K 12, push2 (Op (Or, R rhi <<: 8, R rlo >>: 8)) (K 0) @ [ Goto "Idle" ], []);
                    If (R rn ==: K 15, push2 (Op (Or, R rhi <<: 11, R rlo >>: 5)) (K 0x40) @ [ Goto "Idle" ], []);
                    If (R rn ==: K 20, push2 (R rlo) (Op (Or, R rhi, K 0x80)) @ [ Goto "Idle" ], []);
                    Push (bad, R rn); Goto "Idle" ] } ] } ])

let all = [ ("sirc_tx", sirc_tx, []); ("sirc_rx", sirc_rx, []) ]

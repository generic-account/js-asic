(* Held-out set 4: the X10 powerline transmitter (docs/studies/heldout-4-src/x10.ml,
   the direct form: its spec notes) in the core. Host names: FIFO cmds (9
   bits: house letter 8..5, key code 4..0, D1 the MSB), param three_phase,
   table house, pins zc tx; transaction xmit.

   The zero crossings are exact: zc is a port in Edges timing (either
   edge), each crossing's cycle a result (Lib_misc.next_edge). A burst is
   1 ms of 120 kHz: an NRZ line of 250-cycle cells, 15 words 0 1 0 1 ..,
   its first word put At the crossing + 64 cycles (TW523: within 200 us).
   For 3 phase the bursts at +166 667 and +333 333 cycles are At-timed
   from the crossing by deadline chains (Lib_misc.until_long): the old
   form's anchors stopped at 32 704 cycles (x10_wa: a chain of holds). *)
open Jscore
open Core
open Lib

let house_t = [| 0b0110; 0b1110; 0b0010; 0b1010; 0b0001; 0b1001; 0b0101; 0b1101; 0b0111; 0b1111; 0b0011; 0b1011; 0b0000; 0b1000; 0b0100; 0b1100 |]
let lead = 64

let x10_tx () =
  let zc = pin "zc" and tx = pin "tx" in
  proc "x10_tx" [ (zc, `In); (tx, `Out) ] (fun () ->
      let cmds = chan ~to_host:false "cmds" and three_phase = param "three_phase" 1 in
      let house = table "house" house_t in
      let c = var "c" 9 and code = var "code" 9 and pat = Lib_async.var32 "pat" and k = var "k" 5 and rep = var "rep" 1 and gapn = var "gapn" 3 in
      let t = var "t" 16 and t2 = var "t2" 16 and w = var "w" 4 and kk = var "kk" 8 in
      let cd = Lib_async.code "go" in
      let e = Lib_async.emit cd and l = Lib_async.label cd in
      (* 1110, then each code bit (D1 first) and its complement: 22 bits, the first at bit 21 *)
      let pattern =
        [ Set (pat.lo, K 0b1110); Set (pat.hi, K 0) ]
        @ List.concat_map (fun i -> Lib_async.shl32 pat 2 @ [ Set (pat.lo, Op (Or, R pat.lo, Op (Or, Ext (R code, i, 1) <<: 1, Op (Xor, Ext (R code, i, 1), K 1)))) ]) [ 8; 7; 6; 5; 4; 3; 2; 1; 0 ]
      in
      (* a burst whose first word starts exactly at [at] *)
      let burst at =
        let top = Lib_async.gensym "burst" in
        e [ Put (tx, tx_word (K 0xAAAA) 16, Some at); Set (w, K 14) ];
        l top;
        e [ Put (tx, tx_word (K 0xAAAA) 16, None); Set (w, R w -: K 1); If (R w <>: K 0, [ Goto top ], []) ]
      in
      let until pre n =
        let start, blocks = Lib_misc.until_long ~pre ~t:t2 ~k:kk n in
        e start;
        List.iter (fun (b : block) -> l b.name; e b.body) blocks
      in
      (* an edge port reports the pin's first level after load as an edge
         (Core_interp: a result at cycle ~2): dropped *)
      e [ Config (tx, coder ~idle:Low (rate (K 125) (K 125))); Config (zc, Lib_misc.edges Both); delay 16; Abort (`Port zc) ];
      l "Next";
      e ([ Pop (cmds, c); Set (code, Op (Or, Idx (house, Ext (R c, 5, 4)) <<: 5, Ext (R c, 0, 5))) ] @ pattern @ [ Set (k, K 22); Set (rep, K 0) ]);
      l "Half";
      e (Lib_misc.next_edge zc t @ [ If (Ext (R pat.hi, 5, 1), [], [ Goto "Half_next" ]); Set (t, R t +: K lead) ]);
      burst t;
      e [ If (R three_phase, [ Set (t2, R t -: K lead) ], [ Goto "Half_next" ]) ];
      until "ph2" (166_667 - lead);
      e [ Set (t2, R t2 +: K lead) ];
      burst t2;
      until "ph3" (166_666 - lead);
      e [ Set (t2, R t2 +: K lead) ];
      burst t2;
      l "Half_next";
      e (Lib_async.shl32 pat 1 @ [ Set (k, R k -: K 1); If (R k <>: K 0, [ Goto "Half" ], []);
          (* the second copy, back to back *)
          If (R rep ==: K 0, (Set (rep, K 1) :: Set (k, K 22) :: pattern) @ [ Goto "Half" ], []);
          Set (gapn, K 6) ]);
      (* 3 cycles of the line = 6 crossings without a burst *)
      l "Gap";
      e (Lib_misc.next_edge zc t @ [ Set (gapn, R gapn -: K 1); If (R gapn <>: K 0, [ Goto "Gap" ], [ Goto "Next" ]) ]);
      [ { tr_name = "xmit"; blocks = Lib_async.blocks cd } ])

let all = [ ("x10_tx", x10_tx, []) ]

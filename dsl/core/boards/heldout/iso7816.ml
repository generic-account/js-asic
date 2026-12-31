(* Held-out set 4: the ISO 7816-3 T=0 reader (docs/studies/heldout-4-src/iso7816.ml,
   its spec notes and its machine) in the core. Host names: FIFOs ctl hdr
   tx_data (from the host), atr resp sw (to it), pins io (open drain) rst
   vcc (reader), clk (card_clock); transactions session, run_clock;
   errors No_atr Bad_ts Timeout Parity Bad_tck Bad_proc (0..5).

   CLK: a repeating word 1010.. on 8-cycle cells (it never stretches).
   The reader: one port on I/O, an od line of etu-cells (5952 cycles),
   re-configured per direction (the coder's bit order is the convention:
   MSB first for the inverse one):
   - receive: 10 cells (start, data, parity) read at their middles from
     the start fall (start_on); the parity is known at 9.5 etu, so a bad
     one's error signal is queued behind the word on its own grid: released
     to 10.5 etu, low to 12 etu (7.3: from 10.5 +- 0.2 etu, 1 to 2 etu);
   - send: 11 cells (stop included) read back at each cell's end: the stop
     cell's read, 16 cycles before 11 etu (a phase past 4095 is a multiple
     of 16), sees the card's error signal (7.3:
     read at 11 +- 0.2 etu); the repeat 2 etu after the signal ends;
   - guard times as delays from those reads (16 etu after the card's
     character, 12 + N after ours; N etu a loop of etu delays);
   - the answer window (40 000 clocks from RST's rise) and WT (9600 etu,
     which the old chip form could not bound: past its stable's reach)
     counted in software: 10 waits of 4000 clocks, 960 of 10 etu (a Wait's
     deadline for the port's result; a Within of 57 M cycles as one
     deadline made corec run for over 10 minutes: set4.md). *)
open Jscore
open Core
open Lib

let etu = 5952
let clk_div = 16
let no_atr = 0 and bad_ts = 1 and timeout = 2 and parity = 3 and bad_tck = 4 and bad_proc = 5

let card_clock () =
  let clk = pin "clk" in
  proc "card_clock" [ (clk, `Out) ] (fun () ->
      [ { tr_name = "run_clock";
          blocks =
            [ { name = "go"; body = [ Config (clk, coder ~idle:Low (rate (K 4) (K 4))); Put (clk, Word { v = K 0xAAAA; n = K 16; drive = true; read = false; check = `No; rep = true; last = false; raw = false; alt = false }, None) ] };
              { name = "run"; body = [ delay 30_000; Goto "run" ] } ] } ])

let reader () =
  let io = pin "io" and rst = pin "rst" and vcc = pin "vcc" in
  proc "reader" [ (rst, `Out); (vcc, `Out); (io, `Od) ] (fun () ->
      let ctl = chan ~to_host:false ~depth:4 "ctl" and hdr = chan ~to_host:false ~depth:16 "hdr" and tx_data = chan ~to_host:false ~depth:32 "tx_data" in
      let atr = chan ~to_host:true ~depth:32 "atr" and resp = chan ~to_host:true ~depth:32 "resp" and sw = chan ~to_host:true ~depth:8 "sw" in
      let inv = var "inv" 1 and rb = var "rb" 8 and tb = var "tb" 8 and pok = var "pok" 1 and w = var "w" 11 in
      let y = var "y" 4 and k = var "k" 4 and tck = var "tck" 1 and x = var "x" 8 and ph = var "ph" 4 and lvl = var "lvl" 3 in
      let nx = var "nx" 8 and ng = var "ng" 8 and g = var "g" 8 and tries = var "tries" 3 and card_last = var "card_last" 1 in
      let dir = var "dir" 1 and hc = var "hc" 3 and ins = var "ins" 8 and rem = var "rem" 9 and one = var "one" 1 and tp = var "tp" 1 and wt = var "wt" 10 in
      let high = is_high io in
      let rx ~msb = Lib_od.od_coder ~msb ~start_on:Fall (rate (K (etu / 2)) (K (etu - (etu / 2)))) in
      let tx ~msb = Lib_od.od_coder ~msb (rate (K (etu - 16)) (K 16)) in
      let set_ph n = Set (ph, K n) in
      let fail e = [ End (Some e) ] in
      let c = Lib_async.code "go" in
      let e = Lib_async.emit c and l = Lib_async.label c in
      (* the extra guard time: N etu *)
      let guard () = let top = Lib_async.gensym "g" and fin = Lib_async.gensym "g_end" in e [ Set (g, R ng) ]; l top; e [ If (R g ==: K 0, [ Goto fin ], []); delay etu; Set (g, R g -: K 1); Goto top ]; l fin in
      e [ Config (rst, Lib_clocked.seg_pin ~idle:Low ()); Config (vcc, Lib_clocked.seg_pin ~idle:Low ()); Config (io, rx ~msb:false);
          Lib_clocked.set_level vcc `High; delay 6000 (* VCC up; the host starts CLK *); delay (512 * clk_div) (* RST low 512 clocks *);
          Lib_clocked.set_level rst `High; delay 1;
          (* TS, by the direct rules, within 40 000 clocks of RST's rise *)
          Put (io, rx_word 10, None); Set (wt, K 10) ];
      l "Ts_w";
      e [ Wait ([ (Result io, Some "Ts") ], Some (Within (4_000 * clk_div), None)); Set (wt, R wt -: K 1); If (R wt ==: K 0, [ Goto "no_atr" ], []); Goto "Ts_w" ];
      l "Ts";
      e [ Get (io, w, 10);
          Set (rb, Ext (R w, 1, 8));
          If (R rb ==: K 0x3B, [], [ If (R rb ==: K 0x03, [ Set (inv, K 1) ], fail bad_ts) ]);
          If (R inv, [ Push (atr, K 0x3F) ], [ Push (atr, K 0x3B) ]);
          set_ph 1; Set (lvl, K 1); Set (card_last, K 1); Set (x, K 0); Set (ng, K 0) ];
      l "Rx";
      e [ If (R inv, [ Config (io, rx ~msb:true) ], [ Config (io, rx ~msb:false) ]);
          Put (io, rx_word 10, None); Set (wt, K 960) ];
      (* WT: 960 waits of 10 etu *)
      l "Rx_w";
      e [ Wait ([ (Result io, Some "Rx_got") ], Some (Within (10 * etu), None)); Set (wt, R wt -: K 1); If (R wt ==: K 0, [ Goto "timeout" ], []); Goto "Rx_w" ];
      l "Rx_got";
      e [ Get (io, w, 10);
          (* direct: start at bit 0, data 1..8, even parity at 9; inverse (MSB
             first, read by the direct rules: the complement, odd parity):
             start at bit 9, data 8..1, parity at 0 *)
          If (R inv,
              [ Set (rb, Op (Xor, Ext (R w, 1, 8), K 0xFF)); Set (pok, Par (Ext (R w, 0, 9))) ],
              [ Set (rb, Ext (R w, 1, 8)); Set (pok, Op (Xor, Par (Ext (R w, 1, 9)), K 1)) ]);
          If (R pok ==: K 0,
              [ (* the error signal, on the word's grid: released to 10.5 etu, low to 12 *)
                Put (io, Seg { level = `Released; len = K (etu / 2) }, None); Put (io, Seg { level = `Low; len = K (3 * etu / 2) }, None) ]
              @ Lib_misc.sent io `Released
              @ [ Set (tries, R tries +: K 1); If (R tries ==: K 4, fail parity, []); Goto "Rx" ],
              []);
          Set (tries, K 0); Set (card_last, K 1) ];
      l "Got";
      e [ If (R ph <: K 8, [ Set (x, Op (Xor, R x, R rb)); Push (atr, R rb) ], []);
          If (R ph ==: K 1, [ Set (y, Ext (R rb, 4, 4)); Set (k, Ext (R rb, 0, 4)); Goto "Next" ], []);
          If (R ph ==: K 4, [ If (R lvl ==: K 1, [ Set (nx, R rb) ], []); Goto "Next" ], []);
          If (R ph ==: K 5, [ Set (y, Ext (R rb, 4, 4)); If (Ext (R rb, 0, 4) <>: K 0, [ Set (tck, K 1) ], []); Set (lvl, R lvl +: K 1); Goto "Next" ], []);
          If (R ph ==: K 6, [ Set (k, R k -: K 1); Goto "Next" ], []);
          If (R ph ==: K 7, [ If (R x <>: K 0, fail bad_tck, []); Goto "Atr_done" ], []);
          If (R ph ==: K 8,
              [ If (R rb ==: K 0x60, [ Goto "Rx" ], []);
                If (Op (Or, R rb ==: R ins, R rb ==: Op (Xor, R ins, K 0xFF)),
                    [ Set (one, R rb ==: Op (Xor, R ins, K 0xFF)); If (R dir, [ set_ph 9; Goto "Rx" ], [ Set (tp, K 1); Goto "Tx_next" ]) ], []);
                If (Op (Or, Ext (R rb, 4, 4) ==: K 6, Ext (R rb, 4, 4) ==: K 9), [ Push (sw, R rb); set_ph 10; Goto "Rx" ], []) ]
              @ fail bad_proc, []);
          If (R ph ==: K 9, [ Push (resp, R rb); Set (rem, R rem -: K 1); If (Op (Or, R one, R rem ==: K 0), [ set_ph 8 ], []); Goto "Rx" ], []);
          If (R ph ==: K 10, [ Push (sw, R rb); Goto "Cmd" ], []);
          Goto "Next" ];
      l "Next";
      e [ If (Ext (R y, 0, 1), [ Set (y, Op (And, R y, K 0xE)); set_ph 2; Goto "Rx" ], []);
          If (Ext (R y, 1, 1), [ Set (y, Op (And, R y, K 0xC)); set_ph 3; Goto "Rx" ], []);
          If (Ext (R y, 2, 1), [ Set (y, Op (And, R y, K 0x8)); set_ph 4; Goto "Rx" ], []);
          If (Ext (R y, 3, 1), [ Set (y, K 0); set_ph 5; Goto "Rx" ], []);
          If (R k <>: K 0, [ set_ph 6; Goto "Rx" ], []);
          If (R tck, [ set_ph 7; Goto "Rx" ], []) ];
      l "Atr_done";
      (* the extra guard time, N etu (N = 255: none, T = 0) *)
      e [ If (R nx <>: K 255, [ Set (ng, R nx) ], [ Set (ng, K 0) ]) ];
      l "Cmd";
      e [ Pop (ctl, dir); Set (hc, K 0); Set (tp, K 0) ];
      l "Tx_next";
      e [ If (R tp,
              [ If (R rem ==: K 0, [ set_ph 8; Goto "Rx" ], []); Pop (tx_data, tb); Set (rem, R rem -: K 1) ],
              [ Pop (hdr, tb); If (R hc ==: K 1, [ Set (ins, R tb) ], []);
                If (R hc ==: K 4, [ Set (rem, R tb); If (Op (And, R dir, R tb ==: K 0), [ Set (rem, K 256) ], []) ], []);
                Set (hc, R hc +: K 1) ]) ];
      (* guard time: 16 etu after the card's character (from its 9.5-etu
         read), 12 + N after ours (from its read, 16 cycles before 11 etu) *)
      e [ If (R card_last, [ delay ((16 * etu) - (19 * etu / 2)) ], [ delay (etu + 16) ]) ];
      guard ();
      l "Send";
      e [ If (R inv,
              [ Config (io, tx ~msb:true);
                (* start, the complement MSB first, odd parity over it, stop *)
                Put (io, Lib_clocked.xfer_word ~last:true (Op (Or, Op (Or, Op (Xor, R tb, K 0xFF) <<: 2, Op (Xor, Par (Op (Xor, R tb, K 0xFF)), K 1) <<: 1), K 1)) 11, None);
                Get (io, w, 11); Set (pok, Ext (R w, 0, 1)) ],
              [ Config (io, tx ~msb:false); Put (io, Lib_clocked.xfer_word ~last:true (fst (Lib_async.char_word ~parity:`Even (R tb))) 11, None); Get (io, w, 11); Set (pok, Ext (R w, 10, 1)) ]);
          If (R pok ==: K 0,
              [ (* the card's error signal: repeat 2 etu after it ends (+ N) *)
                Wait ([ (Level high, None) ], None); delay (2 * etu) ], []) ];
      let ok = Lib_async.gensym "sent" in
      e [ If (R pok, [ Goto ok ], []) ];
      guard ();
      e [ Set (tries, R tries +: K 1); If (R tries ==: K 4, fail parity, []); Goto "Send" ];
      l ok;
      e [ Set (tries, K 0); Set (card_last, K 0);
          If (R tp,
              [ If (Op (Or, R one, R rem ==: K 0), [ set_ph 8; Goto "Rx" ], [ Goto "Tx_next" ]) ],
              [ If (R hc ==: K 5, [ set_ph 8; Goto "Rx" ], [ Goto "Tx_next" ]) ]) ];
      l "no_atr";
      e (fail no_atr);
      l "timeout";
      e (fail timeout);
      [ { tr_name = "session"; blocks = Lib_async.blocks c } ])

let all = [ ("card_clock", card_clock, []); ("reader", reader, []) ]

(* Held-out set 2: PT2262 / EV1527 OOK remote codes (dsl/heldout/pt2262.ml,
   its spec notes; v1 docs/studies/heldout-2-src/pt2262.ml) in the core.
   Host names as the old processes: encoder_<pin> (param <pin>_ev1527,
   FIFO <pin>_words (32 bits: repeats(8), 24 pulse bits), pin <pin>,
   transaction send_code); sym_decoder (param pt_mode, FIFO sym_codes (26
   bits), pin rf_sym, transaction sym_decode); decoder (FIFO codes, result
   unit_cycles (17 bits), pin rf_in, transaction decode).

   Encoder: segments queued back to back (exact lengths: a Seg is exact
   to 65535 cycles, longer lows are equal pieces in a row), the pulse
   bits from the word's bits at run time. Symbol decoder: each high and
   low classified by a chain of deadline waits on the level (the windows
   of the old ~tol: +-120 us around 1u, 3u and the 31u sync low); a word
   is 24 pulses between syncs, PT2262's "long short" pairs a violation.
   Software decoder (any unit, ratio-based, as v1): every segment timed
   on a 32-bit software clock (Lib_async: lows reach 45 ms), the unit
   learnt from each sync. A word seen twice running is reported once. *)
open Jscore
open Core
open Lib

let us n = n * 60

(* a level for [len] cycles, exact: equal pieces of at most 65535 back to back *)
let seg_run p level len =
  let k = (len + 65534) / 65535 in
  List.init k (fun i -> Put (p, Seg { level; len = K ((len / k) + if i < len mod k then 1 else 0) }, None))

(* 24 pulse bits in [hi] (8) : [lo] (16): shift one in at the bottom *)
let shift_in ~hi ~lo b = [ Set (hi, Op (Or, Op (Shl, Ext (R hi, 0, 7), K 1), Ext (R lo, 15, 1))); Set (lo, Op (Or, Op (Shl, R lo, K 1), b)) ]

(* the PT2262 validity of 24 pulse bits: no pair (first 1, second 0) *)
let valid ~hi ~lo =
  Op (Eq, Op (Or, Op (And, Op (And, Op (Or, Op (Shr, R lo, K 1), Op (Shl, R hi, K 15)), Op (Xor, R lo, K 0xFFFF)), K 0x5555),
              Op (And, Op (And, Op (Shr, R hi, K 1), Op (Xor, R hi, K 0xFF)), K 0x55)), K 0)

(* the 26-bit code (valid, raw, confirmed): two host words, low first *)
let push_code ch ~hi ~lo v = [ Push (ch, Op (Or, Op (Shl, Ext (R lo, 0, 15), K 1), K 1)); Push (ch, Op (Or, Op (Shl, v, K 9), Op (Or, Op (Shl, R hi, K 1), Ext (R lo, 15, 1)))) ]

(* a PT2272 acts on a word seen twice running *)
let confirm ~ch ~hi ~lo ~lhi ~llo ~has ~rep =
  If (Op (And, R has, Op (And, Op (Eq, R hi, R lhi), Op (Eq, R lo, R llo))),
      [ If (R rep, [], push_code ch ~hi ~lo (valid ~hi ~lo) @ [ Set (rep, K 1) ]) ],
      [ Set (lhi, R hi); Set (llo, R lo); Set (has, K 1); Set (rep, K 0) ])

(* ---------------- encoders ---------------- *)

let encoder ~pin_name ~hs ~ls ~hl ~ll ~sync_low () =
  let rf = pin pin_name in
  let nm x = pin_name ^ "_" ^ x in
  proc ("encoder_" ^ pin_name) [ (rf, `Out) ] (fun () ->
      let ev1527 = param (nm "ev1527") 1 and words = chan ~to_host:false ~depth:4 (nm "words") in
      let lo = var "lo" 16 and hi = var "hi" 16 and reps = var "reps" 8 and n = var "n" 5 and m = var "m" 5 and b = var "b" 1 in
      (* the bit sent, rotated back in at the bottom: the word again for the next repeat *)
      let pulse h l = seg_run rf `High (us h) @ seg_run rf `Low (us l) in
      (* the sync's long low: k equal pieces (of at most 65535 cycles) in a loop *)
      let sl = us sync_low in
      let k = (sl + 65534) / 65535 in
      let k = if sl mod k = 0 then k else (let rec f k = if sl mod k = 0 && sl / k <= 65535 then k else f (k + 1) in f k) in
      [ { tr_name = "send_code";
          blocks =
            [ { name = "go"; body = [ Config (rf, coder ~idle:Low (rate (K 16) (K 16))) ] };
              { name = "Next"; body = [ Pop (words, lo); Pop (words, hi); Set (reps, Op (Shr, R hi, K 8)); Set (hi, Ext (R hi, 0, 8)) ] };
              (* EV1527: the preamble first; PT2262: the sync after the bits *)
              { name = "Word"; body = [ Set (n, K 24); If (R ev1527, [ Goto "Sync" ], []) ] };
              (* bit 23 first *)
              { name = "Bit";
                body =
                  [ Set (b, Ext (R hi, 7, 1)); If (R b, pulse hl ll, pulse hs ls) ] @ shift_in ~hi ~lo (R b)
                  @ [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "Bit" ], []); If (R ev1527, [ Goto "Gap" ], []) ] };
              { name = "Sync"; body = seg_run rf `High (us hs) @ [ Set (m, K k) ] };
              { name = "Sync_low";
                body = [ Put (rf, Seg { level = `Low; len = K (sl / k) }, None); Set (m, Op (Sub, R m, K 1)); If (Op (Ne, R m, K 0), [ Goto "Sync_low" ], []);
                         If (Op (And, R ev1527, Op (Ne, R n, K 0)), [ Goto "Bit" ], []) ] };
              { name = "Gap"; body = [ If (Op (Eq, R reps, K 0), [ Goto "Next" ], []); Set (reps, Op (Sub, R reps, K 1)); Goto "Word" ] } ] } ])

let encoder_rf_a = encoder ~pin_name:"rf_a" ~hs:350 ~ls:1050 ~hl:1050 ~ll:350 ~sync_low:10850
let encoder_rf_b = encoder ~pin_name:"rf_b" ~hs:600 ~ls:1400 ~hl:1400 ~ll:600 ~sync_low:16000
let encoder_rf_c = encoder ~pin_name:"rf_c" ~hs:100 ~ls:300 ~hl:300 ~ll:100 ~sync_low:3100

(* ---------------- decoder by symbols (u = 350 us, +-120 us) ---------------- *)

let u = us 350
let tol = us 120

(* a chain of deadline waits from now on [ev]: [cuts] (end of each window,
   ascending), [labels] where an event in each window goes; past the last
   to [late] *)
let classify ev cuts labels ~late =
  let rec go prev cuts labels =
    match (cuts, labels) with
    | c :: cs, l :: ls -> Wait ([ (ev, Some l) ], Some (Within (c - prev), None)) :: go c cs ls
    | _ -> [ Goto late ]
  in
  go 0 cuts labels

let sym_decoder () =
  let rf = pin "rf_sym" in
  proc "sym_decoder" [ (rf, `In) ] (fun () ->
      let pt_mode = param "pt_mode" 1 and sym_codes = chan ~to_host:true "sym_codes" in
      let hi = var "raw_hi" 8 and lo = var "raw_lo" 16 and lhi = var "last_hi" 8 and llo = var "last_lo" 16 in
      let has = var "shas_last" 1 and rep = var "sreported" 1 and phase = var "phase" 2 and cnt = var "cnt" 5 and hs = var "hs" 1 and sym = var "sym" 2 in
      let lo_c = is_low rf and hi_c = is_high rf in
      let win c = [ c - tol; c + tol ] in
      (* the high: 1u or 3u; the low: 1u, 3u or 31u (sym 0: zero, 1: one, 2: sync) *)
      let high = classify (Level lo_c) (win u @ win (3 * u)) [ "Bad"; "H_s"; "Bad"; "H_l" ] ~late:"Bad" in
      let low = classify (Level hi_c) (win u @ win (3 * u) @ win (31 * u)) [ "Bad"; "L_s"; "Bad"; "L_l"; "Bad"; "L_sync" ] ~late:"Bad" in
      [ { tr_name = "sym_decode";
          blocks =
            [ { name = "go"; body = [ Config (rf, coder (rate (K 16) (K 16))) ] };
              { name = "Seek"; body = [ Set (has, K 0); Set (rep, K 0); Set (phase, K 0); Wait ([ (Level lo_c, None) ], None); Wait ([ (Level hi_c, None) ], None) ] };
              (* at a rise *)
              { name = "Pulse"; body = high };
              { name = "H_s"; body = [ Set (hs, K 0) ] @ low };
              { name = "H_l"; body = [ Set (hs, K 1) ] @ low };
              { name = "L_s"; body = [ If (R hs, [ Set (sym, K 1); Goto "Sym" ], [ Goto "Bad" ]) ] };
              { name = "L_l"; body = [ If (R hs, [ Goto "Bad" ], [ Set (sym, K 0); Goto "Sym" ]) ] };
              { name = "L_sync"; body = [ If (R hs, [ Goto "Bad" ], [ Set (sym, K 2) ]) ] };
              { name = "Sym";
                body =
                  [ (* hunting the first sync *)
                    If (Op (Eq, R phase, K 0), [ If (Op (Eq, R sym, K 2), [ Set (phase, K 1); Set (cnt, K 0) ], []); Goto "Pulse" ], []);
                    (* after a word: its sync *)
                    If (Op (Eq, R phase, K 2), [ If (Op (Eq, R sym, K 2), [ Set (phase, K 1); Set (cnt, K 0); Goto "Pulse" ], [ Goto "Seek" ]) ], []);
                    If (Op (Eq, R sym, K 2), [ Goto "Seek" ], []) ]
                  @ shift_in ~hi ~lo (R sym)
                  @ [ Set (cnt, Op (Add, R cnt, K 1));
                      (* PT2262: a trit's pulse pair "long short" is none *)
                      If (Op (And, R pt_mode, Op (Eq, Ext (R cnt, 0, 1), K 0)), [ If (Op (Eq, Ext (R lo, 0, 2), K 2), [ Goto "Seek" ], []) ], []);
                      If (Op (Ne, R cnt, K 24), [ Goto "Pulse" ], []);
                      confirm ~ch:sym_codes ~hi ~lo ~lhi ~llo ~has ~rep;
                      Set (phase, K 2); Goto "Pulse" ] };
              { name = "Bad"; body = [ Goto "Seek" ] } ] } ])

(* ---------------- decoder in software (any unit; ratio-based; v1's) ---------------- *)

let decoder () =
  let rf = pin "rf_in" in
  proc "decoder" [ (rf, `In) ] (fun () ->
      let codes = chan ~to_host:true "codes" in
      let unit_lo = result "unit_cycles" 16 and unit_hi = result (Host.name "unit_cycles" 1) 1 in
      let hi = var "raw_hi" 8 and lo = var "raw_lo" 16 and lhi = var "last_hi" 8 and llo = var "last_lo" 16 in
      let has = var "has_last" 1 and rep = var "reported" 1 and n = var "n" 5 in
      let v32 = Lib_async.var32 in
      let h = v32 "h" and l = v32 "l" and uu = v32 "u" and u_half = v32 "u_half" and u2 = v32 "u2" and u3 = v32 "u3" and u4 = v32 "u4" and u5 = v32 "u5" and thr = v32 "thr" and dl = v32 "dl" and t0 = v32 "t0" in
      let k = Lib_async.clock () in
      let lo_c = is_low rf and hi_c = is_high rf in
      let module A = Lib_async in
      let cc = A.code "go" in
      (* the segment from now to [ev] into [x], at most [max] cycles (else to [late]) *)
      (* (the clock is the 16-bit time from its start's stamp: [t0] the start, x the time since) *)
      let timed ev (x : A.t32) max ~late =
        A.emit cc (A.clock_start k @ A.copy32 t0 k.c @ A.set32 dl max @ A.add32 k dl dl t0);
        A.wait_until cc k [ (Level ev, None) ] dl ~expired:late;
        A.emit cc (A.sync k @ A.sub32 k k.c t0 @ [ Set (x.lo, R k.rl); Set (x.hi, R k.rh) ])
      in
      let not_sync = [ Goto "Sync" ] in
      A.emit cc [ Config (rf, coder (rate (K 16) (K 16))) ];
      A.label cc "Seek";
      A.emit cc [ Set (has, K 0); Set (rep, K 0); Wait ([ (Level lo_c, None) ], None); Wait ([ (Level hi_c, None) ], None) ];
      (* at a rise: the sync, a high of 67 us .. 2 ms, then a low of 20 .. 40 highs *)
      A.label cc "Sync";
      timed lo_c h (us 3000) ~late:"Seek";
      timed hi_c l (us 45000) ~late:"Seek";
      A.emit cc (A.set32 thr 4000 @ [ A.if_lt32 h thr not_sync [] ]);
      A.emit cc (A.set32 thr 120_000 @ [ A.if_lt32 thr h not_sync [] ]);
      (* thr := 20 h; l < thr: not a sync; thr := 40 h; thr < l: not a sync *)
      A.emit cc (A.copy32 thr h @ Lib_async.shl32 thr 2 @ A.copy32 u2 thr @ Lib_async.shl32 thr 2 @ A.add32 k thr thr u2 @ [ A.if_lt32 l thr not_sync [] ]);
      A.emit cc (A.add32 k thr thr thr @ [ A.if_lt32 thr l not_sync [] ]);
      (* the unit: (h + l) / 32 *)
      A.emit cc (A.add32 k thr h l @ A.copy32 uu thr @ Lib_async.shr32 uu 5 @ [ Set (unit_lo, R uu.lo); Set (unit_hi, Ext (R uu.hi, 0, 1)) ]);
      A.emit cc (A.copy32 u_half uu @ Lib_async.shr32 u_half 1 @ A.copy32 u2 uu @ Lib_async.shl32 u2 1 @ A.add32 k u3 u2 uu @ A.copy32 u4 uu @ Lib_async.shl32 u4 2 @ A.add32 k u5 u4 uu @ [ Set (n, K 0) ]);
      (* at a pulse's rise: its high within (u/2, 4u); long iff over 2u *)
      A.label cc "Bits";
      timed lo_c h (us 5000) ~late:"Seek";
      A.emit cc ([ A.if_lt32 h u_half not_sync []; A.if_lt32 u4 h not_sync [] ] @ [ Set (thr.lo, K 0); A.if_lt32 u2 h [ Set (thr.lo, K 1) ] [] ] @ shift_in ~hi ~lo (R thr.lo));
      timed hi_c l (us 5000) ~late:"Quiet";
      (* a whole cycle within (3u, 5u) *)
      A.emit cc ([ If (Op (Eq, R n, K 23), [ Goto "Done_word" ], []) ] @ A.add32 k thr h l @ [ A.if_lt32 thr u3 not_sync []; A.if_lt32 u5 thr not_sync []; Set (n, Op (Add, R n, K 1)); Goto "Bits" ]);
      (* silence after the last pulse (EV1527's last word) *)
      A.label cc "Quiet";
      A.emit cc [ If (Op (Eq, R n, K 23), [], [ Goto "Seek" ]) ];
      A.label cc "Done_word";
      A.emit cc [ confirm ~ch:codes ~hi ~lo ~lhi ~llo ~has ~rep; If (Op (Eq, Pin rf, K 1), [ Goto "Sync" ], [ Goto "Seek" ]) ];
      [ { tr_name = "decode"; blocks = A.blocks cc } ])

let all =
  [ ("encoder_rf_a", encoder_rf_a, []); ("encoder_rf_b", encoder_rf_b, []); ("encoder_rf_c", encoder_rf_c, []); ("sym_decoder", sym_decoder, []); ("decoder", decoder, []) ]

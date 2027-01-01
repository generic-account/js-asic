(* Regressions of the core compiler's schedule check (core_time.ml) and
   lowering (core_lower.ml), W5b. Each process is lowered on a plain
   placement (pin k on port 8 + k) and checked; the expected slots are
   the exact rule's (hw/pkg/pkg.ml figures). *)
open Jscore
open Core
open Lib
module CL = Jscore_compile.Core_lower
module CT = Jscore_compile.Core_time

let place (pr : process) : CL.place =
  { port = (fun p -> 8 + Option.get (List.find_index (fun ((q : pin), _) -> q.p_id = p.p_id) pr.pins));
    reg_id = (fun _ -> None); chan_id = (fun _ -> None); min_period = (fun _ -> None) }

let lower pr = CL.lower (place pr) pr
let slots pr = fst (CT.slots (lower pr))
let fails = ref 0

let expect name got want =
  let s = function Some k -> string_of_int k | None -> ">8" in
  if got = want then Printf.printf "ok   %s: slots %s\n" name (s got)
  else (incr fails; Printf.printf "FAIL %s: slots %s, want %s\n" name (s got) (s want))

let seg p l n = Put (p, Seg { level = l; len = n }, None)
let line () = coder ~idle:Low (rate (K 1) (K 1))

(* 3: an At from a Stamp m cycles ahead. At 1 slot (a slot every 8
   cycles; the Config's 3 PCFGs first): TIME issues at 24 (its X reads
   26: T = 26 + m), ADD 32, SETT 40, AT 48 (a control op holds 3: its W 51,
   T - W >= Pkg.at_min = 5 needs m >= 30), LDI 56, OUT 64 (written in W 67
   by T - Pkg.port_start: m >= 44). Before W7d the AT was not checked at
   all (SETT forgot T: the RTL flagged late); W7d's rule was 5 cycles from
   the OUT's arrival at the port (m >= 49 at 1 slot) *)
let at_from_stamp m () =
  let o = pin "o" in
  proc "at_stamp" [ (o, `Out) ] (fun () ->
      let t = var "t" 16 in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (o, line ()); Stamp t; Set (t, Op (Add, R t, K m)); Put (o, Seg { level = `High; len = K 10 }, Some t); seg o `Low (K 0); End None ] } ] } ])

(* W7c: an exact deadline (Wait At_t) m cycles after a Stamp: the WAIT
   must issue by T (its X sees T reached x_stage later). At 1 slot TIME
   issues at 24 (after the Config's 3 PCFGs), ADD 32, SETT 40, WAIT 48:
   m >= 24. The old check took the WAIT to end at T whenever it came (the
   RTL's T reached is sticky: a late WAIT ends at once, late) *)
let wait_from_stamp m () =
  let o = pin "o" in
  proc "wait_stamp" [ (o, `Out) ] (fun () ->
      let t = var "t" 16 in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (o, line ()); Stamp t; Set (t, Op (Add, R t, K m)); Wait ([], Some (At_t t, None)); seg o `High (K 0); End None ] } ] } ])

(* the library's long deadline chain: n cycles after a Stamp *)
let long_wait n () =
  let o = pin "o" in
  proc "long_wait" [ (o, `Out) ] (fun () ->
      let t = var "t" 16 and k = var "k" 16 in
      let pre, chain = Lib_misc.until_long ~pre:"lw" ~t ~k n in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (o, line ()); Stamp t ] @ pre } ] @ chain @ [ { name = "out"; body = [ seg o `High (K 0); End None ] } ] } ])

(* W7b: a clock we drive (Clock_out) pauses when the next word comes
   after the last one ended: the old check took any pause; with a stretch
   the pause must stay in Window.paused. Two 4-bit words (16 cycles, a
   bit 4) with 40 Sets between: even at 8 slots the second comes some 25
   cycles after the first ends, at 1 slot some 300 *)
let clock_pause stretch () =
  let d = pin "d" and ck = pin "ck" in
  proc "co_pause" [ (d, `Out); (ck, `Out) ] (fun () ->
      let v = var "v" 16 in
      let co = coder ~idle:Low (Clock_out { clock = ck; a = K 2; b = K 2; cpol = false; cpha = false; od_clock = false; stretch }) in
      [ { tr_name = "go";
          blocks =
            [ { name = "go"; body = [ Config (d, co); Put (d, tx_word (K 5) 4, None) ] @ List.init 40 (fun k -> Set (v, Op (Add, R v, K k))) @ [ Put (d, tx_word ~last:true (R v) 4, None); End None ] } ] } ])

(* 1: a run-time Seg length: the old check took it as 1 cycle. Port a
   sends a 16-bit word (320 cycles) the next one continues; port b's
   segment of x cycles (1..4095) and two of 20: the third Put waits
   for the first to end, at any cycle up to 4096. Ending just before a's
   word does, the reference continues it and the chip, a few ops behind,
   underruns: refused at every slot count *)
(* W5e: [req]: x's range from the program's Lib.require instead (the
   length a bare R x: the lowering's range 1..4095, met with the path's
   bound on its register) *)
let runtime_seg ?(lo = 1) ?req () =
  let a = pin "a" and b = pin "b" in
  proc "rt_seg" [ (a, `Out); (b, `Out) ] (fun () ->
      let x = param "x" 12 in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Config (a, coder ~idle:High (rate (K 10) (K 10))); Config (b, line ()) ] @ (match req with Some l -> require x ~lo:l ~hi:4095 1 | None -> []) @ [ Put (a, tx_word (K 0x5555) 16, None);
                    seg b `High (if req = None then Op (Or, R x, K lo) else R x); seg b `Low (K 20); seg b `High (K 20); Put (a, tx_word ~last:true (K 0) 16, None); End None ] } ] } ])

(* the same with no stream on a: nothing the wait can be late for; a
   length of at least 256 (Or 256: 256..4095), so the short segment after
   it is queued in time (a run-time length of 1 is not: the chip cannot
   queue an item behind a 1-cycle segment it has just started) *)
let runtime_seg_alone () =
  let b = pin "b" in
  proc "rt_seg1" [ (b, `Out) ] (fun () ->
      let x = param "x" 12 in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (b, line ()); seg b `High (Op (Or, R x, K 256)); seg b `Low (K 20); seg b `High (K 20); seg b `Low (K 0); End None ] } ] } ])

(* 1: a run-time length past the port's 12-bit count is refused *)
let runtime_seg_wide () =
  let b = pin "b" in
  proc "rt_seg16" [ (b, `Out) ] (fun () ->
      let x = param "x" 16 in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (b, line ()); seg b `High (R x); End None ] } ] } ])

(* 4: a Seg past 4095 cycles: a chain of 3 segments *)
let long_seg () =
  let b = pin "b" in
  proc "long_seg" [ (b, `Out) ] (fun () -> [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (b, line ()); seg b `High (K 10000); seg b `Low (K 0); End None ] } ] } ])

(* 5: an expression needing 3 temps: a spill *)
let three_temps () =
  let b = pin "b" in
  proc "temps" [ (b, `Out) ] (fun () ->
      let a = var "a" 16 and c = var "c" 16 and d = var "d" 16 and e = var "e" 16 and y = var "y" 16 in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Config (b, line ()); Set (a, K 1); Set (c, K 2); Set (d, K 3); Set (e, K 4);
                    Set (y, Op (Add, Op (Xor, Op (Add, R a, R c), Op (Add, R d, R e)), Op (Xor, Op (Sub, R a, R c), Op (Sub, R d, R e))));
                    seg b `High (Ext (R y, 0, 8)); End None ] } ] } ])

let () =
  if Sys.getenv_opt "DBG" <> None then
    List.iter (fun pr -> let pg = lower pr in Array.iteri (fun i o -> Printf.printf "  %2d %s\n" i (Js_asic.Bisa.show o)) pg.ops; let _, r = CT.slots pg in print_endline r.why) [ at_from_stamp 44 (); runtime_seg_alone () ]

(* W5c (lin_node): two transactions defining a block of the same name;
   the image's labels were one namespace, so A's Goto "x" went to B's x
   (the last). Now [tr/x] each: A's code at its own x drives High, B's
   Low; a label naming another transaction's block is refused *)
let same_label () =
  let o = pin "o" in
  proc "same_label" [ (o, `Out) ] (fun () ->
      [ { tr_name = "a"; blocks = [ { name = "a0"; body = [ Config (o, line ()); Goto "x" ] }; { name = "x"; body = [ seg o `High (K 0); End None ] } ] };
        { tr_name = "b"; blocks = [ { name = "b0"; body = [ Config (o, line ()); Goto "x" ] }; { name = "x"; body = [ seg o `Low (K 0); End None ] } ] } ])

let foreign_label () =
  let o = pin "o" in
  proc "foreign" [ (o, `Out) ] (fun () ->
      [ { tr_name = "a"; blocks = [ { name = "a0"; body = [ Config (o, line ()); Goto "y" ] } ] }; { tr_name = "b"; blocks = [ { name = "y"; body = [ End None ] } ] } ])

(* W5c: identical code in two transactions (each holds every block, as
   lin_node's roles do) is one copy on the share path (merge_blocks) *)
let twin () =
  let o = pin "o" in
  proc "twin" [ (o, `Out) ] (fun () ->
      let v = var "v" 16 in
      let common = List.init 4 (fun k -> { name = Printf.sprintf "c%d" k; body = [ Set (v, Op (Add, R v, K k)); seg o `High (K 3); seg o `Low (K 3); Goto (Printf.sprintf "c%d" ((k + 1) mod 4)) ] }) in
      [ { tr_name = "a"; blocks = { name = "a0"; body = [ Config (o, line ()); Goto "c0" ] } :: common };
        { tr_name = "b"; blocks = { name = "b0"; body = [ Config (o, line ()); Goto "c2" ] } :: common } ])

(* W5c: a deadline at a stamp plus a param. The old check took a T it
   could not follow as 100000 cycles on (and never checked the exact
   one): passed at 1 slot whatever the param (0 is the WAIT late: the RTL
   ends it at once, the reference waits a wrap). Now refused; with the
   program checking its param first (64..29999: the bounds the branches
   give; 2^15 or more ahead the RTL reaches T at once, Window.at_t) it
   is checked *)
let stamp_plus_param ?(width = 16) ~require () =
  let o = pin "o" in
  proc "stamp_param" [ (o, `Out) ] (fun () ->
      let t = var "t" 16 and d = param "d" width in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Config (o, line ()) ] @ (if require then [ If (Op (Ltu, R d, K 64), [ End (Some 1) ], []); If (Op (Geu, R d, K 30000), [ End (Some 1) ], []) ] else [])
                  @ [ Stamp t; Set (t, Op (Add, R t, R d)); Wait ([], Some (At_t t, None)); seg o `High (K 0); End None ] } ] } ])

(* W5g: a run-time bit time's two phases from one param, b >> 1 and
   b - (b >> 1) (iolink's rate): the second is bounded by b's required
   range (200..8190: 100..4095), not refused as unbounded (interval
   arithmetic's 200 - 4095 < 0) *)
let split_rate () =
  let o = pin "o" in
  proc "split_rate" [ (o, `Out) ] (fun () ->
      let b = param "b" 16 in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  require ~lo:200 ~hi:8190 b 0
                  @ [ Config (o, coder ~idle:Low (rate (Op (Shr, R b, K 1)) (Op (Sub, R b, Op (Shr, R b, K 1))))); Put (o, tx_word ~last:true (K 5) 4, None); End None ] } ] } ])

(* W5g: a clamped phase (sd's half = max 8 clk_half: Set, then If
   clk_half < 8 Set 8): half's bound on both ways of the If (the else
   way learns clk_half >= 8, and half was stored from it) *)
let clamped () =
  let o = pin "o" in
  proc "clamped" [ (o, `Out) ] (fun () ->
      let c = param "c" 9 and h = var "h" 16 and v = var "v" 16 in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Set (h, R c); If (Op (Ltu, R c, K 8), [ Set (h, K 8) ], []); Set (v, K 3);
                    Config (o, coder ~idle:Low (rate (R h) (R h))); Put (o, tx_word ~last:true (R v) 4, None); End None ] } ] } ])

(* W5d (10): one port user a pin (Core.Wiring.shared_port): two
   processes reading one chip pin through its port are refused; a reader
   through a condition entry beside a port user is not *)
let rx_user name =
  let i = pin "i" in
  proc name [ (i, `In) ] (fun () ->
      let x = var "x" 8 in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (i, coder ~idle:High (rate (K 4) (K 4))); Put (i, rx_word 8, None); Get (i, x, 8); End None ] } ] } ])

let cond_user name =
  let i = pin "i" in
  proc name [ (i, `In) ] (fun () ->
      let hi = is_high i in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Wait ([ (Level hi, None) ], None); End None ] } ] } ])

let wiring () =
  let at _ = Some 0 in
  (match Wiring.shared_port [ ("a", rx_user "a", at); ("b", rx_user "b", at) ] with
  | Some (_, [ "a"; "b" ]) -> print_endline "ok   two port users of a pin refused"
  | _ -> incr fails; print_endline "FAIL two port users of a pin not refused");
  match Wiring.shared_port [ ("a", rx_user "a", at); ("b", cond_user "b", at) ] with
  | None -> print_endline "ok   a port user and a cond reader of a pin taken"
  | Some _ -> incr fails; print_endline "FAIL a cond reader counted as a port user"

(* W5d (11): a chunked Within is exact: the first ADDT takes the
   remainder, k - 1 chunks of c after it (was k of c: Within 846000 was
   29 x 29173 = 846017) *)
let within_chunks d =
  let o = pin "o" in
  let pr = proc "within" [ (o, `Out) ] (fun () -> [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (o, line ()); Wait ([], Some (Within d, None)); seg o `High (K 0); End None ] } ] } ]) in
  let pg = lower pr in
  let first = ref 0 and rest = ref 0 and k = ref 0 in
  Array.iter (function Js_asic.Bisa.Addt { b = I c; base = 1 } -> first := c | Js_asic.Bisa.Addt { b = I c; base = 0 } -> rest := c | Js_asic.Bisa.Ldi { rd = 1; imm } -> k := imm | _ -> ()) pg.ops;
  let total = !first + ((!k - 1) * !rest) in
  if total = d then Printf.printf "ok   Within %d: %d + %d x %d\n" d !first (!k - 1) !rest
  else (incr fails; Printf.printf "FAIL Within %d chunked to %d\n" d total)

(* W5e: the gated rule. A repeating read with an until end, then [queued]
   an item put behind it: that item starts at the until event (the old
   check had it end the read at its next repetition): refused *)
let gated queued () =
  let rx = pin "rx" and stop = pin "stop" in
  proc "gated" [ (rx, `In); (stop, `In) ] (fun () ->
      let w = var "w" 9 in
      let st = is_high stop in
      let word rep = Word { v = K 0; n = K 8; drive = false; read = true; check = `No; rep; last = true; raw = false; alt = false } in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Config (rx, coder ~msb:false ~until:st (rate (K 10) (K 10))); Put (rx, word true, None) ]
                  @ (if queued then [ Put (rx, word false, None) ] else [])
                  @ [ Wait ([ (Result rx, None) ], None); Get (rx, w, 9); Abort (`Port rx); End None ] } ] } ])

(* W5f (A1): Window.abort held. A 1000-cycle segment cut at a deadline
   100 on (Wait At_t, then Abort): the cut (the PABORT's write) lands at
   most the image's Window.abort lag after the reference's (the least,
   abort_slack: the WAIT's wake 3 + the port pipe 4, at 8 slots), the lag
   at most Pkg.take_lag: [work] assignments between the WAIT and the
   Abort delay it past that at every slot count *)
let abort_cut work () =
  let o = pin "o" in
  proc "abort_cut" [ (o, `Out) ] (fun () ->
      let t = var "t" 16 and v = var "v" 16 in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Config (o, line ()); Stamp t; Set (t, Op (Add, R t, K 100)); seg o `High (K 1000); Wait ([], Some (At_t t, None)) ]
                  @ List.init work (fun k -> Set (v, Op (Add, R v, K k))) @ [ Abort (`Port o); seg o `Low (K 0); End None ] } ] } ])

(* W5f item 5: an Abort of a repeating read [work] assignments after its
   result came, untaken: the target's STOP lands past the next deposit
   (an overrun the reference does not have), unseen (the STOP drops it,
   the PSTAT after clears its flag) unless an ON is armed on the port's
   flag event ([on]): then refused *)
(* W5g (W11's cc): a handler's Abort of a driven word. The ON's wake is a
   control op at the event (its first op 3 or more after), at any phase
   of the thread's grid: at 4 slots (gap 2) the first op can be at 4, its
   PABORT landing at 8 > Window.abort's 7; the old root took it at 2 *)
let on_abort () =
  let tx = pin "tx" and rx = pin "rx" in
  proc "on_abort" [ (tx, `Out); (rx, `In) ] (fun () ->
      let word = Word { v = K 0x55; n = K 8; drive = true; read = false; check = `No; rep = true; last = true; raw = false; alt = false } in
      [ { tr_name = "go";
          blocks =
            [ { name = "go"; body = [ Config (tx, line ()); Config (rx, coder (rate (K 2) (K 2))); On [ (Flag rx, "f") ]; Put (tx, word, None); Wait ([], None) ] };
              { name = "f"; body = [ Abort (`Port tx); End (Some 1) ] } ] } ])

(* W5g (W11's cc): a resync read (rsy) reads each cell a + 1 after the
   one before at the soonest, not on the (a + b) grid: repeating 2-bit
   words at a = b = 8 deposit 18 apart, not 32, and [work] Sets between
   the Gets must fit that *)
let rsy_reader work () =
  let rx = pin "rx" in
  proc "rsy_reader" [ (rx, `In) ] (fun () ->
      let v = var "v" 16 in
      let word = Word { v = K 0; n = K 2; drive = false; read = true; check = `No; rep = true; last = true; raw = false; alt = false } in
      [ { tr_name = "go";
          blocks =
            [ { name = "go"; body = [ Config (rx, coder ~resync:Both (rate (K 8) (K 8))); Put (rx, word, None) ] };
              { name = "l"; body = [ Get (rx, v, 2) ] @ List.init work (fun k -> Set (v, Op (Add, R v, K k))) @ [ Goto "l" ] } ] } ])

let late_abort ~on work () =
  let rx = pin "rx" in
  proc "late_abort" [ (rx, `In) ] (fun () ->
      let v = var "v" 16 in
      let word = Word { v = K 0; n = K 2; drive = false; read = true; check = `No; rep = true; last = true; raw = false; alt = false } in
      [ { tr_name = "go";
          blocks =
            [ { name = "go";
                body =
                  [ Config (rx, coder ~msb:false (rate (K 2) (K 2))) ]
                  @ (if on then [ On [ (Flag rx, "f") ] ] else [])
                  @ [ Put (rx, word, None); Wait ([ (Result rx, None) ], None) ]
                  @ List.init work (fun k -> Set (v, Op (Add, R v, K k))) @ [ Abort (`Port rx); End None ] };
              { name = "f"; body = [ Abort (`Port rx); End (Some 1) ] } ] } ])

let count f (pg : CL.program) = Array.fold_left (fun n o -> if f o then n + 1 else n) 0 pg.ops

(* W5e 6: Seg Follow (F15): o follows i (a Plain entry) for 200 cycles,
   then for 1 (len 0, last); a segment of its length to the schedule
   check. The OUTs are seg + mon (tport f_follow), driven; the entry is
   the layout's follow (chip entry 3, Barrel_image) and low (a net). A
   held entry is refused (Core.net_ok) *)
let follower ?(held = false) () =
  let o = pin "o" and i = pin "i" in
  proc "follower" [ (o, `Out); (i, `In) ] (fun () ->
      let c = if held then stable_for (is_high i) 4 else is_high i in
      [ { tr_name = "go"; blocks = [ { name = "go"; body = [ Config (o, line ()); seg o (`Follow c) (K 200); seg o (`Follow c) (K 0); End None ] } ] } ])

let follow () =
  let pg = lower (follower ()) in
  let fol = count (function Js_asic.Bisa.Out { f; _ } -> f.seg && f.mon && f.tx | _ -> false) pg in
  let lay = pg.result.layout in
  let low = match lay.follow with Some j -> (List.nth lay.conds j).low | None -> false in
  if fol = 2 && low then Printf.printf "ok   Seg Follow: %d following OUTs, entry %d the layout's follow (low)\n" fol (Option.get lay.follow)
  else (incr fails; Printf.printf "FAIL Seg Follow: %d following OUTs, follow %s\n" fol (match lay.follow with Some j -> string_of_int j | None -> "none"));
  expect "Seg Follow 200 then 0" (fst (CT.slots pg)) (Some 1);
  match lower (follower ~held:true ()) with
  | exception CL.Unsupported m -> Printf.printf "ok   Seg Follow of a held entry refused: %s\n" m
  | _ -> incr fails; print_endline "FAIL Seg Follow of a held entry lowered"

let () = if Sys.getenv_opt "DBGS" <> None then (let pg = lower (split_rate ()) in Printf.printf "%s\n" (snd (CT.slots pg)).why; Array.iteri (fun i o -> Printf.printf "   %3d %s\n" i (Js_asic.Bisa.show o)) pg.ops)

let () =
  expect "at: stamp + 5" (slots (at_from_stamp 5 ())) None;
  expect "at: stamp + 43 (1 slot needs 44)" (slots (at_from_stamp 43 ())) (Some 2);
  expect "at: stamp + 44" (slots (at_from_stamp 44 ())) (Some 1);
  expect "wait At_t: stamp + 2" (slots (wait_from_stamp 2 ())) None;
  expect "wait At_t: stamp + 23 (1 slot needs 24)" (slots (wait_from_stamp 23 ())) (Some 2);
  expect "wait At_t: stamp + 24" (slots (wait_from_stamp 24 ())) (Some 1);
  (* W5g (W11's cc): Window.at_t counts T from the reference's now, and
     the Stamp's cycle (TIME's X, 26 at 1 slot) is later than that now
     (0): T = 26 + m must stay under 2^15 of now; the old rule counted
     from the WAIT's issue (48) *)
  expect "wait At_t: stamp + 32741 (T 32767 past now)" (slots (wait_from_stamp 32741 ())) (Some 1);
  expect "wait At_t: stamp + 32767 (past Window.at_t from now)" (slots (wait_from_stamp 32767 ())) None;
  expect "Lib_misc.until_long 100000 (steps of 2^14)" (slots (long_wait 100_000 ())) (Some 1);
  (* the lag is the image's Window.abort ~lag (the cert's): 8 at 4 slots
     (the old root saw no driven item in the handler: 0) *)
  (let r = CT.run (lower (on_abort ())) 4 ~roots:(CT.roots (lower (on_abort ()))) in
   if r.ok && r.abort = 8 then print_endline "ok   a handler's Abort of a driven word: lag 8 at 4 slots (the ON's wake at any grid phase)"
   else (incr fails; Printf.printf "FAIL a handler's Abort of a driven word: lag %d at 4 slots, want 8 (%s)\n" r.abort r.why));
  (* 1 slot: IN, ADD, JMP 24 cycles > 18; on the grid (32) it passed *)
  expect "rsy reads, 1 Set between Gets (deposits a + 1 a cell apart: 18, not 32)" (slots (rsy_reader 1 ())) (Some 2);
  expect "rsy reads, 3 Sets between Gets" (slots (rsy_reader 3 ())) (Some 4);
  expect "clock out, stretch any" (slots (clock_pause None ())) (Some 1);
  expect "clock out, stretch 8" (slots (clock_pause (Some 8) ())) None;
  expect "clock out, stretch 400" (slots (clock_pause (Some 400) ())) (Some 1);
  expect "run-time seg vs a stream" (slots (runtime_seg ())) None;
  Printf.printf "     (%s)\n" (snd (CT.slots (lower (runtime_seg ())))).why;
  (* the old rule (the length as its low end, 1 cycle): 1 slot *)
  expect "the same, x at least 1000 (Or 1000: 1000..4095, past a's word)" (slots (runtime_seg ~lo:1000 ())) (Some 1);
  expect "the same, the program requiring x 1000..4095 (Lib.require)" (slots (runtime_seg ~req:1000 ())) (Some 1);
  expect "the same, requiring x 1..4095" (slots (runtime_seg ~req:1 ())) None;
  expect "run-time seg alone" (slots (runtime_seg_alone ())) (Some 1);
  (match lower (runtime_seg_wide ()) with
  | exception CL.Unsupported m -> Printf.printf "ok   run-time seg of 16 bits refused: %s\n" m
  | _ -> incr fails; print_endline "FAIL run-time seg of 16 bits lowered");
  (let pg = lower (long_seg ()) in
   let n = count (function Js_asic.Bisa.Out { f; _ } -> f.seg | _ -> false) pg in
   if n = 3 then Printf.printf "ok   seg 10000: a chain of %d\n" n else (incr fails; Printf.printf "FAIL seg 10000: %d segments\n" n);
   expect "seg 10000" (fst (CT.slots pg)) (Some 1));
  (let pg = lower (three_temps ()) in
   let st = count (function Js_asic.Bisa.St _ -> true | _ -> false) pg in
   if st >= 1 then Printf.printf "ok   3 temps: lowered with a spill (%d ST)\n" st else (incr fails; print_endline "FAIL 3 temps: no spill"));
  (let pg = lower (same_label ()) in
   let has l = List.mem_assoc l pg.labels in
   let code l = let a = List.assoc l pg.labels in List.init 2 (fun i -> Js_asic.Bisa.show pg.ops.(a + i)) in
   if has "a/x" && has "b/x" && code "a/x" <> code "b/x" then print_endline "ok   a block name in two transactions: one each (a/x, b/x)"
   else (incr fails; print_endline "FAIL a block name in two transactions"));
  (match lower (foreign_label ()) with
  | exception CL.Unsupported m -> Printf.printf "ok   a label of another transaction refused: %s\n" m
  | _ -> incr fails; print_endline "FAIL a label of another transaction lowered");
  (let n = Array.length (lower (twin ())).ops and m = Array.length (CL.lower ~share:true (place (twin ())) (twin ())).ops in
   if m < n - 8 then Printf.printf "ok   identical blocks in two transactions: %d words, shared %d\n" n m
   else (incr fails; Printf.printf "FAIL identical blocks: %d words, shared %d\n" n m));
  expect "deadline at stamp + param (unbounded): refused" (slots (stamp_plus_param ~require:false ())) None;
  Printf.printf "     (%s)\n" (snd (CT.slots (lower (stamp_plus_param ~require:false ())))).why;
  expect "deadline at stamp + param (the program requires 64..29999: inside Window.at_t)" (slots (stamp_plus_param ~require:true ())) (Some 1);
  (* W5g: a param narrower than 16 bits is within its width (the host's
     contract): a deadline at stamp + an 8-bit param is followed, and
     refused for a real reason (d = 0: the deadline is past), with a
     witness; no longer a tool gap *)
  (let k, r = CT.slots (lower (stamp_plus_param ~width:8 ~require:false ())) in
   match CT.verdict (k, r) with
   | `Refused -> Printf.printf "ok   deadline at stamp + an 8-bit param: refused with a witness (%s)\n" r.why
   | _ -> incr fails; Printf.printf "FAIL deadline at stamp + an 8-bit param: not refused with a witness (%s)\n" r.why);
  expect "rate (b >> 1, b - (b >> 1)), b required 200..8190" (slots (split_rate ())) (Some 1);
  expect "a clamped phase (h = c, If c < 8 h = 8)" (slots (clamped ())) (Some 1);
  expect "until read alone" (slots (gated false ())) (Some 1);
  expect "an item queued behind an until read (the gated rule): refused" (slots (gated true ())) None;
  Printf.printf "     (%s)\n" (snd (CT.slots (lower (gated true ())))).why;
  (let k, r = CT.slots (lower (abort_cut 0 ())) in
   expect "abort right after its deadline" k (Some 1);
   if r.abort > 0 && r.abort <= 20 then Printf.printf "ok   its Window.abort lag at 1 slot: %d\n" r.abort else (incr fails; Printf.printf "FAIL abort lag %d\n" r.abort));
  (let pg = lower (abort_cut 0 ()) in let r = CT.run pg 8 ~roots:(CT.roots pg) in
   if r.ok && r.abort <= Jscore.Core.Window.abort_slack then Printf.printf "ok   at 8 slots its lag is the least, %d (abort_slack %d)\n" r.abort Jscore.Core.Window.abort_slack
   else (incr fails; Printf.printf "FAIL lag at 8 slots %d\n" r.abort));
  expect "abort 200 assignments after its deadline (past Pkg.take_lag): refused" (slots (abort_cut 200 ())) None;
  Printf.printf "     (%s)\n" (snd (CT.slots (lower (abort_cut 200 ())))).why;
  expect "a late Abort of a repeating read (its overrun unseen)" (slots (late_abort ~on:false 12 ())) (Some 1);
  expect "the same with an ON on the port's flag: refused" (slots (late_abort ~on:true 12 ())) None;
  Printf.printf "     (%s)\n" (snd (CT.slots (lower (late_abort ~on:true 12 ())))).why;
  (* W5g: the two kinds of "no". A miss refuses with a witness that
     replays alone; a gap (here the unbounded deadline: a value the check
     does not follow) is a tool gap's, run at its fallback, the fewest
     slots with no miss on the paths followed (1 here: not 8) *)
  (let k, r = CT.slots (lower (at_from_stamp 5 ())) in
   let pg = lower (at_from_stamp 5 ()) in
   match (CT.verdict (k, r), r.witness) with
   | `Refused, Some w -> (
       match CT.replay pg w with
       | Ok m -> Printf.printf "ok   at: stamp + 5 refused with a witness of %d steps, replayed alone (%s)\n" (List.length w.steps) m
       | Error e -> incr fails; Printf.printf "FAIL at: stamp + 5's witness does not replay: %s\n" e)
   | _ -> incr fails; print_endline "FAIL at: stamp + 5 not refused with a witness");
  (let k, r = CT.slots (lower (stamp_plus_param ~require:false ())) in
   match CT.verdict (k, r) with
   | `Gap cls when r.fb = Some 1 -> Printf.printf "ok   deadline at stamp + param: a tool gap (%s), its fallback 1 slot\n" (String.concat ", " cls)
   | _ -> incr fails; Printf.printf "FAIL deadline at stamp + param: not a gap at fallback 1 (fb %s)\n" (match r.fb with Some k -> string_of_int k | None -> "none"));
  wiring ();
  within_chunks 846000;
  within_chunks 60001;
  follow ();
  if Sys.getenv_opt "DBGW" <> None then
    List.iter (fun pr -> let pg = lower pr in Array.iteri (fun i o -> Printf.printf "  %2d %s\n" i (Js_asic.Bisa.show o)) pg.ops; List.iter (fun k -> let r = CT.run pg k ~roots:(CT.roots pg) in Printf.printf "  at %d: %s (take %d abort %d)\n" k (if r.ok then "ok" else r.why) r.take r.abort) [ 1; 2; 4; 8 ]) [ wait_from_stamp 32767 (); on_abort (); rsy_reader 1 (); rsy_reader 3 () ];
  if !fails > 0 then (Printf.printf "%d failed\n" !fails; exit 1)

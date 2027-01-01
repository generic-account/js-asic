(* Family (e): the t_lower.ml benches' processes in the core (W7e), by
   their old names and host names; the library: lib.ml, lib_misc.ml. *)
[@@@warning "-33"]

open Jscore
open Core
open Lib
open Lib_misc

let wd ?(read = false) ?(last = false) v n = Word { v; n = K n; drive = true; read; check = `No; rep = false; last; raw = false; alt = false }
let seg ?at p l n = Put (p, Seg { level = l; len = n }, at)

(* ~elapsed as the core has it: from a wait's start (a Stamp: a window, the
   target's own cycle) or from an edge (a port in Edges timing: exact) to
   an edge's stamp. A 16-bit stamp difference past 2^15 needs a count of
   deadline steps: [elapsed_long] waits for [p]'s next result counting
   Lib_misc.step_max (2^14) steps from [t] in [k]; the value is k 2^14 +
   the stamp's difference: its low word in [lo], high in [hi]. *)
let elapsed_long ~pre ~p ~t ~k ~x ~lo ~hi =
  [ { name = pre; body = [ Set (k, K 0) ] };
    { name = pre ^ "_step";
      body =
        [ Set (t, Op (Add, R t, K step_max)); Wait ([ (Result p, Some (pre ^ "_got")) ], Some (At_t t, None)); Set (k, Op (Add, R k, K 1)); Goto (pre ^ "_step") ] };
    { name = pre ^ "_got";
      body =
        [ Get (p, x, 16);
          (* the base is t - 2^14: x - base = x - t + 2^14 *)
          Set (x, Op (Add, Op (Sub, R x, R t), K step_max));
          Set (lo, Op (Add, R x, Op (Shl, Ext (R k, 0, 2), K 14)));
          Set (hi, Op (Add, Op (Shr, R k, K 2), Op (Ltu, R lo, R x))) ] } ]

(* an edge port's stale results (and the pin's reset rise) dropped before a wait *)
let fresh p = [ after_reset; Abort (`Port p) ]

(* x >> 6 of a 20-bit (hi, lo): (hi << 10) | (lo >> 6) *)
let q20 hi lo = Op (Or, Op (Shl, R hi, K 10), Op (Shr, R lo, K 6))

(* ---- el_alias: two waits, one elapsed var; the second's from the rise
   (the first wait's end) to the fall: two stamped edges, exact ---- *)
let aliaser () =
  let a = pin "a" in
  proc "aliaser" [ (a, `In) ] (fun () ->
      let x = var "x" 16 and y = var "y" 16 in
      let log = chan ~to_host:true "log" and wlog = chan ~to_host:true "wlog" in
      let tr name ch push =
        { tr_name = name;
          blocks =
            [ { name = name ^ "_go";
                body = [ Config (a, edges Both); delay 1000; Abort (`Port a); Get (a, x, 16); Get (a, y, 16); Set (y, Op (Sub, R y, R x)) ] @ push ch y @ [ End None ] } ] }
      in
      [ tr "alias" log (fun ch y -> [ Push (ch, Op (Shr, R y, K 6)) ]); tr "walias" wlog (fun ch y -> [ Push (ch, Op (Shr, R y, K 6)); Push (ch, K 0) ]) ])

(* ---- el_timeout: a timeout's elapsed is the deadline's length ---- *)
let timer () =
  let a = pin "a" in
  proc "timer" [ (a, `In) ] (fun () ->
      let t = var "t" 16 and x = var "x" 16 and e = var "e" 16 and copy = var "copy" 16 in
      let log = chan ~to_host:true "log" and wlog = chan ~to_host:true "wlog" in
      let push ~wide ch v = if wide then [ Push (ch, v); Push (ch, K 0) ] else [ Push (ch, v) ] in
      let q v = Op (Shr, v, K 6) in
      let start = [ Config (a, edges Rise) ] @ fresh a @ [ Stamp t ] in
      let got = [ Get (a, x, 16); Set (e, Op (Sub, R x, R t)) ] in
      let tmo name ~wide ch =
        { tr_name = name;
          blocks =
            [ { name = name ^ "_go"; body = start @ [ Set (copy, K 0); Wait ([ (Result a, Some (name ^ "_got")) ], Some (Within 990, None)); Set (e, K 990); Set (copy, R e); Goto (name ^ "_out") ] };
              { name = name ^ "_got"; body = got };
              { name = name ^ "_out"; body = push ~wide ch (q (R copy)) @ push ~wide ch (q (R e)) @ [ End None ] } ] }
      in
      let jump name ~wide ch =
        { tr_name = name;
          blocks =
            [ { name = name ^ "_go"; body = start @ [ Wait ([ (Result a, None) ], Some (Within 660, Some (name ^ "_late"))) ] @ got @ push ~wide ch (K 1) @ [ End None ] };
              { name = name ^ "_late"; body = [ Set (e, K 660) ] @ push ~wide ch (q (R e)) @ [ End None ] } ] }
      in
      [ tmo "tmo" ~wide:false log; tmo "wtmo" ~wide:true wlog; jump "tmo_jump" ~wide:false log; jump "wtmo_jump" ~wide:true wlog ])

(* ---- el_saturate: a 17-bit elapsed saturates ---- *)
let saturator () =
  let a = pin "a" in
  proc "saturator" [ (a, `In) ] (fun () ->
      let t = var "t" 16 and k = var "k" 16 and x = var "x" 16 and lo = var "lo" 16 and hi = var "hi" 16 in
      let slog = chan ~to_host:true "slog" in
      [ { tr_name = "sat";
          blocks =
            [ { name = "go"; body = [ Config (a, edges Rise) ] @ fresh a @ [ Stamp t ] } ]
            @ elapsed_long ~pre:"el" ~p:a ~t ~k ~x ~lo ~hi
            @ [ { name = "out"; body = [ If (Op (Ltu, K 1, R hi), [ Set (lo, K 0xFFFF); Set (hi, K 1) ], []); Push (slog, R lo); Push (slog, R hi); End None ] } ] } ])

(* ---- flag_wide: a 20-bit elapsed past 2^16 ---- *)
let wider () =
  let a = pin "a" in
  proc "wider" [ (a, `In) ] (fun () ->
      let t = var "t" 16 and k = var "k" 16 and x = var "x" 16 and lo = var "lo" 16 and hi = var "hi" 16 in
      let wlog = chan ~to_host:true "wlog" in
      [ { tr_name = "wide";
          blocks =
            [ { name = "go"; body = [ Config (a, edges Rise) ] @ fresh a @ [ Stamp t ] } ]
            @ elapsed_long ~pre:"el" ~p:a ~t ~k ~x ~lo ~hi
            @ [ { name = "out"; body = [ If (Op (Ltu, K 15, R hi), [ Set (lo, K 0xFFFF); Set (hi, K 15) ], []); Push (wlog, q20 hi lo); Push (wlog, K 0); End None ] } ] } ])

(* ---- flag_anchor: the elapsed from the hold's end (a deadline At the
   start's stamp + 1000), assignments between ---- *)
let anchorer () =
  let a = pin "a" in
  proc "anchorer" [ (a, `In) ] (fun () ->
      let t = var "t" 16 and x = var "x" 16 in
      let v1 = var "v1" 16 and v2 = var "v2" 16 and v3 = var "v3" 16 and v4 = var "v4" 16 in
      let log = chan ~to_host:true "log" in
      let work = List.concat (List.init 12 (fun k -> [ Set (v1, Op (Add, R v1, K (k + 1))); Set (v2, Op (Xor, R v2, R v1)); Set (v3, Op (Add, R v3, R v2)); Set (v4, Op (Xor, R v4, R v3)) ])) in
      [ { tr_name = "anchored";
          blocks =
            [ { name = "go";
                body =
                  [ Config (a, edges Rise); Set (v1, K 0); Set (v2, K 0); Set (v3, K 0); Set (v4, K 0); Stamp t; Set (t, Op (Add, R t, K 1000)); Wait ([], Some (At_t t, None)); Abort (`Port a) ]
                  @ work
                  @ [ Get (a, x, 16); Set (x, Op (Sub, R x, R t)); Push (log, Op (Shr, R x, K 4)); Push (log, R v4); End None ] } ] } ])

(* ---- two_placements ---- *)
let blinker () =
  let o = pin "o" in
  proc "blinker" [ (o, `Out) ] (fun () ->
      (* 12 bits: a run-time Seg length's range is its register's (1..4095 exact on the port) *)
      let hi_len = param "hi_len" 12 and t = var "t" 16 in
      [ { tr_name = "blink";
          (* the low queued behind the high at once (W5e: no WAIT at the
             high's end less 8: that deadline, from hi_len, and the high's
             end are one unknown the check does not relate); hi_len 16..4095
             (fail 0): the high outlasts the low's queueing (the check's
             range of the length, met with the run-time length's) *)
          blocks = [ { name = "go"; body = [ Config (o, coder ~idle:Low (rate (K 1) (K 1))) ] @ require hi_len ~lo:16 ~hi:4095 0 @ [ Stamp t; Set (t, Op (Add, R t, K 24)); seg ~at:t o `High (R hi_len); seg o `Low (K 0); delay 20; End None ] } ] } ])

(* ---- flag_holds: holds through drives (segments on one port: exact) ---- *)
let holder () =
  let q = pin "q" in
  proc "holder" [ (q, `Out) ] (fun () ->
      let segs l = List.map (fun (lv, n) -> seg q lv (K n)) l in
      (* the last hold: its level held (a segment of length 0) through the run *)
      let tr name l = { tr_name = name; blocks = [ { name = name ^ "_go"; body = [ Config (q, coder ~idle:Low (rate (K 1) (K 1))) ] @ segs l @ [ seg q `High (K 0); delay 50_000; End None ] } ] } in
      [ tr "chain" [ (`High, 300); (`Low, 200); (`High, 100); (`Low, 400) ]; tr "trim" [ (`Low, 2000) ] ])

(* the 20-cycle LSB-first line: start 0, the byte, stop 1 *)
let ser_coder = coder ~idle:High (rate (K 10) (K 10))
let frame x = Op (Or, Op (Shl, x, K 1), K 0x200)

(* ---- flag_drive_release: de down at the frame's end (its stop bit read
   back, then the rest of the bit) ---- *)
let de_sender () =
  let de = pin "de" and tx = pin "tx" in
  proc "de_sender" [ (de, `Out); (tx, `Out) ] (fun () ->
      let x1 = param "x1" 8 and r = var "r" 16 in
      [ { tr_name = "frame_de";
          blocks =
            [ { name = "go";
                body =
                  [ Config (de, coder ~idle:Low (rate (K 1) (K 1))); Config (tx, ser_coder); seg de `High (K 0); Put (tx, wd ~read:true ~last:true (frame (R x1)) 10, None);
                    Get (tx, r, 10); delay 10; seg de `Low (K 0); delay 10; End None ] } ] } ])

(* ---- flag_hoist ---- *)
let hoister () =
  let a = pin "a" and tx = pin "tx" in
  proc "hoister" [ (a, `In); (tx, `Out) ] (fun () ->
      let x1 = param "x1" 8 and x2 = param "x2" 8 and x3 = param "x3" 8 and x4 = param "x4" 8 and v = var "v" 16 and u = var "u" 16 in
      let up = rises a in
      [ { tr_name = "hoisted";
          blocks =
            [ { name = "go";
                body =
                  [ Config (tx, ser_coder);
                    Set (v, Op (Add, R x1, R x2)); Set (u, Op (Add, R x3, R x4)); Set (v, Op (Xor, R v, R u)); Set (u, Op (Sub, R x1, R x4));
                    Set (v, Op (And, Op (Xor, R v, R u), K 0xFF)); after_reset ]
                  @ wait_edge up @ [ Put (tx, wd ~last:true (frame (R v)) 10, None); End None ] } ] } ])

(* ---- flag_hold_after_frame: the hold a segment behind the frame ---- *)
let gapper () =
  let tx = pin "tx" in
  proc "gapper" [ (tx, `Out) ] (fun () ->
      let x1 = param "x1" 8 and x2 = param "x2" 8 in
      [ { tr_name = "gaps";
          blocks =
            [ { name = "go";
                body = [ Config (tx, ser_coder); Put (tx, wd (frame (R x1)) 10, None); seg tx `High (K 150); Put (tx, wd ~last:true (frame (R x2)) 10, None); End None ] } ] } ])

(* ---- flag_now_after_frame / flag_rest_after_send: q's segments and the
   frame from one stamp (At) ---- *)
let drive_holder () =
  let q = pin "q" and tx = pin "tx" and a = pin "a" in
  proc "drive_holder" [ (q, `Out); (tx, `Out); (a, `In) ] (fun () ->
      let x1 = param "x1" 8 and t = var "t" 16 and u = var "u" 16 in
      let hi = is_high a in
      [ { tr_name = "drive_holds";
          blocks =
            [ { name = "go";
                body =
                  [ Config (q, coder ~idle:Low (rate (K 1) (K 1))); Config (tx, ser_coder); Stamp t; Set (t, Op (Add, R t, K 24)); Set (u, Op (Add, R t, K 600));
                    (* q from an exact time (a plain put's latency differs between the core and the chip by more than the bench's window) *)
                    seg ~at:t q `High (K 300); seg q `Low (K 200); seg q `High (K 0);
                    Put (tx, wd ~last:true (frame (R x1)) 10, Some u);
                    Wait ([ (Level hi, None) ], None); End None ] } ] } ])

let rester () =
  let q = pin "q" and tx = pin "tx" in
  proc "rester" [ (q, `Out); (tx, `Out) ] (fun () ->
      let x1 = param "x1" 8 and t = var "t" 16 in
      [ { tr_name = "rest_end";
          blocks =
            [ { name = "go";
                body =
                  [ Config (q, coder ~idle:Low (rate (K 1) (K 1))); Config (tx, ser_coder); Stamp t; Set (t, Op (Add, R t, K 40));
                    (* the rest (q low) at the frame's release; the frame's put first (the later one is late by its latency) *)
                    Put (tx, wd ~last:true (frame (R x1)) 10, Some t); seg ~at:t q `High (K 200); seg q `Low (K 0); End None ] } ] } ])

(* ---- flag_lead: NRZI from idle ---- *)
let leader () =
  let tx = pin "tx" in
  proc "leader" [ (tx, `Out) ] (fun () ->
      let x1 = param "x1" 8 in
      [ { tr_name = "first";
          blocks = [ { name = "go"; body = [ Config (tx, coder ~idle:High ~code:Linecoder.nrzi (rate (K 10) (K 10))); Put (tx, wd ~last:true (R x1) 8, None); End None ] } ] } ])

(* ---- self_arm_co: a receive on a line we clock, per request ---- *)
let clocked_reader () =
  let sck = pin "sck" and miso = pin "miso" in
  proc "clocked_reader" [ (sck, `Out); (miso, `In) ] (fun () ->
      let cmd = var "cmd" 8 and byte = var "byte" 8 in
      let requests = chan ~depth:4 ~to_host:false "requests" and got = chan ~to_host:true "got" in
      let ck = coder ~msb:true (Clock_out { clock = sck; a = K 20; b = K 20; cpol = false; cpha = false; od_clock = false; stretch = None }) in
      [ { tr_name = "reader";
          blocks =
            [ { name = "Start"; body = [ Config (miso, ck); delay 10 ] };
              { name = "Read"; body = [ Pop (requests, cmd); Put (miso, rx_word ~last:true 8, None); Get (miso, byte, 8); Push (got, R byte); Goto "Read" ] } ] } ])

(* ---- flag_self_arm: a target's receive loop, back-to-back bytes ---- *)
let target_reader () =
  let tsck = pin "tsck" and tmosi = pin "tmosi" in
  proc "target_reader" [ (tsck, `In); (tmosi, `In) ] (fun () ->
      let byte = var "byte" 8 in
      let got = chan ~to_host:true "got" in
      let ck = coder ~msb:true (Clock_in { clock = tsck; sample = Rise; hold = 0 }) in
      [ { tr_name = "target";
          blocks =
            [ { name = "Start"; body = [ Config (tmosi, ck); delay 10; Put (tmosi, rx_word 8, None); Put (tmosi, rx_word 8, None) ] };
              { name = "Read"; body = [ Get (tmosi, byte, 8); Put (tmosi, rx_word 8, None); Push (got, R byte); Goto "Read" ] } ] } ])

(* ---- flag_stable_start: a held entry (counts from load: the bench's
   start is cycle 0), work before it ---- *)
let steadier () =
  let a = pin "a" and q = pin "q" in
  proc "steadier" [ (a, `In); (q, `Out) ] (fun () ->
      let n1 = param "n1" 16 and v1 = var "v1" 16 and v2 = var "v2" 16 and v3 = var "v3" 16 in
      let log = chan ~to_host:true "log" in
      let st = stable_for (is_high a) 600 in
      [ { tr_name = "steady";
          blocks =
            [ { name = "go";
                body =
                  [ Config (q, coder ~idle:Low (rate (K 1) (K 1))); Set (v1, Op (Add, R n1, K 3)); Set (v2, Op (Xor, R v1, R n1)); Set (v3, Op (Add, R v2, R v1));
                    Wait ([ (Level st, None) ], None); seg q `High (K 10); seg q `Low (K 0); delay 10; Push (log, R v3); End None ] } ] } ])

(* ---- table_three (W10a): a pulse line through the line-code table, 3
   cells of 5000 cycles a bit (0: 100, 1: 110), MSB first *)
let three_sender () =
  let t3 = pin "t3" in
  proc "three_sender" [ (t3, `Out) ] (fun () ->
      let b2 = param "b2" 2 in
      [ { tr_name = "three_send";
          blocks =
            [ { name = "send"; body = [ Config (t3, coder ~idle:Low ~msb:true ~code:Linecoder.ws2812 (rate (K 2500) (K 2500))); Put (t3, tx_word ~last:true (R b2) 2, None) ] } ] } ])

(* the registry's entries (registry.ml): old name, core version, min periods *)
(* not registered (their benches stay on today's compiler; jsc PASSes
   them): hoister (flag_hoist: the RTL's frame starts 12 .. 14 cycles
   after the edge, the bench's window 10) and drive_holder
   (flag_now_after_frame: its Put At margin moves q from 2 to 21, outside
   the old reference's window) *)
let all : (string * (unit -> process) * (string * int) list) list =
  [ ("aliaser", aliaser, []); ("timer", timer, []); ("saturator", saturator, []); ("wider", wider, []); ("anchorer", anchorer, []); ("blinker", blinker, []);
    ("holder", holder, []); ("de_sender", de_sender, []); ("gapper", gapper, []);
    ("rester", rester, []); ("leader", leader, []); ("clocked_reader", clocked_reader, []); ("target_reader", target_reader, [ ("tsck", 80) ]);
    ("steadier", steadier, []);
    (* W10a: registered (core-native e2e: the RTL against Core_interp, not the old reference's window) *)
    ("hoister", hoister, []); ("drive_holder", drive_holder, []); ("three_sender", three_sender, []) ]

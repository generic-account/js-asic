(* Held-out set 2: DHT22 / AM2302 (dsl/heldout/dht22.ml, its spec notes;
   v1 docs/studies/heldout-2-src/dht22.ml) in the core. Host names: host
   param min_interval (28 bits: 2 words), results rh temp, var polled,
   pin dq (open drain), transaction read; fails Bus_low 0, No_response 1,
   Bad_preamble 2, Checksum 3, Too_soon 4, Bad_bit 5. Sensor: params s_rh
   s_temp s_bad, var low_len, pin sdq, transaction sense.

   Host: the start pulse is segments; the sensor's pulses are read by
   their lengths, each a window of Waits on dq's level (each segment
   within 8 us of its typical: early is a violation, late is one): the
   response 80 + 80 us, the 40 bits' 50 us low and 26 / 70 us high.
   Too_soon: a soft flag's held entry. GAP (core): the interval is the
   host's param (up to 2 s, across idle time between transactions), but a
   held entry's length is the image's constant (a cascade pair reaches
   2 s) and a thread's time is 16 bits within a transaction; the board's
   interval is a constant (DHT22_MIN_INTERVAL_US, default the data
   sheet's 2 s), min_interval is kept as a host name only.

   Sensor: the start pulse's low measured by two stamps; the answer 30 us
   after the release, exactly (At), as segments. *)
open Jscore
open Core
open Lib

let us n = 60 * n
let tol = us 8
let min_interval_us = match Sys.getenv_opt "DHT22_MIN_INTERVAL_US" with Some s -> int_of_string s | None -> 2_000_000

let dht22_host () =
  let dq = pin "dq" in
  proc "dht22_host" [ (dq, `Od) ] (fun () ->
      let _ = Lib_async.param32 "min_interval" in
      let rh = result "rh" 16 and temp = result "temp" 16 in
      let polled = flag "polled" in
      let a = var "a" 16 and b = var "b" 16 and ck = var "ck" 8 and n = var "n" 6 and s = var "s" 8 in
      let hi = is_high dq and lo = is_low dq in
      (* the interval since the last read's start (polled low that long) *)
      let quiet = entry (Sflag polled) ~mode:(Held (us min_interval_us - 1)) (fun a _ _ _ -> not a) in
      (* a segment that the level [ends] ends, typ +- tol long: early or
         late to [bad]; then [k] *)
      let seg ends typ bad = [ Wait ([ (Level ends, Some bad) ], Some (Within (typ - tol), None)); Wait ([ (Level ends, None) ], Some (Within (2 * tol), Some bad)) ] in
      let shift v = [ Set (a, Op (Or, Op (Shl, R a, K 1), Ext (R b, 15, 1))); Set (b, Op (Or, Op (Shl, R b, K 1), Ext (R ck, 7, 1))); Set (ck, Op (Or, Op (Shl, R ck, K 1), K v)) ] in
      [ { tr_name = "read";
          blocks =
            [ { name = "go";
                body =
                  [ Config (dq, Lib_od.seg_coder ()); If (Ev (Level quiet), [], [ End (Some 4) ]); If (Ev (Level lo), [ End (Some 0) ], []);
                    (* restart the interval *)
                    Set (polled, K 1); delay 1; Set (polled, K 0) ]
                  (* T_be 1 ms low, then released; T_go: the sensor's low 10 .. 205 us after the release is read *)
                  @ hold_for dq ~level:`Low (us 1000)
                  @ [ Put (dq, Seg { level = `Released; len = K 0 }, None); Wait ([ (Taken dq, None) ], None); Wait ([ (Level hi, None) ], None); delay (us 10);
                      Wait ([ (Level lo, None) ], Some (Within (us 195), Some "no_resp")) ]
                  @ seg hi (us 80) "bad_pre" @ seg lo (us 80) "bad_pre" @ [ Set (n, K 40) ] };
              (* a bit: low 50, high 26 (0) or 70 (1) *)
              { name = "bit";
                body =
                  seg hi (us 50) "bad_bit"
                  @ [ Wait ([ (Level lo, Some "bad_bit") ], Some (Within (us 26 - tol), None)); Wait ([ (Level lo, Some "b0") ], Some (Within (2 * tol), None));
                      Wait ([ (Level lo, Some "bad_bit") ], Some (Within (us (70 - 26) - (2 * tol)), None)); Wait ([ (Level lo, Some "b1") ], Some (Within (2 * tol), Some "bad_bit")) ] };
              { name = "b0"; body = shift 0 @ [ Goto "next" ] };
              { name = "b1"; body = shift 1 };
              { name = "next"; body = [ Set (n, Op (Sub, R n, K 1)); If (Op (Ne, R n, K 0), [ Goto "bit" ], []); Set (rh, R a); Set (temp, R b);
                Set (s, Op (Add, Op (Add, Ext (R a, 0, 8), Ext (R a, 8, 8)), Op (Add, Ext (R b, 0, 8), Ext (R b, 8, 8)))); If (Op (Ne, R s, R ck), [ End (Some 3) ], []); End None ] };
              { name = "no_resp"; body = [ End (Some 1) ] };
              { name = "bad_pre"; body = [ End (Some 2) ] };
              { name = "bad_bit"; body = [ End (Some 5) ] } ] } ])

let dht22_sensor () =
  let sdq = pin "sdq" in
  proc "dht22_sensor" [ (sdq, `Od) ] (fun () ->
      let s_rh = param "s_rh" 16 and s_temp = param "s_temp" 16 and s_bad = param "s_bad" 1 in
      let low_len = var "low_len" 16 and t = var "t" 16 and d = var "d" 16 and n = var "n" 6 and ck = var "ck" 8 and p = var "p" 2 and r = var "r" 16 in
      let fall = falls sdq and rise = rises sdq in
      let low len = Put (sdq, Seg { level = `Low; len = K len }, None) and rel len = Put (sdq, Seg { level = `Released; len }, None) in
      [ { tr_name = "sense";
          blocks =
            [ { name = "go"; body = [ Config (sdq, Lib_od.seg_coder ()); Lib_misc.after_reset ] };
              { name = "Listen";
                body =
                  Lib.wait_edge fall @ [ Stamp t ] @ Lib.wait_edge rise
                  @ [ Stamp r; Set (low_len, Op (Sub, R r, R t)); If (Op (Ltu, R low_len, K 48_000), [ Goto "Listen" ], []);
                      Set (ck, Op (Add, Op (Add, Ext (R s_rh, 0, 8), Ext (R s_rh, 8, 8)), Op (Add, Ext (R s_temp, 0, 8), Ext (R s_temp, 8, 8))));
                      Set (ck, Op (Add, R ck, R s_bad));
                      Set (d, R s_rh); Set (n, K 16); Set (p, K 0);
                      (* T_go 30 us after the release, exactly *)
                      Set (t, Op (Add, R r, K (us 30))); Put (sdq, Seg { level = `Low; len = K (us 80) }, Some t); rel (K (us 80)) ] };
              { name = "word";
                body =
                  [ low (us 50); If (Ext (R d, 15, 1), [ rel (K (us 70)) ], [ rel (K (us 26)) ]); Set (d, Op (Shl, R d, K 1)); Set (n, Op (Sub, R n, K 1));
                    If (Op (Ne, R n, K 0), [ Goto "word" ], []) ] };
              { name = "word2";
                body =
                  [ If (Op (Eq, R p, K 0), [ Set (p, K 1); Set (d, R s_temp); Set (n, K 16); Goto "word" ], []);
                    If (Op (Eq, R p, K 1), [ Set (p, K 2); Set (d, Op (Shl, R ck, K 8)); Set (n, K 8); Goto "word" ], []);
                    (* T_en, then released: the next start is listened for once the line is ours no more *)
                    low (us 50); rel (K 0); Wait ([ (Taken sdq, None) ], None); Goto "Listen" ] } ] } ])

let all = [ ("dht22_host", dht22_host, []); ("dht22_sensor", dht22_sensor, []) ]

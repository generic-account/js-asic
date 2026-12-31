(* Held-out set 3: the APA102 / SK9822 strip driver
   (docs/studies/heldout-3-src/apa102.ml, its spec notes) in the core.
   Host names: params n_leds sk9822 end_ones, FIFO leds (29 bits: 2
   words, low first), pins ci di, transaction refresh.

   DI on our clock (Clock_out on DI's port, CI its clock, read at the
   rise, idle low; the clock may pause: stretch None): 16-bit words MSB
   first, queued two ahead. A start frame of 32 zeros, one LED frame a
   host word (111 + its 29 bits: the high word's 13 bits under 111, then
   the low word), the SK9822 reset frame (32 zeros), then k end words of
   [end_ones] (k = n / 32 + 1, at least 2: at least 32 and n / 2 bits). *)
open Jscore
open Core
open Lib

let half = try int_of_string (Sys.getenv "APA102_HALF") with Not_found -> 3

let apa102_driver () =
  let ci = pin "ci" and di = pin "di" in
  proc "apa102_driver" [ (ci, `Out); (di, `Out) ] (fun () ->
      let n_leds = param "n_leds" 16 and sk9822 = param "sk9822" 1 and end_ones = param "end_ones" 1 in
      let leds = chan ~depth:64 ~to_host:false "leds" in
      let n = var "n" 16 and k = var "k" 11 and pad = var "pad" 16 and lo = var "lo" 16 and hi = var "hi" 16 in
      let strip = Lib_clocked.line ~data_idle:Low ~idle:false ~stretch:None ~sample:Rise ~t_low:(K half) ~t_high:(K half) ci in
      let put ?last v = Put (di, tx_word ?last v 16, None) in
      [ { tr_name = "refresh";
          blocks =
            [ { name = "init";
                body =
                  [ Config (di, strip); Set (n, R n_leds); Set (k, Op (Add, Op (Shr, R n_leds, K 5), K 1)); If (Op (Ltu, R k, K 2), [ Set (k, K 2) ], []);
                    If (R end_ones, [ Set (pad, K 0xFFFF) ], [ Set (pad, K 0) ]); put (K 0); put (K 0) ] };
              { name = "Frame";
                body =
                  [ If (Op (Eq, R n, K 0), [ Goto "End" ], []); Pop (leds, lo); Pop (leds, hi); put (Op (Or, Ext (R hi, 0, 13), K 0xE000)); put (R lo);
                    Set (n, Op (Sub, R n, K 1)); Goto "Frame" ] };
              { name = "End"; body = [ If (R sk9822, [ put (K 0); put (K 0) ], []) ] };
              { name = "Pad"; body = [ Set (k, Op (Sub, R k, K 1)); If (Op (Eq, R k, K 0), [ Put (di, Lib_clocked.xfer_word ~last:true (R pad) 16, None); Get (di, lo, 16) ], [ put (R pad); Goto "Pad" ]) ] };
              (* the transaction ends with its line: the last word read back *)
              { name = "fin"; body = [ delay half ] } ] } ])

let all = [ ("apa102_driver", apa102_driver, []) ]

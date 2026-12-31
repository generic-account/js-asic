(* Held-out set 4: the HX711 reader (docs/studies/heldout-4-src/hx711.ml,
   its spec notes) in the core. Host names: param extra, FIFO samples
   (24 bits: 2 words, low first), from_host wake, pins sck dout,
   transactions read_one / stream_all / power_down.

   One port: PD_SCK's own pin is the clock (Clock_out, idle low, read at
   the fall: T3 = T4 = 1 us), reading DOUT (read_from). A conversion: DOUT
   low, T1 (0.1 us), the 24 bits MSB first as 8 + 16, then [extra] (1..3)
   clocks more (read and dropped) (the next conversion's gain). *)
open Jscore
open Core
open Lib

let hx711_reader () =
  let sck = pin "sck" and dout = pin "dout" in
  proc "hx711_reader" [ (sck, `Out); (dout, `In) ] (fun () ->
      let extra = param "extra" 2 and samples = chan ~to_host:true ~depth:16 "samples" and wake = chan ~to_host:false "wake" in
      let hi = var "hi" 8 and lo = var "lo" 16 and w = var "w" 1 and x = var "x" 3 in
      let ready = is_low dout in
      let adc = coder ~idle:Low ~msb:true ~read_from:dout (Lib_clocked.clock_out ~idle:false ~stretch:None ~sample:Fall ~t_low:(K 60) ~t_high:(K 60) sck) in
      let rx ?(last = false) n = Word { v = K 0; n; drive = false; read = true; check = `No; rep = false; last; raw = false; alt = false } in
      let conversion =
        [ Wait ([ (Level ready, None) ], None); delay 6; Put (sck, rx (K 8), None); Put (sck, rx (K 16), None);
          (* the extra clocks are a read too: the conversion ends at their
             last fall (DOUT is back high after the 25th rise) *)
          If (R extra ==: K 0, [ Get (sck, hi, 8); Get (sck, lo, 16) ], [ Put (sck, rx ~last:true (R extra), None); Get (sck, hi, 8); Get (sck, lo, 16); Get (sck, x, 3) ]);
          Push (samples, R lo); Push (samples, R hi) ]
      in
      [ { tr_name = "read_one"; blocks = [ { name = "r:go"; body = Config (sck, adc) :: conversion } ] };
        { tr_name = "stream_all"; blocks = [ { name = "s:go"; body = [ Config (sck, adc) ] }; { name = "s:loop"; body = conversion @ [ Goto "s:loop" ] } ] };
        (* PD_SCK (a plain segment line: a Clock_out port drives its clock, not
           its segments) high > 60 us until the host's wake, then low (the old
           rest level): the chip wakes at channel A, gain 128 *)
        { tr_name = "power_down";
          blocks = [ { name = "p:go"; body = [ Config (sck, Lib_clocked.seg_pin ~idle:Low ()); Put (sck, Seg { level = `High; len = K 0 }, None); Pop (wake, w); Put (sck, Seg { level = `Low; len = K 0 }, None); delay 3 ] } ] } ])

let all = [ ("hx711_reader", hx711_reader, []) ]

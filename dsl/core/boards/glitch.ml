(* A pulse on demand, for fault injection (dsl/examples/glitch.ml in the
   core, W10a): wait [delay], then force the pin low for [length] (both in
   engine cycles; the length below 4096), then release it. *)
open Jscore
open Core
open Lib

let glitcher () =
  let pulse_out = pin "pulse_out" in
  proc "glitcher" [ (pulse_out, `Io) ] (fun () ->
      let delay = param "delay" 16 and length = param "length" 16 and t = var "t" 16 in
      [ { tr_name = "pulse";
          blocks =
            [ { name = "go";
                body =
                  [ Config (pulse_out, Lib_clocked.seg_pin ()); Stamp t; Set (t, Op (Add, R t, R delay)); Wait ([], Some (At_t t, None));
                    Put (pulse_out, Seg { level = `Low; len = Op (And, R length, K 0xFFF) (* the port's 12-bit count *) }, None); Lib_clocked.set_level pulse_out `Released; End None ] } ] } ])

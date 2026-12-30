(* dsl/examples/glitch.ml's glitcher with boards.ml uart_proxy's chip copy
   (uo 0 copies ui 0), one process in the core (C1, r5 W3d): the port's
   idle follows the copy's source (Core.coder [follow], tport 7's ifol)
   from load (a load-time Config: no thread spent, the glitcher started
   or not). A pulse: [delay] cycles more of the copy, then the idle Low
   for [length] (a Config), then the following idle again (a Config): no
   items. The source is the pin "pulse_out_from" (Core_interp.placement:
   the program's copy onto pulse_out's pin). delay and length 32 to 32000
   (exact deadlines past a stamp: Window.at_t); else error 1. *)
open Jscore
open Core
open Lib

let glitcher () =
  let po = pin "pulse_out" and src = pin ("pulse_out" ^ Core_interp.copy_from) in
  proc "glitcher" [ (po, `Out); (src, `In) ] (fun () ->
      let delay = param "delay" 16 and length = param "length" 16 and t = var "t" 16 in
      let copy = Config (po, coder ~idle:High ~follow:(is_high src) (rate (K 1) (K 1))) in
      let after r = [ Set (t, Op (Add, R t, R r)); Wait ([], Some (At_t t, None)) ] in
      [ { tr_name = "pulse";
          blocks =
            [ { name = "go";
                body =
                  [ copy ] @ require ~lo:32 ~hi:32000 delay 1 @ require ~lo:32 ~hi:32000 length 1
                  @ [ Stamp t ] @ after delay
                  @ [ Config (po, coder ~idle:Low (rate (K 1) (K 1))) ]
                  @ after length @ [ copy; End None ] } ] } ])

(* dsl/interp/test_ext/t_ext_clock.ml's PS/2-like host (tests
   "ps2_preload", "ps2_pre") in the core: the host's request to send
   (KCLK low 50 cycles, released), then the frame (start 0, the byte LSB
   first, stop 1) on KDAT, clocked by the device's KCLK: changed after
   its fall, read at its rise (Clock_in on KCLK's net). Host names: param
   byte, pins kclk kdat, transactions host_send / host_send_late /
   host_send_pre. ~preload (the old line's): the start bit is on the
   wire as the frame starts (a Clock_in word's first bit); without it the
   frame waits for KCLK's first fall. *)
open Jscore
open Core
open Lib

(* the start bit has no clock of its own (the device starts clocking on
   it, its first fall 10 cycles after it sees it): a low segment to that
   fall, the rest (data, stop) queued behind it, so the port's word takes
   over at the fall, as if the start bit had been read there *)
let frame kdat byte = [ Put (kdat, Seg { level = `Low; len = K 12 }, None) ] @ send ~last:true ~msb:false kdat [ F (byte, 8); C (1, 1) ]

let configs kclk kdat = [ Config (kclk, Lib_od.seg_coder ()); Config (kdat, Lib_od.od_coder (Clock_in { clock = kclk; sample = Rise; hold = 0 })) ]

(* KCLK low 50, released; the frame 5 cycles after the release *)
let request kclk = Lib_od.low_pulse kclk (K 50) @ [ delay 55 ]

let host () =
  let kclk = pin "kclk" and kdat = pin "kdat" in
  proc "ps2_host" [ (kclk, `Od); (kdat, `Od) ] (fun () ->
      let byte = param "byte" 8 in
      let fall = falls kclk in
      [ { tr_name = "host_send"; blocks = [ { name = "s"; body = configs kclk kdat @ request kclk @ frame kdat byte } ] };
        { tr_name = "host_send_late"; blocks = [ { name = "l"; body = configs kclk kdat @ request kclk @ wait_edge fall @ frame kdat byte } ] } ])

let host_pre () =
  let kclk = pin "kclk" and kdat = pin "kdat" in
  proc "ps2_host_pre" [ (kclk, `Od); (kdat, `Od) ] (fun () ->
      let byte = param "byte" 8 in
      [ { tr_name = "host_send_pre"; blocks = [ { name = "p"; body = configs kclk kdat @ frame kdat byte } ] } ])

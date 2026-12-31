(* Held-out set 4: the CPPM decoder (docs/studies/heldout-4-src/cppm.ml,
   its spec notes) in the core. Host names: FIFO frames (20 bits: 2
   words), pin ppm; transaction decode.

   The servo generator (servo_gen, servo_gen6) has no core version: it
   reads the decoder's channel times from %shared registers, and the core
   has no state shared between processes (a process's registers are its
   own; its FIFOs go to the host): set4.md, core gap K1. The decoder keeps
   the channel times in registers of the old names (ch0..ch7), its own. So the board
   runs on the old interpreter alone in the core bench (Dual: a process
   with no core version), and corec reports the decoder.

   The decoder: ppm a port in Edges timing (each rise's exact cycle a
   result; the old form's back-to-back [wait ~elapsed]), the times
   extended to 32 bits by the library's software clock (a sync gap is
   180 000 cycles, a channel up to 131 071: past the 16-bit stamps),
   synced at each edge and at least every 30 000 cycles. *)
open Jscore
open Core
open Lib

let sync_gap = 180_000
let max_ch = 131_071

let cppm_decoder () =
  let ppm = pin "ppm" in
  proc "cppm_decoder" [ (ppm, `In) ] (fun () ->
      let frames = chan ~to_host:true ~depth:16 "frames" in
      let k = Lib_async.clock () in
      let e = Lib_async.var32 "e" and prev = Lib_async.var32 "prev" and gap = Lib_async.var32 "gap" and mx = Lib_async.var32 "mx" in
      let ts = var "ts" 16 and idx = var "idx" 4 in
      let dt = { Lib_async.hi = k.rh; lo = k.rl } in
      (* the old %shared channel times (17 bits: chN, chN#1): the decoder's own registers here *)
      let ch = Array.init 8 (fun i -> let n = Printf.sprintf "ch%d" i in { Lib_async.lo = var n 16; hi = var (Host.name n 1) 1 }) in
      let store = List.init 8 (fun i -> If (R idx ==: K i, [ Set (ch.(i).lo, R k.rl); Set (ch.(i).hi, Ext (R k.rh, 0, 1)) ], [])) in
      [ { tr_name = "decode";
          blocks =
            [ { name = "go";
                body = [ Config (ppm, Lib_misc.edges Rise); Set (idx, K 8) ] @ Lib_async.clock_start k @ Lib_async.copy32 prev k.c @ Lib_async.set32 gap sync_gap @ Lib_async.set32 mx max_ch };
              { name = "wait"; body = [ Wait ([ (Result ppm, Some "edge") ], Some (Within 30_000, None)) ] @ Lib_async.sync k @ [ Goto "wait" ] };
              { name = "edge";
                body =
                  [ Get (ppm, ts, 16) ] @ Lib_async.sync k @ Lib_async.stamp32 k e (R ts) @ Lib_async.sub32 k e prev @ Lib_async.copy32 prev e
                  @ [ Lib_async.if_lt32 dt gap [] [ Set (idx, K 0); Goto "wait" ];
                      If (Op (Ltu, R idx, K 8), [], [ Goto "wait" ]);
                      Lib_async.if_lt32 dt mx [] (Lib_async.copy32 dt mx);
                    ] @ store @ [ Push (frames, R k.rl); Push (frames, Op (Or, Ext (R k.rh, 0, 1), Ext (R idx, 0, 3) <<: 1)); Set (idx, R idx +: K 1); Goto "wait" ] } ] } ])

let all = [ ("cppm_decoder", cppm_decoder, []) ]

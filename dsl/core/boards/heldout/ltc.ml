(* Held-out set 4: the SMPTE LTC reader and its generator (docs/studies/heldout-4-src/ltc.ml,
   its spec notes and decode) in the core. Host names: FIFOs frames (64
   bits: 4 words), info (19 bits: 2 words), tc (64 bits), pins ltc_in
   ltc_out; transactions read_ltc (ltc_reader), generate (ltc_generator).

   Reader: the edges are exact (ltc_in a port in Edges timing: each
   edge's cycle a result; the old [wait ~elapsed] read 2212 for a
   2500-cycle bit on the RTL), extended to 32 bits by the library's
   software clock (Lib_async: a 0.1x half bit is 125 000 cycles, past
   the 16-bit stamps): the thread syncs the clock at each edge and at
   least every 30 000 cycles. Each interval is a half or a whole bit by a
   threshold of 3/4 of the last whole bit (the speed, bit by bit); two
   80-bit shift registers (5 words each) hold the bits in each order; the
   sync word at the end of one says forward, at the start of the other
   backward; a frame is pushed once 80 bits have come since the last sync.
   Generator: biphase mark as a code of the port's coder (Linecoder.mk:
   4 cells a bit; Linecoder.biphase_mark's 2 would be 12500-cycle cells,
   no port phase) on a 6250-cycle cell line: the old form's NRZI
   half-bit cells and 256-entry cell table are gone; bit 27 is the parity
   correction (the 63 others' parity, inverted). *)
open Jscore
open Core
open Lib

let bit_1x = 25_000
let sync = 0xBFFC
let lost = 300_000 (* 5 ms *)

let ltc_reader () =
  let inp = pin "ltc_in" in
  proc "ltc_reader" [ (inp, `In) ] (fun () ->
      let frames = chan ~to_host:true ~depth:16 "frames" and info = chan ~to_host:true ~depth:8 "info" in
      let k = Lib_async.clock () in
      let e = Lib_async.var32 "e" and prev = Lib_async.var32 "prev" and dt = Lib_async.var32 "dt" and thr = Lib_async.var32 "thr" and per = Lib_async.var32 "per" and h1 = Lib_async.var32 "h1" in
      let lostv = Lib_async.var32 "lostv" and ts = var "ts" 16 and half = var "half" 1 and b = var "b" 1 and n = var "n" 7 in
      let f = Array.init 5 (fun i -> var (Printf.sprintf "f%d" i) 16) and r = Array.init 5 (fun i -> var (Printf.sprintf "r%d" i) 16) in
      let reset = Lib_async.set32 per 0 @ [ Set (half, K 0); Set (n, K 0) ] in
      let push_frame ws back =
        List.map (fun w -> Push (frames, R w)) ws @ [ Push (info, R per.lo); Push (info, Op (Or, Op (And, R per.hi, K 3), K (if back then 4 else 0))) ]
      in
      let shift_in =
        (* f := b @ f[79:1]; r := r[78:0] @ b *)
        List.init 4 (fun i -> Set (f.(i), Op (Or, R f.(i) >>: 1, R f.(i + 1) <<: 15)))
        @ [ Set (f.(4), Op (Or, R f.(4) >>: 1, R b <<: 15)) ]
        @ List.init 4 (fun j -> let i = 4 - j in Set (r.(i), Op (Or, R r.(i) <<: 1, R r.(i - 1) >>: 15)))
        @ [ Set (r.(0), Op (Or, R r.(0) <<: 1, R b));
            If (R n <>: K 127, [ Set (n, R n +: K 1) ], []);
            If (R f.(4) ==: K sync,
                [ If (R n ==: K 80, push_frame [ f.(0); f.(1); f.(2); f.(3) ] false, []); Set (n, K 0) ],
                [ If (R r.(0) ==: K sync, [ If (R n ==: K 80, push_frame [ r.(1); r.(2); r.(3); r.(4) ] true, []); Set (n, K 0) ], []) ]);
            Goto "wait" ]
      in
      [ { tr_name = "read_ltc";
          blocks =
            [ { name = "go"; body = [ Config (inp, Lib_misc.edges Both) ] @ Lib_async.clock_start k @ Lib_async.copy32 prev k.c @ Lib_async.set32 lostv lost @ reset };
              (* an edge, or a tick of the clock; no edge for 5 ms: signal lost *)
              { name = "wait"; body = [ Wait ([ (Result inp, Some "edge") ], Some (Within 30_000, None)) ] @ Lib_async.sync k @ Lib_async.sub32 k k.c prev
                @ [ Lib_async.if_lt32 { hi = k.rh; lo = k.rl } lostv [ Goto "wait" ] [] ] @ reset @ Lib_async.copy32 prev k.c @ [ Goto "wait" ] };
              { name = "edge";
                body =
                  [ Get (inp, ts, 16) ] @ Lib_async.sync k @ Lib_async.stamp32 k e (R ts) @ Lib_async.sub32 k e prev
                  @ [ Set (dt.lo, R k.rl); Set (dt.hi, R k.rh) ] @ Lib_async.copy32 prev e
                  (* 3/4 of the last whole bit *)
                  @ Lib_async.copy32 thr per @ Lib_async.shr32 thr 1 @ [ Set (k.rl, R per.lo); Set (k.rh, R per.hi) ]
                  @ Lib_async.shr32 { hi = k.rh; lo = k.rl } 2 @ Lib_async.add32 k thr thr { hi = k.rh; lo = k.rl }
                  @ [ Lib_async.if_lt32 dt thr [ Goto "half" ] [] ;
                      (* a whole bit: a 0; after a lone half, the phase was lost *)
                      If (R half, [ Set (half, K 0); Set (n, K 0) ], []); Set (b, K 0) ] @ Lib_async.copy32 per dt @ shift_in };
              { name = "half";
                body =
                  [ (* the second half of a 1 completes it *)
                    If (R half, [], [ Set (half, K 1) ] @ Lib_async.copy32 h1 dt @ [ Goto "wait" ]); Set (half, K 0); Set (b, K 1) ]
                  @ Lib_async.add32 k per dt h1 @ shift_in } ] } ])

(* biphase mark on 4 cells a bit (each half bit two cells: a 12500-cycle
   cell is no port phase, past 4095 and not a multiple of 16; 6250 is two
   of 3125): the change, a hold, the bit's (a change for a 1), a hold *)
let biphase_mark4 =
  let open Linecoder in
  mk ~dout:true ~ends:0 "biphase mark 4 cells" [| const true 1; const false 2; [| e false true 3; e true true 3 |]; const false 0 |]

let ltc_generator () =
  let out = pin "ltc_out" in
  proc "ltc_generator" [ (out, `Out) ] (fun () ->
      let tc = chan ~to_host:false ~depth:16 "tc" in
      let d = Array.init 4 (fun i -> var (Printf.sprintf "d%d" i) 16) in
      [ { tr_name = "generate";
          blocks =
            [ { name = "go"; body = [ Config (out, coder ~idle:Low ~code:biphase_mark4 (rate (K (bit_1x / 8)) (K (bit_1x / 8)))) ] };
              { name = "frame";
                body =
                  List.map (fun w -> Pop (tc, w)) (Array.to_list d)
                  @ [ (* bit 27 (word 1's bit 11): the 63 others' parity, inverted *)
                      Set (d.(1), Op (And, R d.(1), K 0xF7FF));
                      Set (d.(1), Op (Or, R d.(1), Op (Xor, Par (Op (Xor, Op (Xor, R d.(0), R d.(1)), Op (Xor, R d.(2), R d.(3)))), K 1) <<: 11)) ]
                  @ List.map (fun w -> Put (out, tx_word (R w) 16, None)) (Array.to_list d)
                  @ [ Put (out, tx_word (K sync) 16, None); Goto "frame" ] } ] } ])

let all = [ ("ltc_reader", ltc_reader, []); ("ltc_generator", ltc_generator, []) ]

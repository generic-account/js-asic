(* Cyclesim tests of the condition unit's version 4 structures (hw/src/
   cond.ml §1: the counter cascade, [cascade]; the filtered nets, [netf])
   at the chip's size (12-bit counters, tick 8, filters on entries 0-3),
   each with its token and without it (the version 3 behaviour). The bench
   drives pin_s; a pad change at cycle c is pin_s at c + 2 (test_cond.ml). *)
open! Base
open Hardcaml
module C = Js_asic.Cond

module Bench (P : sig
    val p : C.params
  end) =
struct
  module U = C.Make (P)
  module Sim = Cyclesim.With_interface (U.I) (U.O)

  let p = P.p

  type t =
    { sim : Sim.t
    ; i : Bits.t ref U.I.t
    ; o : Bits.t ref U.O.t
    ; mutable pins : int
    }

  let create () =
    let sim = Sim.create U.create in
    let i = Cyclesim.inputs sim in
    let o = Cyclesim.outputs ~clock_edge:Before sim in
    i.reset := Bits.vdd;
    Cyclesim.cycle sim;
    i.reset := Bits.gnd;
    { sim; i; o; pins = 0 }
  ;;

  let set r w v = r := Bits.of_int ~width:w v

  (* one cycle; the level and lut (net) outputs seen in it *)
  let step ?cmd b =
    set b.i.pin_s p.pins b.pins;
    (match cmd with
     | None -> b.i.wr := Bits.gnd
     | Some (op, k, fld, wd) ->
       b.i.wr := Bits.vdd;
       set b.i.op 2 op;
       set b.i.k 3 k;
       set b.i.fld 3 fld;
       set b.i.wd 16 wd);
    Cyclesim.cycle_check b.sim;
    Cyclesim.cycle_before_clock_edge b.sim;
    let r = Bits.to_int !(b.o.level), Bits.to_int !(b.o.lut) in
    Cyclesim.cycle_at_clock_edge b.sim;
    Cyclesim.cycle_after_clock_edge b.sim;
    r
  ;;

  let cfg b e fld wd = ignore (step b ~cmd:(C.op_cfg, e, fld, wd))
  let clr_cnt b mask = ignore (step b ~cmd:(C.op_clr, 0, 0, mask lsl 8))

  let entry ?(mode = C.m_plain) ?(n = 1) ?(ts = 0) ?(thr = 0) b e a_src =
    cfg b e C.f_src (C.src_word a_src 63);
    cfg b e C.f_lut (C.lut (fun ~a ~a':_ ~b:_ ~b':_ -> a));
    cfg b e C.f_ctl (C.ctl_word ~ts ~mode ~n ());
    cfg b e C.f_thr thr
  ;;

  (* [cycles] cycles from pad time 0; per cycle (level, lut) *)
  let run b ~cycles pads =
    Array.init cycles ~f:(fun k ->
      b.pins <- pads (k - 2);
      step b)
  ;;

  (* the cycles where bit e of (pick tr.(k)) rises *)
  let rises ?(pick = fst) tr e =
    List.filter (List.init (Array.length tr) ~f:Fn.id) ~f:(fun k ->
      let v k = (pick tr.(k) lsr e) land 1 in
      v k = 1 && (k = 0 || v (k - 1) = 0))
  ;;
end

let show name l = Stdio.printf "%s: %s\n" name (String.concat ~sep:" " (List.map l ~f:Int.to_string))

module V4 = Bench (struct
    let p = { C.chip with cascade = true; netf = true }
  end)

module V3 = Bench (struct
    let p = C.chip
  end)

let%expect_test "cascade: e1 (ts 3) counts e0's wraps; held exactly (thr1 * 4096 - thr0) * u0" =
  (* e0 held over pin 2, u = 1, thr 100 (restarts at 100, wraps); e1 held
     over pin 2, ts 3, thr 2: out at the run's (2 * 4096 - 100) = 8092nd
     cycle, pad + 3 + 8092. Then e2/e3 the same with e2 at u = 16, thr
     4000: (4096 - 4000) * 16 = 1536. The pin's run starts at pad 37,
     breaks at 9000 and restarts at 9101 (a restart of both). *)
  let open V4 in
  let b = create () in
  entry b 0 ~mode:C.m_held ~thr:100 (C.src_pin + 2);
  entry b 1 ~mode:C.m_held ~ts:3 ~thr:2 (C.src_pin + 2);
  entry b 2 ~mode:C.m_held ~ts:1 ~thr:4000 (C.src_pin + 2);
  entry b 3 ~mode:C.m_held ~ts:3 ~thr:1 (C.src_pin + 2);
  clr_cnt b 0xF;
  let pads t = (if (t >= 37 && t < 9000) || t >= 9101 then 1 else 0) lsl 2 in
  let tr = run b ~cycles:17400 pads in
  show "e1 (u 1, 8092)" (rises tr 1);
  show "e3 (u 16, 1536)" (rises tr 3);
  [%expect {|
    e1 (u 1, 8092): 8132 17196
    e3 (u 16, 1536): 1576 10640
    |}]
;;

let%expect_test "cascade token absent: ts 3 is u = 256, as ts 2 (version 3)" =
  let open V3 in
  let b = create () in
  entry b 0 ~mode:C.m_held ~thr:100 (C.src_pin + 2);
  entry b 1 ~mode:C.m_held ~ts:3 ~thr:2 (C.src_pin + 2);
  let tr = run b ~cycles:1000 (fun t -> (if t >= 37 then 1 else 0) lsl 2) in
  show "e0 (u 1, 100)" (rises tr 0);
  show "e1 (u 256, 512)" (rises tr 1);
  [%expect {|
    e0 (u 1, 100): 140
    e1 (u 256, 512): 552
    |}]
;;

let%expect_test "netf: a filtered entry's net is f (a 2-cycle spike dropped, pad + 2 + N), N = 1 is L (pad + 2)" =
  (* e0: pin 0, N 3 (the I2C t_SP filter); e1: pin 0, N 1. Pad: high at 20,
     a 2-cycle low spike at 60, low at 100 *)
  let pads t = if t >= 20 && t < 100 && not (t >= 60 && t < 62) then 1 else 0 in
  let go (b, entry, run, rises) =
    entry b 0 ~n:3;
    entry b 1 ~n:1;
    let tr = run b ~cycles:120 pads in
    rises tr
  in
  let r4 =
    go
      ( V4.create ()
      , (fun b e ~n -> V4.entry ~n b e (C.src_pin + 0))
      , V4.run
      , fun tr -> V4.rises ~pick:snd tr )
  in
  show "netf e0" (r4 0);
  show "netf e1" (r4 1);
  let r3 =
    go
      ( V3.create ()
      , (fun b e ~n -> V3.entry ~n b e (C.src_pin + 0))
      , V3.run
      , fun tr -> V3.rises ~pick:snd tr )
  in
  show "v3 e0" (r3 0);
  [%expect {|
    netf e0: 25
    netf e1: 22 64
    v3 e0: 22 64
    |}]
;;

(* Cyclesim tests of the condition unit (hw/src/cond.ml): 8 entries, 2
   sources, 16-bit counters on entries 0-3, stamps and filters (N up to 8)
   on all, 15 pads; sim build.

   The bench drives pin_s directly (the pad delayed by the chip's 2-flop
   synchroniser): [pad p t] in the protocol benches is pin_s (t + 2), so a
   pad change at cycle c shows on pin_s at c + 2 and the spec's latencies
   (cond.ml §2) are checked from the pad. tbase = t.

   1. A reference model written from the spec (§1), random configs and
      stimulus, every output compared every cycle.
   2. Protocols: I2C START/STOP with the 50 ns (3-cycle) filter and spike
      rejection; CAN bus idle (11 recessive bits, held); eth10 carrier
      sense with nested stables; SPI CS edges with stamps; quadrature x4
      counting; count-to; soft flags; a self-holding entry; long held
      times with the tick select (16, 256), exact wherever the run
      starts. *)
open! Base
open Hardcaml
module C = Js_asic.Cond

let p =
  { C.chip with
    cnt_bits = 16
  ; cnt_entries = 4
  ; stamp_entries = 8
  ; filt_entries = 8
  ; pads = 15
  ; silicon = false
  }
;;

module U = C.Make (struct
    let p = p
  end)

module Sim = Cyclesim.With_interface (U.I) (U.O)

type bench =
  { sim : Sim.t
  ; i : Bits.t ref U.I.t
  ; o : Bits.t ref U.O.t
  ; mutable now : int
  ; mutable pins : int
  }

let create () =
  let sim = Sim.create ~config:Cyclesim.Config.trace_all U.create in
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs ~clock_edge:Before sim in
  i.reset := Bits.vdd;
  Cyclesim.cycle sim;
  i.reset := Bits.gnd;
  { sim; i; o; now = 0; pins = 0 }
;;

let get r = Bits.to_int !r
let set r w v = r := Bits.of_int ~width:w v

(* one cycle with the given command (or none); returns the outputs seen in
   that cycle *)
let step ?cmd b =
  set b.i.pin_s p.pins b.pins;
  set b.i.tbase p.tb (b.now land 0xffff);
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
  let r = get b.o.level, get b.o.fired, get b.o.flags in
  Cyclesim.cycle_at_clock_edge b.sim;
  Cyclesim.cycle_after_clock_edge b.sim;
  b.now <- b.now + 1;
  r
;;

let cfg b e fld wd = ignore (step b ~cmd:(C.op_cfg, e, fld, wd))
let clr b ~fired ~cnt = ignore (step b ~cmd:(C.op_clr, 0, 0, fired lor (cnt lsl 8)))
let sflg b ~set ~clear = ignore (step b ~cmd:(C.op_sflg, 0, 0, set lor (clear lsl 8)))

let read b e ~cnt =
  set b.i.rsel 3 e;
  b.i.rcnt := Bits.of_bool cnt;
  Cyclesim.cycle_check b.sim;
  Cyclesim.cycle_before_clock_edge b.sim;
  let v = get b.o.rdata in
  v
;;

let stamp b e = read b e ~cnt:false
let cnt b e = read b e ~cnt:true

(* configure entry e *)
let entry ?(mode = C.m_plain) ?(n = 1) ?(ts = 0) ?(thr = 0) ?(b_src = 63) b e a_src f =
  cfg b e C.f_src (C.src_word a_src b_src);
  cfg b e C.f_lut (C.lut f);
  cfg b e C.f_ctl (C.ctl_word ~ts ~mode ~n ());
  cfg b e C.f_thr thr
;;

let pin k = C.src_pin + k
let ent k = C.src_entry + k
let flg k = C.src_flag + k
let bit x k = (x lsr k) land 1

(* ---------------- 1. reference model ---------------- *)

module Ref = struct
  type entry =
    { mutable sel : int array
    ; mutable lut : int
    ; mutable mode : int
    ; mutable nm1 : int
    ; mutable thr : int
    ; mutable ts : int
    ; mutable pre : int (* the prescaler: f's run since its start, mod 2^tick *)
    ; mutable pv : int array
    ; mutable f : int
    ; mutable hist : int list (* L(t-1), L(t-2), .. since reset *)
    ; mutable cnt : int
    ; mutable out_prev : int
    ; mutable fired : int
    ; mutable stamp : int
    }

  type t =
    { es : entry array
    ; mutable flags : int
    }

  let create () =
    { es =
        Array.init p.entries ~f:(fun _ ->
          { sel = Array.create ~len:2 0
          ; lut = 0
          ; mode = 0
          ; nm1 = 0
          ; thr = 0
          ; ts = 0
          ; pre = 0
          ; pv = Array.create ~len:2 0
          ; f = 0
          ; hist = []
          ; cnt = 0
          ; out_prev = 0
          ; fired = 0
          ; stamp = 0
          })
    ; flags = 0
    }
  ;;

  let maxc = (1 lsl p.cnt_bits) - 1
  let has_cnt e = e < p.cnt_entries

  let out m e =
    let x = m.es.(e) in
    if not (has_cnt e)
    then x.f
    else (
      let ge = if x.cnt >= x.thr then 1 else 0 in
      match x.mode with
      | 0 | 2 -> x.f
      | 1 -> x.f land ge
      | _ -> ge)
  ;;

  (* one cycle: returns level, fired, flags of this cycle, then updates *)
  let step m ~pins ~tbase cmd =
    let outs = Array.init p.entries ~f:(out m) in
    let level = Array.foldi outs ~init:0 ~f:(fun e acc v -> acc lor (v lsl e)) in
    let fired = Array.foldi m.es ~init:0 ~f:(fun e acc x -> acc lor (x.fired lsl e)) in
    let flags = m.flags in
    let src s =
      if s < 24
      then if s < p.pins then bit pins s else 0
      else if s < 32
      then if s - 24 < p.entries then outs.(s - 24) else 0
      else if s < 40
      then bit m.flags (s - 32)
      else 0
    in
    let clr_f, clr_c =
      match cmd with
      | Some (1, _, _, wd) -> wd land 0xff, wd lsr 8
      | _ -> 0, 0
    in
    Array.iteri m.es ~f:(fun e x ->
      let v = Array.init 2 ~f:(fun j -> src x.sel.(j)) in
      let idx = v.(0) lor (x.pv.(0) lsl 1) lor (v.(1) lsl 2) lor (x.pv.(1) lsl 3) in
      let l = bit x.lut idx in
      (* filter: flip if L(t-N+1..t) all differ from f *)
      let n = x.nm1 + 1 in
      let window = l :: List.take x.hist (n - 1) in
      let f' =
        if List.length window = n && List.for_all window ~f:(fun y -> y <> x.f) then l else x.f
      in
      (* the tick: every u-th cycle of f's run (u = 1, 16, 256) *)
      let u = C.tick_unit ~tick:p.tick x.ts in
      let tk = if x.pre % u = u - 1 then 1 else 0 in
      let cnt' =
        if not (has_cnt e)
        then 0
        else (
          match x.mode with
          | 0 -> 0
          | 1 -> if x.f = 1 then min (x.cnt + tk) maxc else 0
          | 2 -> (x.cnt + (x.f land tk)) land maxc
          | _ -> min (x.cnt + (x.f land tk)) maxc)
      in
      let ctlw =
        match cmd with
        | Some (0, k, fld, _) -> k = e && fld = C.f_ctl
        | _ -> false
      in
      let zero = bit clr_c e = 1 || ctlw in
      let cnt' = if zero then 0 else cnt' in
      x.pre <- (if zero || x.f = 0 then 0 else (x.pre + 1) % (1 lsl p.tick));
      let rise = outs.(e) land (1 - x.out_prev) in
      x.fired <- rise lor (x.fired land (1 - bit clr_f e));
      if rise = 1 then x.stamp <- tbase;
      x.out_prev <- outs.(e);
      x.pv <- v;
      x.f <- f';
      x.cnt <- cnt';
      x.hist <- List.take (l :: x.hist) 8);
    (match cmd with
     | Some (0, k, fld, wd) when k < p.entries ->
       let x = m.es.(k) in
       if fld = 0
       then (
         x.sel.(0) <- wd land 63;
         x.sel.(1) <- (wd lsr 6) land 63)
       else if fld = 1
       then x.lut <- wd
       else if fld = 2
       then (
         if has_cnt k then x.mode <- wd land 3;
         if has_cnt k then x.ts <- (wd lsr 5) land 3;
         x.nm1 <- (wd lsr 2) land 7)
       else if fld = 3 && has_cnt k
       then x.thr <- wd land maxc
     | Some (2, _, _, wd) -> m.flags <- (wd land 0xff) lor (m.flags land lnot (wd lsr 8)) land 0xff
     | _ -> ());
    level, fired, flags
  ;;

  let read m e ~cnt =
    if e >= p.entries then 0 else if cnt then if has_cnt e then m.es.(e).cnt else 0 else m.es.(e).stamp
  ;;
end

let%expect_test "random configs and stimulus: every output equals the spec's reference model" =
  let rng = Random.State.make [| 7 |] in
  let mism = ref 0 in
  let total = ref 0 in
  for run = 0 to 39 do
    let b = create () in
    let m = Ref.create () in
    let cycles = 3000 in
    let pin_rate = 1 + Random.State.int rng 6 in
    for _ = 1 to cycles do
      (* pins: few active, slow or fast toggling *)
      if Random.State.int rng pin_rate = 0
      then b.pins <- b.pins lxor (1 lsl Random.State.int rng 4);
      let r = Random.State.int rng 100 in
      let cmd =
        if r < 4
        then (
          let fld = Random.State.int rng 5 in
          let wd =
            if fld = 0
            then (
              (* sources: pins 0-3, entries, flags 0-1, sometimes junk *)
              let sel () =
                match Random.State.int rng 4 with
                | 0 -> Random.State.int rng 4
                | 1 -> 24 + Random.State.int rng 8
                | 2 -> 32 + Random.State.int rng 2
                | _ -> Random.State.int rng 64
              in
              C.src_word (sel ()) (sel ()) lor (Random.State.int rng 16 lsl 12))
            else if fld = 3
            then Random.State.int rng (if Random.State.bool rng then 8 else 65536)
            else Random.State.int rng 65536
          in
          Some (C.op_cfg, Random.State.int rng 8, fld, wd))
        else if r < 6
        then Some (C.op_clr, 0, 0, Random.State.int rng 65536)
        else if r < 8
        then Some (C.op_sflg, 0, 0, Random.State.int rng 65536)
        else if r < 9
        then Some (3, 0, 0, Random.State.int rng 65536)
        else None
      in
      let tbase = b.now land 0xffff in
      let pins = b.pins in
      let e = Random.State.int rng 8 and c = Random.State.bool rng in
      let got_r = read b e ~cnt:c in
      let exp_r = Ref.read m e ~cnt:c in
      let got = step b ?cmd in
      let exp = Ref.step m ~pins ~tbase cmd in
      Int.incr total;
      if not (Poly.equal got exp && got_r = exp_r)
      then (
        if !mism < 5
        then (
          let l, f, fl = got
          and l', f', fl' = exp in
          Stdio.printf
            "run %d cycle %d: level %x/%x fired %x/%x flags %x/%x rdata %x/%x\n"
            run
            b.now
            l
            l'
            f
            f'
            fl
            fl'
            got_r
            exp_r);
        Int.incr mism)
    done
  done;
  Stdio.printf "%d cycles, %d mismatches\n" !total !mism;
  [%expect {| 120000 cycles, 0 mismatches |}]
;;

(* ---------------- 2. protocols ---------------- *)

(* drive a pad waveform: [pads t] = pin bits seen on the pad at cycle t, so
   pin_s at cycle t is pads (t - 2). Returns per cycle (level, fired). *)
let run b ~cycles pads =
  let acc = ref [] in
  for k = 0 to cycles - 1 do
    b.pins <- pads (k - 2);
    let l, f, _ = step b in
    acc := (k, l, f) :: !acc
  done;
  List.rev !acc
;;

(* cycles (relative) at which bit e of level rises *)
let rises tr e =
  List.filter_map tr ~f:(fun (k, l, _) ->
    if bit l e = 1
    then (
      let prev = List.find tr ~f:(fun (k', _, _) -> k' = k - 1) in
      match prev with
      | Some (_, l', _) when bit l' e = 1 -> None
      | _ -> Some k)
    else None)
;;

let show name l = Stdio.printf "%s: %s\n" name (String.concat ~sep:" " (List.map l ~f:Int.to_string))

let%expect_test "I2C START / STOP, 3-cycle (50 ns) filter: exact cycles, a 2-cycle spike rejected" =
  let b = create () in
  let sda = 0
  and scl = 1 in
  (* e0 = SDA filtered, e1 = SCL filtered, e2 = START, e3 = STOP *)
  entry b 0 ~n:3 (pin sda) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  entry b 1 ~n:3 (pin scl) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  entry b 2 (ent 0) ~b_src:(ent 1) (fun ~a ~a' ~b ~b':_ -> (not a) && a' && b);
  entry b 3 (ent 0) ~b_src:(ent 1) (fun ~a ~a' ~b ~b':_ -> a && (not a') && b);
  (* idle high; START at pad 20 (SDA falls, SCL high); SCL low at 40;
     a data bit; a 2-cycle SDA spike while SCL high at 100 (rejected);
     STOP: SDA rises at 150 with SCL high *)
  let pads t =
    let sda =
      if t < 20 then 1
      else if t < 60 then 0
      else if t < 90 then 0
      else if t >= 100 && t < 102 then 1
      else if t < 150 then 0
      else 1
    in
    let scl = if t < 40 then 1 else if t < 80 then 0 else 1 in
    sda lor (scl lsl 1)
  in
  b.pins <- 3;
  for _ = 1 to 5 do
    ignore (step b)
  done;
  let t0 = b.now in
  let tr = run b ~cycles:200 pads in
  show "START level rises" (rises tr 2);
  show "STOP level rises" (rises tr 3);
  Stdio.printf "START stamp - t0 = %d, STOP stamp - t0 = %d\n" (stamp b 2 - t0) (stamp b 3 - t0);
  let _, _, f = List.last_exn tr in
  Stdio.printf "fired = %x\n" f;
  (* latency: pad 20 -> pin_s 22 -> e0 = 22 + 3 = 25 -> e2 sees the
     fall at 25, f at 26 *)
  [%expect
    {|
    START level rises: 26
    STOP level rises: 156
    START stamp - t0 = 26, STOP stamp - t0 = 156
    fired = f
    |}]
;;

let%expect_test "I2C START without a filter: one entry, pad + 3" =
  let b = create () in
  entry b 0 (pin 0) ~b_src:(pin 1) (fun ~a ~a' ~b ~b':_ -> (not a) && a' && b);
  b.pins <- 3;
  ignore (step b);
  let tr = run b ~cycles:40 (fun t -> if t < 10 then 3 else 2) in
  show "START" (rises tr 0);
  [%expect {| START: 13 |}]
;;

let%expect_test "CAN bus idle: 11 recessive bits (P = 12), held; exact from the last dominant edge" =
  let b = create () in
  let pp = 12 in
  (* RX recessive = 1; held for 11 P cycles of f *)
  entry b 0 ~mode:C.m_held ~thr:((11 * pp) - 1) (pin 4) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  (* a frame's tail: dominant bits until pad 100, then recessive; a
     dominant glitch bit at 150 restarts the count *)
  let pads t =
    let rx = if t < 100 then (if t / pp % 2 = 0 then 0 else 1) else if t >= 150 && t < 150 + pp then 0 else 1 in
    rx lsl 4
  in
  let tr = run b ~cycles:400 pads in
  show "idle rises" (rises tr 0);
  (* recessive from pad 150 + 12 = 162: pin_s 164, f 165, out after 11 P - 1
     more: 165 + 131 = 296 = 162 + 2 + 1 + 131: pad + 11 P + 2 *)
  Stdio.printf "fired %d, stamp - start %d\n" (bit (let _, _, f = List.last_exn tr in f) 0) (stamp b 0 - (b.now - 400));
  [%expect {|
    idle rises: 296
    fired 1, stamp - start 296
    |}]
;;

let%expect_test "eth10 carrier sense (scaled): stable in stable, latencies static" =
  let b = create () in
  let rd = 5 in
  (* carrier_lost = stable rd high 12 | stable rd low 12 (e0, e1, held 11);
     busy = stable ~lost for 27 (e2: held over ~(e0|e1)); quiet = stable lost
     for 60 (e3, scaled from 576) *)
  entry b 0 ~mode:C.m_held ~thr:11 (pin rd) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  entry b 1 ~mode:C.m_held ~thr:11 (pin rd) (fun ~a ~a':_ ~b:_ ~b':_ -> not a);
  entry b 2 ~mode:C.m_held ~thr:26 (ent 0) ~b_src:(ent 1) (fun ~a ~a':_ ~b ~b':_ -> not (a || b));
  entry b 3 ~mode:C.m_held ~thr:59 (ent 0) ~b_src:(ent 1) (fun ~a ~a':_ ~b ~b':_ -> a || b);
  (* idle high; Manchester activity (toggle every 3) from 100 to 200; idle *)
  let pads t = (if t >= 100 && t < 200 then (t / 3) % 2 else 1) lsl rd in
  let tr = run b ~cycles:400 pads in
  show "lost (e0|e1) high" (rises tr 0);
  show "busy" (rises tr 2);
  show "quiet" (rises tr 3);
  (* e0 from reset: pin_s 1 at 0, f 1, + 11 = 12; quiet 12 + 1 + 59 = 72.
     First low at pad 102 (pin_s 104): e0's f and out fall at 105; busy:
     ~(e0|e1) L 105, f 106, + 26 = 132 = pad + 2 + 1 (e0) + 1 (hop) + 26.
     Idle again from pad 200: e0 at 200 + 2 + 1 + 11 = 214; quiet 214 + 1 +
     59 = 274. *)
  [%expect {|
    lost (e0|e1) high: 12 214
    busy: 132
    quiet: 72 274
    |}]
;;

let%expect_test "SPI target CS: begin / end on the edges, stamps" =
  let b = create () in
  entry b 4 (pin 6) (fun ~a ~a' ~b:_ ~b':_ -> (not a) && a');
  entry b 5 (pin 6) (fun ~a ~a' ~b:_ ~b':_ -> a && not a');
  let pads t = (if t >= 30 && t < 90 then 0 else 1) lsl 6 in
  b.pins <- 1 lsl 6;
  ignore (step b);
  let t0 = b.now in
  let tr = run b ~cycles:120 pads in
  let _, _, f = List.last_exn tr in
  Stdio.printf "fired %x begin %d end %d\n" f (stamp b 4 - t0) (stamp b 5 - t0);
  clr b ~fired:0x10 ~cnt:0;
  let _, f, _ = step b in
  Stdio.printf "after CLR of entry 4: fired %x\n" f;
  [%expect {|
    fired 30 begin 33 end 93
    after CLR of entry 4: fired 20
    |}]
;;

let%expect_test "quadrature x4: up and down counters, position = up - down, steps every cycle" =
  let b = create () in
  (* a = A, b = B *)
  let pa = 8
  and pb = 9 in
  let gray = [| 0; 1; 3; 2 |] (* (A, B) = bit0, bit1: 00 10 11 01 *) in
  let pos_of ab = Array.findi_exn gray ~f:(fun _ g -> g = ab) |> fst in
  let st x y = Bool.to_int x lor (Bool.to_int y lsl 1) in
  let up ~a ~a' ~b ~b' = (pos_of (st a' b') + 1) % 4 = pos_of (st a b) in
  let dn ~a ~a' ~b ~b' = (pos_of (st a b) + 1) % 4 = pos_of (st a' b') in
  entry b 0 ~mode:C.m_count (pin pa) ~b_src:(pin pb) up;
  entry b 1 ~mode:C.m_count (pin pa) ~b_src:(pin pb) dn;
  clr b ~fired:0 ~cnt:3;
  let rng = Random.State.make [| 3 |] in
  let pos = ref 0 in
  for _ = 1 to 5000 do
    (match Random.State.int rng 4 with
     | 0 -> Int.incr pos
     | 1 -> Int.decr pos
     | _ -> ());
    b.pins <- gray.(!pos % 4) lsl pa;
    ignore (step b)
  done;
  for _ = 1 to 3 do
    ignore (step b)
  done;
  let c = (cnt b 0 - cnt b 1) land 0xffff in
  let c = if c >= 0x8000 then c - 0x10000 else c in
  Stdio.printf "position %d, counted %d\n" !pos c;
  [%expect {| position 95, counted 95 |}]
;;

let%expect_test "count-to: fire after the 8th SCL rise (a byte); CLR rearms" =
  let b = create () in
  entry b 2 ~mode:C.m_count_to ~thr:8 (pin 1) (fun ~a ~a' ~b:_ ~b':_ -> a && not a');
  let pads t = (if t >= 10 && (t - 10) / 5 % 2 = 1 then 1 else 0) lsl 1 in
  let tr = run b ~cycles:120 pads in
  show "byte" (rises tr 2);
  Stdio.printf "cnt %d\n" (cnt b 2);
  (* the 8th rise at pad 10 + 15 x 5 = 85, pin_s 87, f 88, cnt 8 at 89 *)
  clr b ~fired:4 ~cnt:4;
  let l, f, _ = step b in
  Stdio.printf "after CLR: level %d fired %d cnt %d\n" (bit l 2) (bit f 2) (cnt b 2);
  [%expect {|
    byte: 89
    cnt 11
    after CLR: level 0 fired 0 cnt 0
    |}]
;;

let%expect_test "soft flags as sources; a toggle (self-feedback): pin 0 divided by 2" =
  let b = create () in
  entry b 6 (flg 3) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  entry b 7 (pin 0) ~b_src:(ent 7) (fun ~a ~a' ~b ~b':_ -> Bool.( <> ) b (a && not a'));
  let show_l tag =
    let l, _, fl = step b in
    Stdio.printf "%s: flags %x, e6 %d, e7 %d\n" tag fl (bit l 6) (bit l 7)
  in
  show_l "start";
  sflg b ~set:8 ~clear:0;
  show_l "flag 3 set (seen next cycle)";
  show_l "e6 follows";
  sflg b ~set:1 ~clear:8;
  show_l "flag 3 cleared, flag 0 set";
  show_l "e6 off";
  let tr = run b ~cycles:60 (fun t -> if t >= 0 && t / 5 % 2 = 1 then 1 else 0) in
  show "e7 rises (one per 2 pin rises)" (rises tr 7);
  (* pin 0 rises at pads 5, 15, 25, ..: pin_s 7, 17, ..; e7 toggles a
     cycle later *)
  [%expect {|
    start: flags 0, e6 0, e7 0
    flag 3 set (seen next cycle): flags 8, e6 0, e7 0
    e6 follows: flags 8, e6 1, e7 0
    flag 3 cleared, flag 0 set: flags 1, e6 1, e7 0
    e6 off: flags 1, e6 0, e7 0
    e7 rises (one per 2 pin rises): 8 28 48
    |}]
;;

let%expect_test "held with the tick select: exact thr * u, wherever the run starts" =
  (* e0: held over pin 2, u = 16, thr 10 (160 cycles); e1: u = 256, thr 4
     (1024); e2: u = 1, thr 160 (the same held time as e0). Runs of the pin
     start at pads 37, 1301 (a restart: the pin falls at 1200), so both
     prescaler phases are arbitrary; out = pad + 2 + 1 + thr * u *)
  let b = create () in
  entry b 0 ~mode:C.m_held ~ts:1 ~thr:10 (pin 2) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  entry b 1 ~mode:C.m_held ~ts:2 ~thr:4 (pin 2) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  entry b 2 ~mode:C.m_held ~thr:160 (pin 2) (fun ~a ~a':_ ~b:_ ~b':_ -> a);
  let pads t = (if (t >= 37 && t < 1200) || t >= 1301 then 1 else 0) lsl 2 in
  let tr = run b ~cycles:2600 pads in
  show "u 16 thr 10" (rises tr 0);
  show "u 256 thr 4" (rises tr 1);
  show "u 1 thr 160" (rises tr 2);
  Stdio.printf "cnt e0 %d e1 %d\n" (cnt b 0) (cnt b 1);
  (* the run restarts on a CLR of the counter while f stays 1 *)
  clr b ~fired:0 ~cnt:1;
  let tr = run b ~cycles:200 (fun _ -> 1 lsl 2) in
  show "u 16 after a CLR (its cycle is -1)" (rises tr 0);
  [%expect {|
    u 16 thr 10: 200 1464
    u 256 thr 4: 1064 2328
    u 1 thr 160: 200 1464
    cnt e0 81 e1 5
    u 16 after a CLR (its cycle is -1): 160
    |}]
;;

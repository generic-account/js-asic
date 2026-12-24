(* Cyclesim tests of the timed port (hw/src/tport.ml): exact pin edges in
   every mode, against waveforms computed here from the spec's formulas.

   The bench: [pad t] is the wire in cycle t: our drive (pin_o when
   pin_oe, or always for a push-pull output port) wired with the other
   side's [other t] (open-drain: AND; push-pull: ours when we drive, else
   the other side's). The port sees pin_s t = pad (t - 2) (the chip's
   2-flop synchronizer) and net k t = [net k (t - 2)]. [tbase] = t. *)
open! Base
open Hardcaml
module Tp = Js_asic.Tport

module Bench (P : sig
    val p : Tp.params
  end) =
struct
  module T = Tp.Make (P)
  module Sim = Cyclesim.With_interface (T.I) (T.O)

  type t =
    { sim : Sim.t
    ; i : Bits.t ref T.I.t
    ; o : Bits.t ref T.O.t
    ; oa : Bits.t ref T.O.t (* after the edge: register-only outputs of the next cycle *)
    ; mutable now : int
    ; pads : (int, int) Hashtbl.t (* cycle -> wire level *)
    ; ours : (int, int * int) Hashtbl.t (* cycle -> pin_o, pin_oe *)
    ; fls : (int, int) Hashtbl.t (* cycle -> flags *)
    ; lanes_o : (int, int) Hashtbl.t (* cycle -> io3..io0 driven *)
    ; mutable other : int -> int (* the other side's level (1 = released) *)
    ; mutable od : bool (* wired-AND *)
    ; mutable nets : int -> int -> int (* net k at cycle t (before sync) *)
    ; mutable lanes_in : int -> int (* io3..io1 at cycle t (3 bits) *)
    ; mutable bus : unit -> unit (* sets this cycle's bus inputs *)
    }

  let create () =
    let sim = Sim.create T.create in
    let h =
      { sim
      ; i = Cyclesim.inputs sim
      ; o = Cyclesim.outputs ~clock_edge:Before sim
      ; oa = Cyclesim.outputs sim
      ; now = 0
      ; pads = Hashtbl.create (module Int)
      ; ours = Hashtbl.create (module Int)
      ; fls = Hashtbl.create (module Int)
      ; lanes_o = Hashtbl.create (module Int)
      ; other = (fun _ -> 1)
      ; od = false
      ; nets = (fun _ _ -> 0)
      ; lanes_in = (fun _ -> 0)
      ; bus = (fun () -> ())
      }
    in
    h.i.reset := Bits.vdd;
    Cyclesim.cycle sim;
    h.i.reset := Bits.gnd;
    h
  ;;

  let pad h t = Option.value (Hashtbl.find h.pads t) ~default:1
  let set (r : Bits.t ref) w v = r := Bits.of_int ~width:w v

  (* one cycle; the bus inputs are those set by [bus] (cleared after) *)
  let step h =
    let t = h.now in
    set h.i.pin_s 1 (pad h (t - 2));
    set h.i.tbase 16 (t land 0xffff);
    let nw = Bits.width !(h.i.nets) in
    set h.i.nets nw (List.fold (List.init nw ~f:Fn.id) ~init:0 ~f:(fun acc k ->
      acc lor (h.nets k (t - 2) lsl k)));
    set h.i.lane_s 3 (h.lanes_in (t - 2));
    h.bus ();
    Cyclesim.cycle h.sim;
    let po = Bits.to_int !(h.o.pin_o)
    and oe = Bits.to_int !(h.o.pin_oe) in
    Hashtbl.set h.ours ~key:t ~data:(po, oe);
    Hashtbl.set h.fls ~key:t ~data:(Bits.to_int !(h.o.flags));
    Hashtbl.set h.lanes_o ~key:t ~data:((Bits.to_int !(h.o.lane_o) lsl 1) lor po);
    let ot = h.other t in
    let v =
      if h.od then (if oe = 1 then 0 else 1) land ot else if oe = 1 then po else ot
    in
    Hashtbl.set h.pads ~key:t ~data:v;
    h.i.wr := Bits.gnd;
    h.i.rd := Bits.gnd;
    h.bus <- (fun () -> ());
    h.now <- t + 1
  ;;

  let steps h k = for _ = 1 to k do step h done
  let until h t = while h.now < t do step h done

  (* bus writes, one per cycle; each returns the cycle it was issued in *)
  let write h ~op ~f ~wd =
    let t = h.now in
    h.bus
    <- (fun () ->
         h.i.wr := Bits.vdd;
         set h.i.op 2 op;
         set h.i.f 9 f;
         set h.i.wd 16 wd);
    step h;
    (* the delayed copies (used by the silicon latches only) *)
    set h.i.f_q 9 f;
    set h.i.wd_q 16 wd;
    t
  ;;

  let mode_bits l = List.fold l ~init:0 ~f:(fun acc (k, v) -> acc lor (v lsl k))
  let cfg h ~mode ~a ~b =
    ignore (write h ~op:Tp.op_cfg ~f:Tp.r_mode ~wd:(mode_bits mode) : int);
    ignore (write h ~op:Tp.op_cfg ~f:Tp.r_a ~wd:a : int);
    ignore (write h ~op:Tp.op_cfg ~f:Tp.r_b ~wd:b : int)
  ;;

  let stop h = write h ~op:Tp.op_stop ~f:0 ~wd:0
  let clr h = ignore (write h ~op:Tp.op_clr ~f:0xf ~wd:0 : int)

  let item ?(tx = false) ?(keep = false) ?(last = false) ?(rep = false) ?(seg = false) h ~n data =
    let b x k = if x then 1 lsl k else 0 in
    let f =
      ((n - 1) land 0xf)
      lor b tx Tp.f_tx
      lor b keep Tp.f_keep
      lor b last Tp.f_last
      lor b rep Tp.f_rep
      lor b seg Tp.f_seg
    in
    write h ~op:Tp.op_item ~f ~wd:data
  ;;

  (* a segment: level (drive, lvl) for dur cycles *)
  let seg ?(last = false) h ~drive ~lvl dur = item h ~seg:true ~tx:drive ~keep:(lvl = 1) ~last ~n:1 dur

  (* wait for txr, then the item *)
  let when_ready h =
    while Bits.to_int !(h.oa.txr) = 0 do
      step h
    done
  ;;

  (* outputs of the cycle about to run (registers only): peek by a cycle
     with no inputs is not possible, so read the last cycle's values *)
  (* register outputs in the cycle about to run (now) *)
  let flags h = Bits.to_int !(h.oa.flags)
  let rxv h = Bits.to_int !(h.oa.rxv)
  let q h = Bits.to_int !(h.oa.q)

  (* read the result: rd in this cycle, q as seen in it *)
  let read h =
    let t = h.now
    and v = q h in
    h.bus <- (fun () -> h.i.rd := Bits.vdd);
    step h;
    t, v
  ;;

  (* run until rxv (seen in a cycle), then read in the next *)
  let next_result ?(limit = 10_000) h =
    let t0 = h.now in
    while rxv h = 0 do
      if h.now - t0 > limit then failwith "no result";
      step h
    done;
    read h
  ;;

  let ours_o h t = fst (Hashtbl.find_exn h.ours t)
  let flags_at h t = Hashtbl.find_exn h.fls t
  let lanes_at h t = Hashtbl.find_exn h.lanes_o t

  (* the first cycle in [lo, hi) where f holds *)
  let first f ~lo ~hi = List.find (List.range lo hi) ~f
  let ours_oe h t = snd (Hashtbl.find_exn h.ours t)

  (* the cycles in [lo, hi) where f changes, with the new value *)
  let changes f ~lo ~hi =
    List.filter_map (List.range (lo + 1) hi) ~f:(fun t ->
      if f t <> f (t - 1) then Some (t, f t) else None)
  ;;

  let show_changes l =
    Stdio.print_endline
      (String.concat ~sep:" " (List.map l ~f:(fun (t, v) -> Printf.sprintf "%d:%d" t v)))
  ;;

  (* check a wire against an expected level per cycle *)
  let expect_wave ?(name = "wave") h ~lo ~hi ~what f =
    let bad =
      List.filter (List.range lo hi) ~f:(fun t -> what h t <> f t)
    in
    match bad with
    | [] -> Stdio.printf "%s ok (cycles %d..%d)\n" name lo (hi - 1)
    | _ ->
      Stdio.printf
        "%s: %d bad cycles: %s\n"
        name
        (List.length bad)
        (String.concat
           ~sep:" "
           (List.map (List.take bad 8) ~f:(fun t ->
              Printf.sprintf "%d(got %d want %d)" t (what h t) (f t))))
  ;;
end

let bits_lsb v n = List.init n ~f:(fun k -> (v lsr k) land 1)

module B = Bench (struct
    let p = Tp.default
  end)

open Tp

(* ---------------------------------------------------------------- *)

let%expect_test "send at period P: bit i on the pin from w + 3 + i P; back to back; idle after the last" =
  let h = B.create () in
  let a = 4
  and b = 6 in
  let p = a + b in
  B.cfg h ~mode:[ m_idle_lvl, 1; m_idle_drv, 1 ] ~a ~b;
  ignore (B.stop h : int) (* rest: idle level *);
  B.steps h 3;
  let w0 = B.item h ~tx:true ~n:8 0xB2 in
  B.when_ready h;
  let w1 = B.item h ~tx:true ~last:true ~n:5 0x0D in
  B.steps h (14 * p);
  let s = w0 + 3 in
  let want t =
    if t < s
    then 1
    else (
      let i = (t - s) / p in
      if i < 8 then List.nth_exn (bits_lsb 0xB2 8) i
      else if i < 13 then List.nth_exn (bits_lsb 0x0D 5) (i - 8)
      else 1)
  in
  B.expect_wave h ~lo:(w0 - 1) ~hi:h.now ~what:B.ours_o want;
  B.expect_wave h ~lo:(w0 + 3) ~hi:h.now ~what:B.ours_oe (fun _ -> 1);
  Stdio.printf "w1 issued %d cycles after w0; flags %d\n" (w1 - w0) (B.flags h);
  B.show_changes (B.changes (B.ours_o h) ~lo:(w0 - 1) ~hi:h.now);
  [%expect {|
    wave ok (cycles 6..149)
    wave ok (cycles 10..149)
    w1 issued 2 cycles after w0; flags 0
    10:0 20:1 30:0 50:1 70:0 80:1 100:0 110:1 130:0 140:1
    |}]
;;

(* the other side's NRZ wave: bit j of [bits] on [o + j p, o + (j+1) p),
   [idle] outside *)
let nrz ?(idle = 1) ~o ~p bits t =
  if t < o then idle else (match List.nth bits ((t - o) / p) with Some v -> v | None -> idle)
;;

let bytes_lsb l = List.concat_map l ~f:(fun v -> bits_lsb v 8)

(* the results of the next [k] words: (cycle first seen in rxv, q) *)
let results h k =
  let l = ref [] in
  for _ = 1 to k do
    while B.rxv h = 0 do
      B.step h
    done;
    l := B.read h :: !l
  done;
  List.rev !l
;;

let show_results l =
  Stdio.print_endline
    (String.concat ~sep:" " (List.map l ~f:(fun (t, v) -> Printf.sprintf "%d:%04x" t v)))
;;

let%expect_test "receive at period P: reads at w + 2 + a + i P; words back to back, in the top n bits" =
  let h = B.create () in
  let a = 5
  and b = 5 in
  let p = a + b in
  B.cfg h ~mode:[] ~a ~b;
  let w = B.item h ~keep:true ~rep:true ~n:8 0 in
  (* reads at r_i = w + 2 + a + i p see pad (r_i - 2): bit i spans
     [w + i p, w + (i+1) p), so the read is in its middle *)
  h.other <- nrz ~o:w ~p (bytes_lsb [ 0x3C; 0xA7; 0x51 ]);
  let r = results h 3 in
  show_results r;
  let last_read j = w + 2 + a + (((8 * j) + 7) * p) in
  Stdio.printf
    "seen at last read + 1: %b\n"
    (List.for_all2_exn r [ 0; 1; 2 ] ~f:(fun (t, _) j -> t = last_read j + 1));
  ignore (B.stop h : int);
  Stdio.printf "flags %d\n" (B.flags h);
  [%expect {|
    81:3c00 161:a73c 241:51a7
    seen at last read + 1: true
    flags 0
    |}]
;;

let%expect_test "overrun: a result not read by the next word's last read is dropped, flag set" =
  let h = B.create () in
  B.cfg h ~mode:[] ~a:2 ~b:2;
  let w = B.item h ~keep:true ~rep:true ~n:4 0 in
  h.other <- nrz ~o:w ~p:4 (bits_lsb 0x5A 8 @ bits_lsb 0x3 4);
  B.steps h 60;
  Stdio.printf "flags %d rxv %d q %04x\n" (B.flags h) (B.rxv h) (B.q h);
  let _, v = B.read h in
  B.steps h 20;
  Stdio.printf "after read: %04x; next q %04x rxv %d\n" v (B.q h) (B.rxv h);
  B.clr h;
  B.step h;
  Stdio.printf "cleared: flags %d\n" (B.flags h);
  [%expect {|
    flags 2 rxv 1 q a000
    after read: a000; next q f35a rxv 1
    cleared: flags 0
    |}]
;;

let%expect_test "underrun: a non-last item with no successor by its E_change: flag, idle; last: none" =
  let h = B.create () in
  let p = 6 in
  B.cfg h ~mode:[ m_idle_lvl, 1; m_idle_drv, 1 ] ~a:3 ~b:3;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~n:4 0x0 in
  let s = w + 3 in
  B.until h (s + (4 * p) - 1);
  Stdio.printf "before the due change: flags %d\n" (B.flags h);
  B.step h;
  B.step h;
  Stdio.printf "after: flags %d, pin %d from %d\n" (B.flags h) (B.ours_o h (s + (4 * p))) (s + (4 * p));
  B.clr h;
  (* a successor written 2 cycles before its E_change is in time *)
  let w = B.item h ~tx:true ~n:4 0x0 in
  let c = w + 2 + (4 * p) in
  B.until h (c - 2);
  ignore (B.item h ~tx:true ~last:true ~n:2 0x0 : int);
  B.steps h (4 * p);
  Stdio.printf "in time: flags %d\n" (B.flags h);
  B.show_changes (B.changes (B.ours_o h) ~lo:(w - 1) ~hi:h.now);
  (* one cycle later is late *)
  let w = B.item h ~tx:true ~n:4 0x0 in
  let c = w + 2 + (4 * p) in
  B.until h (c - 1);
  ignore (B.item h ~tx:true ~last:true ~n:2 0x0 : int);
  B.steps h (4 * p);
  Stdio.printf "late by one: flags %d\n" (B.flags h);
  [%expect {|
    before the due change: flags 0
    after: flags 1, pin 1 from 31
    in time: flags 0
    36:0 72:1
    late by one: flags 1
    |}]
;;

(* ---------------- clocked by a net (SPI target) ---------------- *)

(* the master's SCK, mode 0 (idle low): clock j low on [o + 12 j, o + 12 j
   + 6), high on [o + 12 j + 6, o + 12 j + 12), for [n] clocks *)
let sck ~o ~n t = if t < o || t >= o + (12 * n) then 0 else if (t - o) % 12 >= 6 then 1 else 0

let%expect_test "clocked by a net: read at each seen rise; tx changes a cycles after each seen fall" =
  let run ~hold =
    let h = B.create () in
    let o = 40 in
    h.nets <- (fun k t -> if k = 0 then sck ~o ~n:8 t else 0);
    B.cfg h ~mode:[ m_ck, 1; m_erise, 1; m_idle_lvl, 1; m_idle_drv, 1 ] ~a:hold ~b:1;
    ignore (B.stop h : int);
    let w = B.item h ~tx:true ~last:true ~n:8 0x96 in
    B.until h (o + 120);
    (* bit 0 from w + 3; bit j from the fall at o + 12 j: + 2 seen + hold + 1 *)
    let want t =
      if t < w + 3
      then 1
      else if t < o + 12 + 3 + hold
      then 0x96 land 1
      else (
        let j = (t - (o + 3 + hold)) / 12 in
        if j < 8 then (0x96 lsr j) land 1 else 1)
    in
    B.expect_wave
      h
      ~name:(Printf.sprintf "miso hold %d" hold)
      ~lo:w
      ~hi:h.now
      ~what:B.ours_o
      want;
    Stdio.printf "flags %d\n" (B.flags h)
  in
  run ~hold:0;
  run ~hold:2;
  (* receive: MOSI bit j on [o + 12 j, o + 12 (j+1)), read at the rise *)
  let h = B.create () in
  let o = 40 in
  h.nets <- (fun k t -> if k = 0 then sck ~o ~n:16 t else 0);
  B.cfg h ~mode:[ m_ck, 1; m_erise, 1 ] ~a:0 ~b:1;
  ignore (B.item h ~keep:true ~rep:true ~n:8 0 : int);
  h.other <- nrz ~o ~p:12 (bytes_lsb [ 0xC3; 0x5E ]);
  show_results (results h 2);
  (* sample on fall (mode 1): the change edge is the rise *)
  let h = B.create () in
  h.nets <- (fun k t -> if k = 0 then sck ~o ~n:8 t else 0);
  B.cfg h ~mode:[ m_ck, 1; m_efall, 1 ] ~a:0 ~b:1;
  ignore (B.item h ~keep:true ~rep:true ~n:8 0 : int);
  h.other <- nrz ~o:(o + 6) ~p:12 (bytes_lsb [ 0x3A ]);
  show_results (results h 1);
  [%expect {|
    miso hold 0 ok (cycles 4..159)
    flags 0
    miso hold 2 ok (cycles 4..159)
    flags 0
    133:c300 229:5ec3
    139:3a00
    |}]
;;

(* ---------------- Manchester ---------------- *)

(* Manchester (1 = low then high), half bit [hb] cycles, from [o] *)
let manch_wave ?(idle = 0) ~o ~hb bits t =
  if t < o
  then idle
  else (
    let j = (t - o) / (2 * hb) in
    match List.nth bits j with
    | None -> idle
    | Some b -> if (t - o) % (2 * hb) < hb then 1 - b else b)
;;

let%expect_test "Manchester send at 3 cycles a half bit" =
  let h = B.create () in
  B.cfg h ~mode:[ m_manch, 1; m_idle_drv, 1 ] ~a:3 ~b:3;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~last:true ~n:8 0xA5 in
  B.steps h 60;
  B.expect_wave
    h
    ~lo:(w + 3)
    ~hi:h.now
    ~what:B.ours_o
    (manch_wave ~o:(w + 3) ~hb:3 (bits_lsb 0xA5 8));
  B.show_changes (B.changes (B.ours_o h) ~lo:(w - 1) ~hi:h.now);
  [%expect {|
    wave ok (cycles 7..64)
    10:1 16:0 22:1 28:0 31:1 34:0 40:1 46:0 52:1 55:0
    |}]
;;

let%expect_test "Manchester receive at 3 cycles a half bit: takes mid-bit edges at least a+1 apart" =
  let h = B.create () in
  (* the line idles low before the frame (no edge before it) *)
  h.other <- manch_wave ~o:30 ~hb:3 (bytes_lsb [ 0x55; 0xD5; 0x3C; 0xA7 ]);
  B.cfg h ~mode:[ m_manch, 1 ] ~a:3 ~b:3;
  B.steps h 5;
  ignore (B.item h ~keep:true ~rep:true ~n:16 0 : int);
  show_results (results h 2);
  B.steps h 50;
  Stdio.printf "after the frame: rxv %d (waits for an edge)\n" (B.rxv h);
  [%expect {|
    126:d555 222:a73c
    after the frame: rxv 0 (waits for an edge)
    |}]
;;

(* ---------------- readback ---------------- *)

let%expect_test "readback: a mismatch sets the flag in the cycle after the read" =
  let h = B.create () in
  let a = 4
  and b = 4 in
  let p = a + b in
  B.cfg h ~mode:[ m_od, 1; m_mon, 1; m_idle_lvl, 1 ] ~a ~b;
  h.od <- true;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~last:true ~n:8 0xFF in
  let s = w + 3 in
  (* the other side pulls bit 3 low *)
  h.other <- (fun t -> if t >= s + (3 * p) && t < s + (4 * p) then 0 else 1);
  B.steps h 90;
  let rd3 = s - 1 + (3 * p) + a in
  Stdio.printf
    "flag first at %s; bit 3's read at %d\n"
    (Option.value_map
       (B.first (fun t -> B.flags_at h t <> 0) ~lo:w ~hi:h.now)
       ~default:"never"
       ~f:Int.to_string)
    rd3;
  Stdio.printf "flags %d (mis)\n" (B.flags h);
  [%expect {|
    flag first at 35; bit 3's read at 34
    flags 4 (mis)
    |}]
;;

let%expect_test "arbitration: a 1 sent and a 0 read loses: release at the next change, the frame is read" =
  let h = B.create () in
  let a = 4
  and b = 4 in
  let p = a + b in
  B.cfg h ~mode:[ m_od, 1; m_mon, 1; m_arb, 1; m_idle_lvl, 1 ] ~a ~b;
  h.od <- true;
  ignore (B.stop h : int);
  let ours = 0b1101_0110
  and theirs = 0b1101_0010 in
  let w = B.item h ~tx:true ~n:8 ours in
  let s = w + 3 in
  h.other <- nrz ~o:s ~p (bytes_lsb [ theirs; 0x9C ]);
  B.when_ready h;
  ignore (B.item h ~tx:true ~last:true ~n:8 0xFF : int) (* dropped at the loss *);
  let r = results h 2 in
  show_results r;
  let lost_at = B.first (fun t -> B.flags_at h t land 8 <> 0) ~lo:w ~hi:h.now in
  Stdio.printf
    "lost flag from %s (bit 2's read %d); oe per bit from bit 2: %s; flags %d\n"
    (Option.value_map lost_at ~default:"never" ~f:Int.to_string)
    (s - 1 + (2 * p) + a)
    (String.concat
       (List.map (List.range (s + (2 * p) + 1) (s + (8 * p)) ~stride:p) ~f:(fun t ->
          Int.to_string (B.ours_oe h t))))
    (B.flags h);
  ignore (B.stop h : int);
  [%expect {|
    67:d200 131:9cd2
    lost flag from 27 (bit 2's read 26); oe per bit from bit 2: 000000; flags 8
    |}]
;;

(* ---------------- timestamps ---------------- *)

let%expect_test "timestamps: each seen edge stamps tbase; a change at c is stamped c + 2" =
  let h = B.create () in
  B.cfg h ~mode:[ m_stamp, 1; m_erise, 1; m_efall, 1 ] ~a:1 ~b:1;
  let edges = [ 20; 27; 40; 41; 60; 62 ] in
  h.other <- (fun t -> 1 - (List.count edges ~f:(fun e -> e <= t) % 2));
  let r = results h 6 in
  Stdio.print_endline (String.concat ~sep:" " (List.map r ~f:(fun (_, v) -> Int.to_string v)));
  Stdio.printf "flags %d\n" (B.flags h);
  (* two edges a cycle apart, not read in between: the second is an overrun *)
  h.other <- (fun t -> if t >= 100 && t < 101 then 0 else 1);
  B.until h 110;
  Stdio.printf "unread: q %d, flags %d\n" (B.q h) (B.flags h);
  [%expect {|
    22 29 42 43 62 64
    flags 0
    unread: q 102, flags 2
    |}]
;;

(* ---------------- segments (pulses, timed drives) ---------------- *)

let%expect_test "segments: a start delay, then WS2812 bits 1 0 1, exact" =
  let h = B.create () in
  B.cfg h ~mode:[ m_idle_drv, 1 ] ~a:1 ~b:1;
  ignore (B.stop h : int);
  let segs = [ 0, 37; 1, 48; 0, 27; 1, 24; 0, 51; 1, 48; 0, 27 ] in
  let w = ref 0 in
  List.iteri segs ~f:(fun k (lvl, dur) ->
    B.when_ready h;
    let t = B.seg h ~last:(k = List.length segs - 1) ~drive:true ~lvl dur in
    if k = 0 then w := t);
  B.steps h 300;
  let s = !w + 3 in
  let ends = List.folding_map segs ~init:s ~f:(fun acc (_, d) -> acc + d, acc + d) in
  let want t =
    match List.findi ends ~f:(fun _ e -> t < e) with
    | Some (k, _) -> fst (List.nth_exn segs k)
    | None -> 0
  in
  B.expect_wave h ~lo:s ~hi:h.now ~what:B.ours_o want;
  B.show_changes (B.changes (B.ours_o h) ~lo:s ~hi:h.now);
  Stdio.printf "first item written at %d; flags %d\n" !w (B.flags h);
  [%expect {|
    wave ok (cycles 7..443)
    44:1 92:0 119:1 143:0 194:1 242:0
    first item written at 4; flags 0
    |}]
;;

(* ---------------- chars (UART receive re-armed on each start bit) ---------------- *)

let%expect_test "chars: each word starts at a seen fall; reads at a + i P after it" =
  let h = B.create () in
  let p = 16 in
  B.cfg h ~mode:[ m_es, 1; m_efall, 1 ] ~a:8 ~b:8;
  ignore (B.item h ~keep:true ~rep:true ~n:10 0 : int);
  let char c = (0 :: bits_lsb c 8) @ [ 1 ] in
  (* chars back to back, then gaps of 5 and 37 cycles *)
  let starts = [ 30; 30 + 160; 30 + 320 + 5; 30 + 480 + 5 + 37 ] in
  let data = [ 0x55; 0xC3; 0x0F; 0xA0 ] in
  h.other
  <- (fun t ->
       match
         List.find (List.zip_exn starts data) ~f:(fun (s0, _) -> t >= s0 && t < s0 + 160)
       with
       | Some (s0, c) -> List.nth_exn (char c) ((t - s0) / p)
       | None -> 1);
  let r = results h 4 in
  Stdio.print_endline
    (String.concat
       ~sep:" "
       (List.map r ~f:(fun (_, v) ->
          Printf.sprintf "%02x/start %d stop %d" ((v lsr 7) land 0xff) ((v lsr 6) land 1) (v lsr 15))));
  Stdio.printf "flags %d\n" (B.flags h);
  [%expect {|
    55/start 0 stop 1 c3/start 0 stop 1 0f/start 0 stop 1 a0/start 0 stop 1
    flags 0
    |}]
;;

(* ---------------- resync (CAN) ---------------- *)

let%expect_test "resync: a seen fall re-times the read; the receive hard-syncs to its first fall" =
  (* their bits are 19 cycles, ours 20, read at 15 *)
  let bits = [ 0; 1; 0; 1; 1; 0; 1; 1; 0; 1; 0; 0; 1; 1; 0; 1; 1 ] in
  let theirs ~o t =
    if t < o then 1 else (match List.nth bits ((t - o) / 19) with Some v -> v | None -> 1)
  in
  let want =
    List.fold (List.rev (List.take bits 16)) ~init:0 ~f:(fun acc b -> (acc lsl 1) lor b)
  in
  let run ~rsy =
    let h = B.create () in
    B.cfg h ~mode:(if rsy then [ m_rsy, 1; m_efall, 1 ] else []) ~a:15 ~b:5;
    let o = 40 in
    h.other <- theirs ~o;
    (* without resync, start so that the first read is 15 into the first bit *)
    if not rsy then B.until h (o - 2);
    ignore (B.item h ~keep:true ~last:true ~n:16 0 : int);
    let r = results h 1 in
    Stdio.printf "rsy %b: got %04x want %04x\n" rsy (snd (List.hd_exn r)) want
  in
  run ~rsy:true;
  run ~rsy:false;
  [%expect {|
    rsy true: got b2da want b2da
    rsy false: got d95a want b2da
    |}]
;;

(* ---------------- TX repeat: a free-running clock ---------------- *)

let%expect_test "repeat: Manchester 1s repeated are a clock until stopped" =
  let h = B.create () in
  B.cfg h ~mode:[ m_manch, 1; m_idle_drv, 1 ] ~a:2 ~b:2;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~rep:true ~n:16 0xFFFF in
  B.steps h 200;
  let t_stop = B.stop h in
  B.steps h 10;
  B.expect_wave h ~lo:(w + 3) ~hi:(t_stop + 1) ~what:B.ours_o (fun t ->
    if (t - (w + 3)) % 4 < 2 then 0 else 1);
  Stdio.printf
    "after stop: %d %d (idle 0, driven)\n"
    (B.ours_o h (t_stop + 1))
    (B.ours_oe h (t_stop + 1));
  [%expect {|
    wave ok (cycles 7..205)
    after stop: 0 1 (idle 0, driven)
    |}]
;;

(* ---------------- lanes (QSPI) ---------------- *)

module L = Bench (struct
    let p = { Tp.default with feat = { Tp.all with lanes = true } }
  end)

let%expect_test "lanes: 4 bits a read, io3 = the word's top bit" =
  let h = L.create () in
  L.cfg h ~mode:[ m_lanes, 1 ] ~a:1 ~b:1;
  let w = L.item h ~tx:true ~last:true ~n:4 0xABCD in
  L.steps h 12;
  Stdio.print_endline
    (String.concat
       ~sep:" "
       (List.map (List.range (w + 3) (w + 11)) ~f:(fun t -> Printf.sprintf "%x" (L.lanes_at h t))));
  let h = L.create () in
  L.cfg h ~mode:[ m_lanes, 1 ] ~a:2 ~b:2;
  let w = L.item h ~keep:true ~last:true ~n:4 0 in
  let nib t =
    if t < w + 1
    then 0
    else (match List.nth [ 1; 2; 3; 4 ] ((t - (w + 1)) / 4) with Some v -> v | None -> 0)
  in
  h.other <- (fun t -> nib t land 1);
  h.lanes_in <- (fun t -> nib t lsr 1);
  while L.rxv h = 0 do
    L.step h
  done;
  let t, v = L.read h in
  Stdio.printf "read %04x, rxv from w + %d\n" v (t - w);
  [%expect {|
    a a b b c c d d
    read 1234, rxv from w + 17
    |}]
;;

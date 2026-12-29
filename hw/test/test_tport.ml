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
    ; cks : (int, int * int) Hashtbl.t (* cycle -> ck_o, ck_oe *)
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
      ; cks = Hashtbl.create (module Int)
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
    Hashtbl.set h.cks ~key:t ~data:(Bits.to_int !(h.o.ck_o), Bits.to_int !(h.o.ck_oe));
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
         set h.i.f Tp.f_width f;
         set h.i.wd 16 wd);
    step h;
    (* the delayed copies (used by the silicon latches only) *)
    set h.i.f_q Tp.f_width f;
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

  (* an extended register *)
  let cfgx h x v = ignore (write h ~op:Tp.op_cfg ~f:(Tp.f_ext x) ~wd:v : int)

  let item
    ?(tx = false)
    ?(keep = false)
    ?(last = false)
    ?(rep = false)
    ?(seg = false)
    ?(mon = false)
    ?(arb = false)
    h
    ~n
    data
    =
    let b x k = if x then 1 lsl k else 0 in
    let f =
      ((n - 1) land 0xf)
      lor b tx Tp.f_tx
      lor b keep Tp.f_keep
      lor b last Tp.f_last
      lor b rep Tp.f_rep
      lor b seg Tp.f_seg
      lor b mon Tp.f_mon
      lor b arb Tp.f_arb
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
  let ck_at h t = fst (Hashtbl.find_exn h.cks t)
  let ckoe_at h t = snd (Hashtbl.find_exn h.cks t)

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
  B.cfg h ~mode:[ m_od, 1; m_idle_lvl, 1 ] ~a ~b;
  h.od <- true;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~mon:true ~last:true ~n:8 0xFF in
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
  B.cfg h ~mode:[ m_od, 1; m_idle_lvl, 1 ] ~a ~b;
  h.od <- true;
  ignore (B.stop h : int);
  let ours = 0b1101_0110
  and theirs = 0b1101_0010 in
  let w = B.item h ~tx:true ~mon:true ~arb:true ~n:8 ours in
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

(* ---------------- clock out (co) ---------------- *)

let ck_cfg ?(cpol = 0) ?(cpha = 0) ?(cod = 0) h =
  B.cfgx h x_ck ((1 lsl xc_co) lor (cpol lsl xc_cpol) lor (cpha lsl xc_cpha) lor (cod lsl xc_cod))
;;

(* the cycles in [lo, hi) where the clock pad rises (from 0 to 1) *)
let ck_edges h ~lo ~hi ~rise =
  List.filter (List.range (lo + 1) hi) ~f:(fun t ->
    let c = B.ck_at h t
    and c0 = B.ck_at h (t - 1) in
    if rise then c = 1 && c0 = 0 else c = 0 && c0 = 1)
;;

let%expect_test "co: a jtag/swd-like transfer: TX word then RX word, one port drives the clock" =
  let h = B.create () in
  let a = 3
  and b = 3 in
  B.cfg h ~mode:[ m_idle_lvl, 1; m_idle_drv, 1 ] ~a ~b;
  ck_cfg h;
  ignore (B.stop h : int);
  (* the target: samples our data at each rising clock edge; after 8 of
     them it drives 0x3C, a bit per falling edge (changes on the fall) *)
  let rises t = List.length (ck_edges h ~lo:0 ~hi:(t + 1) ~rise:true)
  and falls t = List.length (ck_edges h ~lo:0 ~hi:(t + 1) ~rise:false) in
  h.other
  <- (fun t ->
       if rises t < 8
       then 1
       else (
         let j = falls t - 8 in
         if j >= 0 && j < 8 then (0x3C lsr j) land 1 else 1));
  let w = B.item h ~tx:true ~n:8 0xA5 in
  B.when_ready h;
  ignore (B.item h ~keep:true ~last:true ~n:8 0 : int);
  let _, v = B.next_result h in
  B.steps h 10;
  let r = ck_edges h ~lo:w ~hi:h.now ~rise:true in
  let sent = List.mapi (List.take r 8) ~f:(fun k t -> B.pad h t lsl k) |> List.fold ~init:0 ~f:( lor ) in
  Stdio.printf "target got %02x; we read %04x (want 3c in the top byte); flags %d\n" sent v (B.flags h);
  Stdio.printf "clock rises at %s\n" (String.concat ~sep:" " (List.map r ~f:Int.to_string));
  Stdio.printf
    "clock low before w + 3 + a: %b; data released in the RX word: %b\n"
    (List.for_all (List.range w (w + 3 + a)) ~f:(fun t -> B.ck_at h t = 0))
    (List.for_all (List.range (List.nth_exn r 8 - a) (List.nth_exn r 15)) ~f:(fun t ->
       B.ours_oe h t = 0));
  [%expect {|
    target got a5; we read 3c00 (want 3c in the top byte); flags 0
    clock rises at 11 17 23 29 35 41 47 53 59 65 71 77 83 89 95 101
    clock low before w + 3 + a: true; data released in the RX word: true
    |}]
;;

let%expect_test "co: a late item is a pause: the clock idles at cpol, no underrun" =
  let h = B.create () in
  B.cfg h ~mode:[ m_idle_drv, 1 ] ~a:2 ~b:2;
  ck_cfg h ~cpol:1;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~n:2 0x1 in
  B.steps h 20;
  ignore (B.item h ~tx:true ~last:true ~n:2 0x2 : int);
  B.steps h 12;
  B.show_changes (B.changes (B.ck_at h) ~lo:(w - 1) ~hi:h.now);
  B.show_changes (B.changes (B.ours_o h) ~lo:(w - 1) ~hi:h.now);
  Stdio.printf "flags %d\n" (B.flags h);
  [%expect {|
    10:0 12:1 14:0 16:1 31:0 33:1 35:0 37:1
    8:1 12:0 33:1 37:0
    flags 0
    |}]
;;

let%expect_test "co: cpha 1 (data changes at the leading edge, read at the trailing), open-drain clock" =
  let h = B.create () in
  B.cfg h ~mode:[ m_idle_drv, 1 ] ~a:2 ~b:3;
  ck_cfg h ~cpha:1 ~cod:1;
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~last:true ~n:3 0x5 in
  B.steps h 20;
  (* open drain: ck_o is 0, ck_oe is the clock's inverse *)
  B.show_changes (B.changes (B.ckoe_at h) ~lo:(w - 1) ~hi:h.now);
  B.show_changes (B.changes (B.ours_o h) ~lo:(w - 1) ~hi:h.now);
  Stdio.printf "ck_o always 0: %b\n" (List.for_all (List.range w h.now) ~f:(fun t -> B.ck_at h t = 0));
  [%expect {|
    8:0 10:1 13:0 15:1 18:0 20:1
    8:1 13:0 18:1 23:0
    ck_o always 0: true
    |}]
;;

(* ---------------- reads from a net (rnet) ---------------- *)

let%expect_test "rnet: a TX word with keep reads net 1 (a uart tx+rx pair in lockstep)" =
  let h = B.create () in
  let a = 4
  and b = 4 in
  let p = a + b in
  B.cfg h ~mode:[ m_idle_lvl, 1; m_idle_drv, 1 ] ~a ~b;
  B.cfgx h x_rnet ((1 lsl xr_rn) lor (1 lsl xr_rsel));
  ignore (B.stop h : int);
  let w = B.item h ~tx:true ~keep:true ~last:true ~n:8 0xFF in
  (* the rx pin (net 1) carries 0x96 NRZ from our first change; net 0 and
     our own pin carry other things *)
  h.nets <- (fun k t -> if k = 1 then nrz ~o:(w + 3) ~p (bits_lsb 0x96 8) t else 0);
  h.other <- (fun _ -> 0);
  let _, v = B.next_result h in
  Stdio.printf "read %04x (want 96 in the top byte)\n" v;
  [%expect {| read 9600 (want 96 in the top byte) |}]
;;

(* ---------------- the line-code table ---------------- *)

module C = Bench (struct
    let p = { Tp.default with feat = { Tp.all with code = true } }
  end)

let code_cfg h c = List.iter (Code.regs c) ~f:(fun (x, v) -> C.cfgx h x v)

(* a level per half bit (hb cycles each) from [o], [idle] outside *)
let halves ~idle ~o ~hb l t =
  if t < o then idle else (match List.nth l ((t - o) / hb) with Some v -> v | None -> idle)
;;

(* biphase mark, from the level before: 2 half-bit levels per bit *)
let bmc_halves ~prev bits =
  List.concat
    (List.folding_map bits ~init:prev ~f:(fun p b ->
       let l1 = 1 - p in
       let l2 = if b = 1 then 1 - l1 else l1 in
       l2, [ l1; l2 ]))
;;

let%expect_test "code: biphase mark (BMC) send, then receive it back" =
  let h = C.create () in
  let hb = 4 in
  C.cfg h ~mode:[ m_idle_drv, 1 ] ~a:hb ~b:hb;
  code_cfg h Code.bmc;
  ignore (C.stop h : int);
  let w = C.item h ~tx:true ~last:true ~n:8 0xB2 in
  C.steps h 80;
  let want = halves ~idle:0 ~o:(w + 3) ~hb (bmc_halves ~prev:0 (bits_lsb 0xB2 8)) in
  (* after the last bit: the idle level (0) *)
  C.expect_wave h ~name:"bmc tx" ~lo:w ~hi:h.now ~what:C.ours_o (fun t ->
    if t >= w + 3 + (16 * hb) then 0 else want t);
  (* receive (Code.rx3: a = T/4, b = T/2): the line carries BMC of 0x5A
     0xC3 (T = 16) from o, idle 1 before; the word is written at o - 2 so
     that its first change is at the first bit's start *)
  let h = C.create () in
  C.cfg h ~mode:[] ~a:4 ~b:8;
  code_cfg h (Code.rx3 Code.bmc);
  let o = 40 in
  let line = bmc_halves ~prev:1 (bytes_lsb [ 0x5A; 0xC3 ]) in
  h.other <- halves ~idle:1 ~o ~hb:8 line;
  C.until h (o - 2);
  ignore (C.item h ~keep:true ~rep:true ~n:8 0 : int);
  let r1 = C.next_result h in
  let r2 = C.next_result h in
  show_results [ r1; r2 ];
  Stdio.printf "flags %d\n" (C.flags h);
  [%expect {|
    bmc tx ok (cycles 7..87)
    165:5a00 293:c35a
    flags 0
    |}]
;;

let%expect_test "code: ws2812 / dshot pulse widths (3 phases: high a, data a, low b)" =
  let h = C.create () in
  let a = 24
  and b = 27 in
  C.cfg h ~mode:[ m_idle_drv, 1 ] ~a ~b;
  code_cfg h Code.pwm3;
  ignore (C.stop h : int);
  let w = C.item h ~tx:true ~last:true ~n:4 0b0110 in
  C.steps h 320;
  let p = (2 * a) + b in
  let want t =
    let s = w + 3 in
    if t < s || t >= s + (4 * p)
    then 0
    else (
      let j = (t - s) / p
      and u = (t - s) % p in
      let bit = (0b0110 lsr j) land 1 in
      if u < a then 1 else if u < 2 * a then bit else 0)
  in
  C.expect_wave h ~name:"ws2812" ~lo:w ~hi:h.now ~what:C.ours_o want;
  (* high times per bit *)
  let rises = List.filter (C.changes (C.ours_o h) ~lo:w ~hi:h.now) ~f:(fun (_, v) -> v = 1) in
  let falls = List.filter (C.changes (C.ours_o h) ~lo:w ~hi:h.now) ~f:(fun (_, v) -> v = 0) in
  Stdio.printf
    "high times %s; period %d\n"
    (String.concat ~sep:" " (List.map2_exn rises falls ~f:(fun (r, _) (f, _) -> Int.to_string (f - r))))
    p;
  [%expect {|
    ws2812 ok (cycles 8..328)
    high times 24 48 48 24; period 75
    |}]
;;

let%expect_test "code: Manchester receive (3 phases, samples at T/4 and 3T/4) with a code violation" =
  let h = C.create () in
  let t = 16 in
  C.cfg h ~mode:[] ~a:(t / 4) ~b:(t / 2);
  code_cfg h Code.manchester_rx;
  let o = 40 in
  (* IEEE: 1 = low, high. bits 1 0 1 1, then a violation (high high:
     a MIL-STD-1553-like sync half), then 0 0 1 0 *)
  let mh b = [ 1 - b; b ] in
  let line = List.concat_map [ 1; 0; 1; 1 ] ~f:mh @ [ 1; 1 ] @ List.concat_map [ 0; 0; 1; 0 ] ~f:mh in
  h.other <- halves ~idle:0 ~o ~hb:(t / 2) line;
  (* the word's first change at o: written at o - 2 *)
  C.until h (o - 2);
  ignore (C.item h ~keep:true ~last:true ~n:9 0 : int);
  let _, v = C.next_result h in
  Stdio.printf "word %03x (bits lsb first: %s); flags %d (mis = violation)\n" (v lsr 7)
    (String.concat (List.map (bits_lsb (v lsr 7) 9) ~f:Int.to_string))
    (C.flags h);
  (* the same line without the violation: no flag *)
  let h = C.create () in
  C.cfg h ~mode:[] ~a:(t / 4) ~b:(t / 2);
  code_cfg h Code.manchester_rx;
  h.other <- halves ~idle:0 ~o ~hb:(t / 2) (List.concat_map [ 1; 0; 1; 1; 0; 0; 0; 1; 0 ] ~f:mh);
  C.until h (o - 2);
  ignore (C.item h ~keep:true ~last:true ~n:9 0 : int);
  let _, v = C.next_result h in
  Stdio.printf "clean: %03x flags %d\n" (v lsr 7) (C.flags h);
  [%expect {|
    word 09d (bits lsb first: 101110010); flags 4 (mis = violation)
    clean: 08d flags 0
    |}]
;;

let%expect_test "code: pin pairs on aux (ARINC 429 bipolar RZ; SpaceWire data-strobe)" =
  let h = C.create () in
  C.cfg h ~mode:[ m_idle_drv, 1 ] ~a:3 ~b:3;
  code_cfg h Code.arinc;
  ignore (C.stop h : int);
  let w = C.item h ~tx:true ~last:true ~n:4 0b1001 in
  C.steps h 30;
  let pair t = Printf.sprintf "%d%d" (C.ours_o h t) (C.ck_at h t) in
  Stdio.printf "arinc A,B per half bit: %s\n"
    (String.concat ~sep:" " (List.init 9 ~f:(fun k -> pair (w + 3 + (3 * k)))));
  let h = C.create () in
  C.cfg h ~mode:[ m_idle_drv, 1 ] ~a:2 ~b:2;
  code_cfg h Code.spacewire;
  ignore (C.stop h : int);
  let w = C.item h ~tx:true ~last:true ~n:8 0b00111010 in
  C.steps h 40;
  let ds = List.init 8 ~f:(fun k -> C.ours_o h (w + 3 + (4 * k)), C.ck_at h (w + 3 + (4 * k))) in
  Stdio.printf "spacewire D,S per bit: %s; exactly one of D, S changes per bit: %b\n"
    (String.concat ~sep:" " (List.map ds ~f:(fun (a, b) -> Printf.sprintf "%d%d" a b)))
    (List.for_all2_exn (List.drop_last_exn ds) (List.tl_exn ds) ~f:(fun (d0, s0) (d1, s1) ->
       (d0 lxor d1) lxor (s0 lxor s1) = 1));
  [%expect {|
    arinc A,B per half bit: 10 00 01 00 01 00 10 00 00
    spacewire D,S per bit: 00 10 00 10 11 10 00 01; exactly one of D, S changes per bit: true
    |}]
;;

(* ---------------- A/B: bit stuffing, port-side select, 1-bit hunt ---------------- *)

module X = Bench (struct
    let p = { Tp.default with feat = { Tp.all with code = true; stuff = true; psel = true; hs = true } }
  end)

(* the pin's bit j (sampled mid-bit), bits sent from s at period p *)
let pin_bits h ~s ~p k = List.init k ~f:(fun j -> X.ours_o h (s + (j * p) + (p / 2)))
let show_bits l = String.concat (List.map l ~f:Int.to_string)

let stuff_cfg h ~eq ~k = X.cfgx h x_stuff (1 lor (Bool.to_int eq lsl xs_eq) lor (k lsl xs_k))

let%expect_test "stuff: usb (a 0 after six 1s), CAN (the complement after five equal), receive, errors" =
  let p = 8 in
  let h = X.create () in
  X.cfg h ~mode:[ m_idle_drv, 1 ] ~a:4 ~b:4;
  stuff_cfg h ~eq:false ~k:6;
  ignore (X.stop h : int);
  let w = X.item h ~tx:true ~last:true ~n:12 0xFFF in
  X.steps h 140;
  Stdio.printf "usb  sent 12 ones: %s\n" (show_bits (pin_bits h ~s:(w + 3) ~p 16));
  let h = X.create () in
  X.cfg h ~mode:[ m_idle_drv, 1; m_idle_lvl, 1 ] ~a:4 ~b:4;
  stuff_cfg h ~eq:true ~k:5;
  ignore (X.stop h : int);
  (* data 0000011111 1 (lsb first) *)
  let w = X.item h ~tx:true ~last:true ~n:11 0b11111100000 in
  X.steps h 140;
  Stdio.printf "can  sent 00000111111: %s\n" (show_bits (pin_bits h ~s:(w + 3) ~p 14));
  (* receive the usb line back: 12 ones with the stuff bits, then a
     stuff error (seven 1s) *)
  let rx line ~n =
    let h = X.create () in
    X.cfg h ~mode:[] ~a:4 ~b:4;
    stuff_cfg h ~eq:false ~k:6;
    let o = 40 in
    h.other <- nrz ~idle:0 ~o ~p line;
    X.until h (o - 2);
    ignore (X.item h ~keep:true ~last:true ~n 0 : int);
    let _, v = X.next_result h in
    Stdio.printf "recv %04x flags %d\n" (v lsr (16 - n)) (X.flags h)
  in
  rx [ 1; 1; 1; 1; 1; 1; 0; 1; 1; 1; 1; 1; 1; 0 ] ~n:12;
  rx [ 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 1 ] ~n:12;
  [%expect {|
    usb  sent 12 ones: 1111110111111000
    can  sent 00000111111: 00000111110111
    recv 0fff flags 0
    recv 0fff flags 4
    |}]
;;

let%expect_test "psel: two items queued; the bit read at the last read picks one" =
  let run sel =
    let h = X.create () in
    let p = 8 in
    X.cfg h ~mode:[ m_idle_drv, 1 ] ~a:4 ~b:4;
    X.cfgx h x_psel (1 lor (1 lsl xp_net) lor (2 lsl xp_sel));
    ignore (X.stop h : int);
    h.nets <- (fun k _ -> if k = 2 then sel else 0);
    let w = X.item h ~tx:true ~n:4 0x0 in
    X.when_ready h;
    ignore (X.item h ~tx:true ~last:true ~n:4 0x5 : int);
    X.when_ready h;
    ignore (X.item h ~tx:true ~last:true ~n:4 0xA : int);
    Stdio.printf "txr after both: %d; " (Bits.to_int !(h.oa.txr));
    X.steps h 80;
    Stdio.printf "net %d: sent %s, flags %d\n" sel (show_bits (pin_bits h ~s:(w + 3) ~p 9)) (X.flags h)
  in
  run 0;
  run 1;
  [%expect {|
    txr after both: 0; net 0: sent 000010100, flags 0
    txr after both: 0; net 1: sent 000001010, flags 0
    |}]
;;

let%expect_test "hs: an RX word hunts its pattern (its data, newest bit at bit 0), then n bits; rep follows" =
  let p = 8 in
  (* 1. eth-like SFD: preamble 0x55 0x55, SFD 0xD5 (wire order 1010 1011:
     the last 8 bits read, newest at bit 0, are 0xAB), then 0x3C 0xA7 *)
  let h = X.create () in
  X.cfg h ~mode:[ m_hs, 1 ] ~a:4 ~b:4;
  let w = X.item h ~keep:true ~rep:true ~n:8 0xAB in
  h.other <- nrz ~idle:0 ~o:w ~p ([ 0; 0; 0 ] @ bytes_lsb [ 0x55; 0x55; 0xD5; 0x3C; 0xA7 ]);
  let r1 = X.next_result h in
  let r2 = X.next_result h in
  show_results [ r1; r2 ];
  (* 2. a 1-bit hunt: the start bit (pattern = not idle_lvl), then a byte
     word queued behind it (the hunt word delivers the bit after the start) *)
  let h = X.create () in
  X.cfg h ~mode:[ m_hs, 1; m_idle_lvl, 1 ] ~a:4 ~b:4;
  let w = X.item h ~keep:true ~n:1 0 in
  X.when_ready h;
  ignore (X.item h ~keep:true ~rep:true ~n:8 0 : int);
  h.other <- nrz ~idle:1 ~o:w ~p ([ 1; 1; 1; 1; 1; 0; 1 ] @ bits_lsb 0x5A 8);
  let r1 = X.next_result h in
  let r2 = X.next_result h in
  show_results [ r1; r2 ];
  Stdio.printf "flags %d\n" (X.flags h);
  [%expect {|
    282:3c00 346:a73c
    58:8000 122:5a00
    flags 0
    |}]
;;

(* ---------------- line features (stuff, nrzi, lend, pair): USB full speed ---------------- *)

(* USB 2.0 full speed at 60 MHz: 5 cycles a bit. D+ is the port's pin, D-
   its aux (pair); J = D+ high, D- low; K the opposite; SE0 both low. The
   reference encoder below is the spec's (7.1.8 NRZI: a 0 is a change;
   7.1.9: a 0 after six 1s, also before EOP), not the port's. *)
module U = Bench (struct
    let p = { Tp.default with feat = { Tp.all with stuff = true; nrzi = true; lend = true; pair = true; hs = true } }
  end)

let usb_stuff bits =
  let rec go run = function
    | [] -> if run = 6 then [ 0 ] else []
    | b :: rest -> if run = 6 then 0 :: go 0 (b :: rest) else b :: go (if b = 1 then run + 1 else 0) rest
  in
  go 0 bits

(* D+ levels from J (1) *)
let usb_nrzi bits = List.folding_map bits ~init:1 ~f:(fun lv b -> let lv = if b = 1 then lv else 1 - lv in lv, lv)
let line_cfg ?(end_ = false) ?(pair = false) h =
  U.cfgx h x_stuff (1 lor (6 lsl xs_k));
  U.cfgx h x_line ((1 lsl xl_rel) lor (1 lsl xl_inv) lor (Bool.to_int end_ lsl xl_end) lor (Bool.to_int pair lsl xl_pair))

let%expect_test "usb fs send: NRZI after stuffing on D+, D- = ~D+ (pair), EOP = SE0 2 bits then J, released" =
  let h = U.create () in
  U.cfg h ~mode:[ m_idle_lvl, 1 ] ~a:2 ~b:3;
  line_cfg ~pair:true h;
  ignore (U.stop h : int);
  U.steps h 3;
  (* SYNC, DATA1, 7E (a stuff bit before its last bit), FF FF 3F: runs of
     ones, a stuff bit before EOP *)
  let bytes = [ 0x80; 0x4B; 0x7E; 0xFF; 0xFF; 0x3F ] in
  let w0 = U.item h ~tx:true ~n:8 (List.hd_exn bytes) in
  List.iter (List.tl_exn bytes) ~f:(fun v -> U.when_ready h; ignore (U.item h ~tx:true ~n:8 v : int));
  U.when_ready h;
  ignore (U.item h ~seg:true ~tx:true ~mon:true ~n:1 10 : int) (* SE0 *);
  U.when_ready h;
  ignore (U.item h ~seg:true ~tx:true ~keep:true ~n:1 5 : int) (* J *);
  U.when_ready h;
  ignore (U.item h ~seg:true ~keep:true ~last:true ~n:1 1 : int) (* release *);
  U.steps h 400;
  let lv = usb_nrzi (usb_stuff (bytes_lsb bytes)) in
  let nb = List.length lv in
  let s = w0 + 3 in
  let dp t = U.ours_o h t and dpe t = U.ours_oe h t and dm t = U.ck_at h t and dme t = U.ckoe_at h t in
  let want_dp t =
    if t < s then 1 else (let i = (t - s) / 5 in if i < nb then List.nth_exn lv i else if t < s + (5 * nb) + 10 then 0 else 1)
  in
  let end_j = s + (5 * nb) + 15 in
  U.expect_wave ~name:"D+ (driven)" h ~lo:s ~hi:end_j ~what:(fun _ t -> dp t) want_dp;
  U.expect_wave ~name:"D- = ~D+ but SE0" h ~lo:s ~hi:end_j ~what:(fun _ t -> dm t)
    (fun t -> if t >= s + (5 * nb) && t < s + (5 * nb) + 10 then 0 else 1 - want_dp t);
  U.expect_wave ~name:"oe both, then released" h ~lo:(s - 3) ~hi:(end_j + 20) ~what:(fun _ t -> (dpe t * 2) + dme t)
    (fun t -> if t >= s && t < end_j then 3 else 0);
  Stdio.printf "bits on the wire %d (%d data, %d stuff), flags %d\n" nb (8 * List.length bytes) (nb - (8 * List.length bytes)) (U.flags h);
  [%expect {|
    D+ (driven) ok (cycles 12..286)
    D- = ~D+ but SE0 ok (cycles 12..286)
    oe both, then released ok (cycles 9..306)
    bits on the wire 52 (48 data, 4 stuff), flags 0
    |}]
;;

(* The host's packet on (D+, D-) at a bit time of [pb] cycles (5 +-0.25%:
   a fractional grid), from cycle o: SYNC .. data, stuffed, NRZI, then
   SE0 2 bits, J 1 bit, idle J. *)
let host_wave ~o ~pb ?(raw = false) bits =
  let lv = usb_nrzi (if raw then bits else usb_stuff bits) in
  let n = List.length lv in
  fun t ->
    if t < o then 1, 0
    else (
      let i = Float.to_int (Float.of_int (t - o) /. pb) in
      if i < n then (let l = List.nth_exn lv i in l, 1 - l) else if i < n + 2 then 0, 0 else 1, 0)

let%expect_test "usb fs receive: hunt SYNC, NRZI decode, destuff, resync on every edge at +-0.25%, the end on SE0" =
  let run ?raw ~pb data =
    let h = U.create () in
    U.cfg h ~mode:[ m_idle_lvl, 1; m_rsy, 1; m_erise, 1; m_efall, 1; m_hs, 1 ] ~a:2 ~b:3;
    line_cfg ~end_:true h;
    ignore (U.stop h : int);
    U.steps h 3;
    let o = 40 in
    let wave = host_wave ~o ~pb ?raw (bytes_lsb (0x80 :: data)) in
    h.other <- (fun t -> fst (wave t));
    h.nets <- (fun k t -> if k = 0 && Poly.(wave t = (0, 0)) then 1 else 0) (* cond entry 0: SE0 *);
    ignore (U.item h ~keep:true ~rep:true ~n:8 0x01 : int) (* hunts SYNC (newest at bit 0: 0000000 1) *);
    let got = ref [] in
    let fin = ref None in
    while Option.is_none !fin && h.now < 10_000 do
      if U.rxv h = 1
      then (
        let t, v = U.read h in
        let fl = U.flags h in
        if fl land (1 lsl fl_lost) <> 0 then fin := Some (t, fl) else got := (v lsr 8) :: !got)
      else U.step h
    done;
    let ok = List.equal Int.equal (List.rev !got) data in
    match !fin with
    | Some (t, fl) -> Stdio.printf "pb %.4f: %d bytes %s, end at %d flags %d busy %d\n" pb (List.length !got) (if ok then "ok" else "BAD") t fl (Bits.to_int !(h.oa.busy))
    | None -> Stdio.printf "pb %.4f: no end, %d bytes\n" pb (List.length !got)
  in
  let data = List.init 66 ~f:(fun k -> if k % 7 = 3 then 0xFF else if k % 7 = 5 then 0x7E else (k * 37) land 0xFF) in
  run ~pb:5.0 data;
  run ~pb:(5.0 *. 1.0025) data;
  run ~pb:(5.0 *. 0.9975) data;
  run ~pb:(5.0 *. 1.005) data;
  (* seven 1s (sent unstuffed): a stuff error (mis), the bytes after it wrong *)
  run ~raw:true ~pb:5.0 [ 0x4B; 0xFF; 0x00 ];
  [%expect {|
    pb 5.0000: 66 bytes ok, end at 2825 flags 8 busy 0
    pb 5.0125: 66 bytes ok, end at 2832 flags 8 busy 0
    pb 4.9875: 66 bytes ok, end at 2819 flags 8 busy 0
    pb 5.0250: 66 bytes ok, end at 2839 flags 8 busy 0
    pb 5.0000: 2 bytes BAD, end at 205 flags 12 busy 0
    |}]
;;

(* A token as usb_fs receives it (the e2e image's config and items): the
   hunt (KK, 2 bits) and the PID's 6 bits queued as the receive starts,
   late in SYNC; then the 11-bit field and the CRC5 each queued after the
   word before is read. The CRC5's last bit is the last before SE0: it must
   be read (5 bits, no lost) before the SE0 ends the line. *)
let%expect_test "usb fs token: the last field bits right before SE0" =
  let run ?(lead = 0) ~pb ~start () =
    let h = U.create () in
    U.cfg h ~mode:[ m_idle_lvl, 1; m_rsy, 1; m_erise, 1; m_efall, 1; m_hs, 1 ] ~a:2 ~b:3;
    line_cfg ~end_:true h;
    ignore (U.stop h : int);
    U.steps h 3;
    let o = 40 in
    let bits = bytes_lsb [ 0x80; 0x2D ] @ bits_lsb 0 11 @ bits_lsb 0x08 5 in
    let wave = host_wave ~o ~pb bits in
    h.other <- (fun t -> fst (wave t));
    (* [lead]: the net sees the SE0 this many cycles before the pin does *)
    h.nets <- (fun k t -> if k = 0 && Poly.(wave (t + lead) = (0, 0)) then 1 else 0);
    while h.now < o + start do U.step h done;
    ignore (U.item h ~keep:true ~rep:true ~n:2 0b01 : int);
    U.when_ready h;
    ignore (U.item h ~keep:true ~rep:true ~n:6 0 : int);
    let got = ref [] in
    let queue = ref [ 11; 5 ] in
    while List.length !got < 4 && h.now < 1_000 do
      if U.rxv h = 1
      then (
        let t, v = U.read h in
        got := (t, v, U.flags h) :: !got;
        match !queue with
        | n :: rest -> U.when_ready h; ignore (U.item h ~keep:true ~rep:true ~n 0 : int); queue := rest
        | [] -> ())
      else U.step h
    done;
    Stdio.printf "pb %.4f start %2d lead %d:" pb start lead;
    List.iter (List.rev !got) ~f:(fun (t, v, fl) -> Stdio.printf " %d:%x/%d" t v fl);
    Stdio.printf " (SE0 at %d)\n" (o + Float.to_int (Float.round_up (pb *. Float.of_int (List.length bits))))
  in
  List.iter [ 3; 10; 27 ] ~f:(fun start -> run ~pb:5.0 ~start ());
  run ~pb:(5.0 *. 1.0025) ~start:27 ();
  run ~pb:(5.0 *. 0.9975) ~start:27 ();
  List.iter [ 1; 2; 3 ] ~f:(fun lead -> run ~lead ~pb:5.0 ~start:27 ());
  [%expect {|
    pb 5.0000 start  3 lead 0: 90:4000/0 120:2c00/0 175:0/0 200:4000/0 (SE0 at 200)
    pb 5.0000 start 10 lead 0: 90:4000/0 120:2c00/0 175:0/0 200:4000/0 (SE0 at 200)
    pb 5.0000 start 27 lead 0: 90:4000/0 120:2c00/0 175:0/0 200:4000/0 (SE0 at 200)
    pb 5.0125 start 27 lead 0: 91:4000/0 121:2c00/0 176:0/0 201:4000/0 (SE0 at 201)
    pb 4.9875 start 27 lead 0: 90:4000/0 120:2c00/0 175:0/0 200:4000/0 (SE0 at 200)
    pb 5.0000 start 27 lead 1: 90:4000/0 120:2c00/0 175:0/0 200:4000/0 (SE0 at 200)
    pb 5.0000 start 27 lead 2: 90:4000/0 120:2c00/0 175:0/0 200:4000/0 (SE0 at 200)
    pb 5.0000 start 27 lead 3: 90:4000/0 120:2c00/0 175:0/0 200:8000/8 (SE0 at 200)
    |}]
;;

(* ---- R6' odr ---- *)
(* odr (rev-chip #6): pin_oe is a flop with the old combinational value in
   every cycle (drv & ~(od & lvl)), so the pin changes in the same cycle;
   the old one, a gate of two flops that change together *)
module Bodr = Bench (struct
    let p = { Tp.default with feat = { Tp.all with odr = true } }
  end)

let%expect_test "odr: pin_oe a flop, equal cycle by cycle to the combinational oe (random od traffic)" =
  let rec strip (s : Signal.t) = match s with Wire { driver; _ } -> strip !driver | s -> s in
  let module T = Bodr.T in
  let o = T.create (T.I.map T.I.port_names_and_widths ~f:(fun (n, w) -> Signal.input n w)) in
  let module T0 = B.T in
  let o0 = T0.create (T0.I.map T0.I.port_names_and_widths ~f:(fun (n, w) -> Signal.input n w)) in
  Stdio.printf "pin_oe a register: odr %b, without %b\n" (Signal.Type.is_reg (strip o.pin_oe)) (Signal.Type.is_reg (strip o0.pin_oe));
  let h0 = B.create ()
  and h1 = Bodr.create () in
  h0.od <- true;
  h1.od <- true;
  let rng = Random.State.make [| 6 |] in
  let ri k = Random.State.int rng k in
  let both f g = ignore (f h0 : int); ignore (g h1 : int) in
  for _ = 1 to 400 do
    match ri 8 with
    | 0 ->
      let mode = [ m_od, ri 2; m_idle_lvl, ri 2; m_idle_drv, ri 2 ] in
      let a = 1 + ri 3 and b = 1 + ri 3 in
      B.cfg h0 ~mode ~a ~b;
      Bodr.cfg h1 ~mode ~a ~b
    | 1 -> both B.stop Bodr.stop
    | 2 | 3 ->
      let drive = ri 2 = 1 and lvl = ri 2 and d = 1 + ri 6 and last = ri 3 = 0 in
      both (fun h -> B.seg ~last h ~drive ~lvl d) (fun h -> Bodr.seg ~last h ~drive ~lvl d)
    | 4 | 5 ->
      let n = 1 + ri 4 and v = ri 16 and last = ri 2 = 0 in
      both (fun h -> B.item ~tx:true ~last h ~n v) (fun h -> Bodr.item ~tx:true ~last h ~n v)
    | _ ->
      let k = 1 + ri 12 in
      B.steps h0 k;
      Bodr.steps h1 k
  done;
  let n = h0.now in
  let diff = List.count (List.range 1 n) ~f:(fun t -> not (Poly.equal (B.ours_oe h0 t) (Bodr.ours_oe h1 t) && B.ours_o h0 t = Bodr.ours_o h1 t)) in
  (* how often oe moved (the traffic exercised it) *)
  let oe_ch = List.count (List.range 2 n) ~f:(fun t -> B.ours_oe h0 t <> B.ours_oe h0 (t - 1)) in
  Stdio.printf "%d cycles, %d oe changes, %d cycles differ\n" n oe_ch diff;
  [%expect {|
    pin_oe a register: odr true, without false
    1078 cycles, 64 oe changes, 0 cycles differ
    |}]
;;
(* ---- end R6' ---- *)

(* ---------------- docs/reviews/rev-tport.md: the findings ---------------- *)

(* 1. a repeating TX word rotates the whole register: its bits repeat
   for n = 16 only (lanes: 4 nibbles), and with keep it returns the bits
   sent, not read. So the legal repeating TX word is n = 16 without keep
   or arb (tport section 2; the image builder rejects others; the props
   assume it) *)
let%expect_test "rev-tport 1: a repeating TX word repeats its bits at n = 16 only" =
  let run ~n wd =
    let h = B.create () in
    B.cfg h ~mode:[ m_idle_drv, 1 ] ~a:1 ~b:1;
    ignore (B.stop h : int);
    let w = B.item h ~tx:true ~rep:true ~n wd in
    B.steps h 80;
    let s = w + 3 in
    let bad = List.count (List.range s h.now) ~f:(fun t -> B.ours_o h t <> (wd lsr ((t - s) / 2 % n)) land 1) in
    Stdio.printf "n %2d %04x: %s\n" n wd (if bad = 0 then "its bits repeated" else "not its n bits repeated (not legal)")
  in
  run ~n:16 0x8421;
  run ~n:16 0xFFFF;
  run ~n:1 1;
  run ~n:5 0b10110;
  (* TX + keep + rep, reading net 1 (held low): the results are the bits
     sent (not legal) *)
  let h = B.create () in
  B.cfg h ~mode:[ m_idle_lvl, 1; m_idle_drv, 1 ] ~a:2 ~b:2;
  B.cfgx h x_rnet ((1 lsl xr_rn) lor (1 lsl xr_rsel));
  ignore (B.stop h : int);
  ignore (B.item h ~tx:true ~keep:true ~rep:true ~n:16 0xff00 : int);
  h.nets <- (fun _ _ -> 0);
  show_results (results h 2);
  (* lanes: a repeating 4-nibble TX word *)
  let h = L.create () in
  L.cfg h ~mode:[ m_lanes, 1; m_idle_drv, 1 ] ~a:1 ~b:1;
  ignore (L.stop h : int);
  let w = L.item h ~tx:true ~rep:true ~n:4 0x5C3A in
  L.steps h 40;
  L.expect_wave h ~name:"lanes rep 4 nibbles" ~lo:(w + 3) ~hi:h.now ~what:L.lanes_at (fun t ->
    (0x5C3A lsr (4 * (3 - ((t - w - 3) / 2 % 4)))) land 0xf);
  [%expect {|
    n 16 8421: its bits repeated
    n 16 ffff: its bits repeated
    n  1 0001: not its n bits repeated (not legal)
    n  5 0016: not its n bits repeated (not legal)
    70:ff00 134:ff00
    lanes rep 4 nibbles ok (cycles 7..44)
    |}]
;;

(* 2. lanes with open drain: a lane never drives high *)
let%expect_test "rev-tport 2: lanes and od: no lane drives a 1" =
  let h = L.create () in
  L.cfg h ~mode:[ m_lanes, 1; m_od, 1; m_idle_drv, 1 ] ~a:2 ~b:2;
  ignore (L.stop h : int);
  ignore (L.item h ~tx:true ~last:true ~n:2 0xf000 : int);
  let bad = ref [] in
  for _ = 1 to 30 do
    L.step h;
    let oe = Bits.to_int !(h.o.lane_oe)
    and lo = Bits.to_int !(h.o.lane_o) in
    if oe = 1 && lo <> 0 then bad := (h.now - 1, lo) :: !bad
  done;
  Stdio.printf "cycles a lane drives high: %d %s\n" (List.length !bad)
    (String.concat ~sep:" " (List.map (List.rev !bad) ~f:(fun (t, v) -> Printf.sprintf "%d:%x" t v)));
  [%expect {| cycles a lane drives high: 0 |}]
;;

(* 3. es: an RX word starts on a selected edge after it is current, also
   when it follows a word or a segment *)
let%expect_test "rev-tport 3: chars: a queued RX word waits for its own start edge" =
  let h = B.create () in
  B.cfg h ~mode:[ m_es, 1; m_efall, 1 ] ~a:2 ~b:2;
  ignore (B.item h ~keep:true ~n:4 0 : int);
  B.when_ready h;
  ignore (B.item h ~keep:true ~n:4 0 : int);
  (* one fall at 20 (start bit, then 111), then high for good *)
  h.other <- nrz ~o:20 ~p:4 [ 0; 1; 1; 1 ];
  let r = results h 1 in
  show_results r;
  B.steps h 100;
  Stdio.printf "second result without a second fall: rxv %d q %04x\n" (B.rxv h) (B.q h);
  (* after a segment *)
  let h = B.create () in
  B.cfg h ~mode:[ m_es, 1; m_efall, 1 ] ~a:2 ~b:2;
  ignore (B.seg h ~drive:false ~lvl:1 10 : int);
  B.when_ready h;
  ignore (B.item h ~keep:true ~n:4 0 : int);
  h.other <- nrz ~o:60 ~p:4 [ 0; 1; 1; 0; 1 ];
  B.steps h 50;
  Stdio.printf "before the fall: rxv %d\n" (B.rxv h);
  show_results (results h 1);
  [%expect {|
    37:e000
    second result without a second fall: rxv 0 q e000
    before the fall: rxv 0
    77:6000
    |}]
;;

(* 4. a mode CFG that switches the edge source sees no edge in the switch *)
let%expect_test "rev-tport 4: stamp after a source switch: no phantom edge" =
  let h = B.create () in
  h.other <- (fun _ -> 0);
  h.nets <- (fun _ _ -> 1);
  B.cfg h ~mode:[] ~a:1 ~b:1;
  B.steps h 10;
  B.cfg h ~mode:[ m_stamp, 1; m_erise, 1; m_nsel, 1 ] ~a:1 ~b:1;
  B.steps h 20;
  Stdio.printf "rxv %d q %d flags %d\n" (B.rxv h) (B.q h) (B.flags h);
  [%expect {| rxv 0 q 0 flags 0 |}]
;;

(* 5. AT's delay segment of count d (d = T - w - 3) then the next item as
   soon as txr: d = 1 lands a cycle late (the item is accepted at w + 2 at
   the earliest), so the barrel's guard marks d <= 1 late (barrel.ml;
   test_barrel's AT guard) *)
let%expect_test "rev-tport 5: the shortest exact AT delay" =
  List.iter [ 1; 2; 3 ] ~f:(fun d ->
    let h = B.create () in
    B.cfg h ~mode:[ m_idle_lvl, 1; m_idle_drv, 1 ] ~a:4 ~b:4;
    ignore (B.stop h : int);
    let w = B.seg h ~drive:true ~lvl:1 d in
    B.when_ready h;
    let wi = B.item h ~tx:true ~last:true ~n:1 0 in
    B.steps h 20;
    let t = w + 3 + d in
    let first = B.first (fun c -> B.ours_o h c = 0) ~lo:w ~hi:h.now in
    Stdio.printf "d %d: T = w + %d, item written w + %d, first level at w + %d (%s)\n" d (t - w) (wi - w)
      (Option.value_exn first - w) (if Option.value_exn first = t then "exact" else "late"));
  [%expect {|
    d 1: T = w + 4, item written w + 2, first level at w + 5 (late)
    d 2: T = w + 5, item written w + 2, first level at w + 5 (exact)
    d 3: T = w + 6, item written w + 2, first level at w + 6 (exact)
    |}]
;;

(* 6. clocked: a sample edge inside the hold (from a change edge to a
   cycles after it) is not read: a = 2 with edges 2 apart breaks the
   contract (tport section 3, ck; the props assume it; the DSL's
   clocked_by keeps the hold under half the period) *)
let%expect_test "rev-tport 6: clocked receive, hold a = 2, sample edges 4 apart" =
  let run ~a =
    let h = B.create () in
    let o = 40 in
    (* rises at o + 4 k, falls at o + 4 k + 2 *)
    h.nets <- (fun k t -> if k = 0 && t >= o && t < o + 64 && (t - o) % 4 < 2 then 1 else 0);
    B.cfg h ~mode:[ m_ck, 1; m_erise, 1 ] ~a ~b:1;
    ignore (B.item h ~keep:true ~n:8 0 : int);
    (* data bit j on [o + 4 j - 2, o + 4 j + 2) *)
    h.other <- nrz ~o:(o - 2) ~p:4 (bits_lsb 0xA5 8);
    B.steps h 120;
    Stdio.printf "a %d: rxv %d q %04x (want a500)\n" a (B.rxv h) (B.q h)
  in
  run ~a:0;
  run ~a:1;
  run ~a:2;
  [%expect {|
    a 0: rxv 1 q a500 (want a500)
    a 1: rxv 1 q a500 (want a500)
    a 2: rxv 1 q f300 (want a500)
    |}]
;;
(* ---- F8 + F9 ahead ---- *)
(* section 10: the result register, x9 keep (lend keeps the queue; the
   hunt restarts at the net) *)
module UA = Bench (struct
    let p =
      { Tp.default with
        feat = { Tp.all with stuff = true; nrzi = true; lend = true; pair = true; hs = true; ahead = true }
      }
  end)

let line_cfg_a ?(keep = true) h =
  UA.cfgx h x_stuff (1 lor (6 lsl xs_k));
  UA.cfgx h x_line ((1 lsl xl_rel) lor (1 lsl xl_inv) lor (1 lsl xl_end) lor (Bool.to_int keep lsl xl_keep))

let%expect_test "ahead: an item queued behind a 1-bit repeating RX word and while a result is held" =
  let h = B.create () in
  B.cfg h ~mode:[] ~a:2 ~b:2;
  ignore (B.item h ~keep:true ~rep:true ~n:1 0 : int);
  B.steps h 20;
  Stdio.printf "without: rxv %d txr %d\n" (B.rxv h) (Bits.to_int !(h.oa.txr));
  let h = UA.create () in
  UA.cfg h ~mode:[] ~a:2 ~b:2;
  ignore (UA.item h ~keep:true ~rep:true ~n:1 0 : int);
  UA.steps h 20;
  Stdio.printf "ahead: rxv %d txr %d\n" (UA.rxv h) (Bits.to_int !(h.oa.txr));
  [%expect {|
    without: rxv 1 txr 0
    ahead: rxv 1 txr 1
    |}]
;;

(* An IN token, then the reply queued behind it: the EOP's RX word (ended
   by lend at the first SE0 read, its queue kept), a released J segment
   of [c] cycles, then SYNC + NAK, SE0, J. Measured: the reply's SYNC
   start (its first K) after the host's SE0-to-J (USB 7.1.18.1: 2 .. 6.5
   bit times, 10 .. 32 cycles). Then the next packet is hunted by an RX
   word queued behind the reply's last segment (its PID read). *)
let%expect_test "ahead: reply at the EOP (USB turnaround) and the next packet hunted" =
  let run ~pb ~c =
    let h = UA.create () in
    UA.cfg h ~mode:[ m_idle_lvl, 1; m_rsy, 1; m_erise, 1; m_efall, 1; m_hs, 1 ] ~a:2 ~b:3;
    line_cfg_a h;
    UA.cfgx h x_line ((1 lsl xl_rel) lor (1 lsl xl_inv) lor (1 lsl xl_end) lor (1 lsl xl_keep) lor (1 lsl xl_pair));
    ignore (UA.stop h : int);
    UA.steps h 3;
    let o = 40 in
    let bits = bytes_lsb [ 0x80; 0x69 ] @ bits_lsb 0x15 11 @ bits_lsb 0x0B 5 in
    let wave = host_wave ~o ~pb bits in
    let nb = List.length (usb_stuff bits) in
    let se0 = o + Float.to_int (Float.round_up (pb *. Float.of_int nb)) in
    let j = o + Float.to_int (Float.round_up (pb *. Float.of_int (nb + 2))) in
    (* the host's next token, 3 bit times after the device's EOP: set below *)
    let next = ref (fun _ -> 1, 0) in
    h.other <- (fun t -> if t < j + 200 then fst (wave t) else fst (!next t));
    h.nets <- (fun k t -> if k = 0 && Poly.((if t < j + 200 then wave t else !next t) = (0, 0)) then 1 else 0);
    ignore (UA.item h ~keep:true ~rep:true ~n:8 0x01 : int) (* SYNC hunt *);
    let got = ref [] in
    let queue = ref [ `Rx 11; `Rx 5; `Rx 16; `Seg c; `Tx 0x80; `Tx 0x5A; `Se0; `J; `Rel; `Hunt ] in
    let push () =
      match !queue with
      | [] -> ()
      | x :: rest ->
        if Bits.to_int !(h.oa.txr) = 1
        then (
          queue := rest;
          ignore
            (match x with
             | `Rx n -> UA.item h ~keep:true ~n 0
             | `Seg c -> UA.item h ~seg:true ~keep:true ~n:1 c
             | `Tx v -> UA.item h ~tx:true ~n:8 v
             | `Se0 -> UA.item h ~seg:true ~tx:true ~mon:true ~n:1 10
             | `J -> UA.item h ~seg:true ~tx:true ~keep:true ~n:1 5
             | `Rel -> UA.item h ~seg:true ~keep:true ~n:1 1
             | `Hunt -> UA.item h ~keep:true ~n:8 0x01
              : int))
    in
    while h.now < 1200 do
      if UA.rxv h = 1 then got := (snd (UA.read h), UA.flags h) :: !got
      else if List.is_empty !queue || Bits.to_int !(h.oa.txr) = 0 then UA.step h
      else push ();
      (* the host's next packet *)
      if h.now = j + 200 then (
        next := host_wave ~o:(j + 205) ~pb (bytes_lsb [ 0x80; 0xA5 ]))
    done;
    let k = UA.first (fun t -> UA.ours_oe h t = 1) ~lo:j ~hi:900 in
    let rel = UA.first (fun t -> UA.ours_oe h t = 1 && UA.ours_oe h (t + 1) = 0) ~lo:j ~hi:899 in
    Stdio.printf "pb %.4f c %d: SE0 %d J %d reply at %s, released %s;" pb c se0 j
      (match k with Some t -> Printf.sprintf "%d (+%d)" t (t - j) | None -> "-")
      (match rel with Some t -> Int.to_string (t + 1) | None -> "-");
    List.iter (List.rev !got) ~f:(fun (v, fl) -> Stdio.printf " %x/%d" v fl);
    Stdio.printf "\n"
  in
  List.iter [ 5.0; 5.0 *. 1.0025; 5.0 *. 0.9975 ] ~f:(fun pb -> run ~pb ~c:16);
  [%expect {|
    pb 5.0000 c 16: SE0 200 J 210 reply at 223 (+13), released 318; 6900/0 2a0/0 5800/0 0/8 a500/8
    pb 5.0125 c 16: SE0 201 J 211 reply at 224 (+13), released 319; 6900/0 2a0/0 5800/0 0/8 a500/8
    pb 4.9875 c 16: SE0 200 J 210 reply at 223 (+13), released 318; 6900/0 2a0/0 5800/0 0/8 a500/8
    |}]
;;
(* Receive-ahead: a SETUP token, then the host's DATA0 [gap] bit times
   after the token's EOP (7.1.18: 2 bits at least). The DATA0's hunt is
   queued behind the token's EOP RX word before the EOP; it starts at the
   lend, in the SE0, where its reads restart the hunt (x9 keep), so it
   finds the DATA0's SYNC and no false one in the EOP (the hunt pattern is
   SYNC's last 2 bits, KK, as usb_fs's). Without keep the lend drops it:
   nothing is read. With resync the queued hunt waits for the SOP's edge
   (an RX word from idle under rsy); without it, it hunts from the SE0. *)
let%expect_test "ahead: receive-ahead, the next packet's hunt queued behind the EOP" =
  let run ?(rsy = 1) ~keep ~pb ~gap () =
    let h = UA.create () in
    UA.cfg h ~mode:[ m_idle_lvl, 1; m_rsy, rsy; m_erise, 1; m_efall, 1; m_hs, 1 ] ~a:2 ~b:3;
    line_cfg_a ~keep h;
    ignore (UA.stop h : int);
    UA.steps h 3;
    let o = 40 in
    let tok = bytes_lsb [ 0x80; 0x2D ] @ bits_lsb 0x15 11 @ bits_lsb 0x0B 5 in
    let nb = List.length (usb_stuff tok) in
    let o2 = o + Float.to_int (Float.round_up (pb *. Float.of_int (nb + 3 + gap))) in
    let data = [ 0xC3; 0x80; 0x06; 0x00; 0x01; 0x00; 0x00; 0x40; 0x00 ] in
    let w1 = host_wave ~o ~pb tok and w2 = host_wave ~o:o2 ~pb (bytes_lsb (0x80 :: data)) in
    let wave t = if t < o2 then w1 t else w2 t in
    h.other <- (fun t -> fst (wave t));
    h.nets <- (fun k t -> if k = 0 && Poly.(wave t = (0, 0)) then 1 else 0);
    ignore (UA.item h ~keep:true ~n:2 0b01 : int) (* KK *);
    let queue = ref ([ 6; 11; 5; 16; -2; 6 ] @ List.init (List.length data - 1) ~f:(fun _ -> 8)) in
    let got = ref [] in
    while h.now < 1400 do
      if UA.rxv h = 1 then got := (snd (UA.read h), UA.flags h) :: !got
      else (
        match !queue with
        | n :: rest when Bits.to_int !(h.oa.txr) = 1 ->
          queue := rest;
          ignore (if n = -2 then UA.item h ~keep:true ~n:2 0b01 else UA.item h ~keep:true ~n 0 : int)
        | _ -> UA.step h)
    done;
    let r = List.rev !got in
    (* the PID from its 2 + 6 bits, then the bytes *)
    let bytes =
      match List.drop r 5 with
      | (k, _) :: (p6, _) :: rest -> ((k lsr 14) lor ((p6 lsr 10) lsl 2)) :: List.map rest ~f:(fun (v, _) -> v lsr 8)
      | _ -> []
    in
    Stdio.printf "keep %b rsy %d pb %.4f gap %d: token %s; data %s\n" keep rsy pb gap
      (String.concat ~sep:" " (List.map (List.take r 4) ~f:(fun (v, fl) -> Printf.sprintf "%x/%d" v fl)))
      (if List.equal Int.equal bytes data then "ok" else String.concat ~sep:" " (List.map bytes ~f:(Printf.sprintf "%02x")))
  in
  List.iter [ 2; 3; 6 ] ~f:(fun gap -> run ~keep:true ~pb:5.0 ~gap ());
  run ~keep:true ~pb:(5.0 *. 1.0025) ~gap:2 ();
  run ~keep:true ~pb:(5.0 *. 0.9975) ~gap:2 ();
  run ~keep:false ~pb:5.0 ~gap:2 ();
  (* without resync the hunt starts in the SE0 (no edge to wait for):
     the restart at the net keeps the EOP out of it *)
  List.iter [ 2; 3 ] ~f:(fun gap -> run ~rsy:0 ~keep:true ~pb:5.0 ~gap ());
  [%expect {|
    keep true rsy 1 pb 5.0000 gap 2: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    keep true rsy 1 pb 5.0000 gap 3: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    keep true rsy 1 pb 5.0000 gap 6: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    keep true rsy 1 pb 5.0125 gap 2: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    keep true rsy 1 pb 4.9875 gap 2: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    keep false rsy 1 pb 5.0000 gap 2: token 4000/0 2c00/0 2a0/0 5800/0; data 0c 68 00 10 00 00 00 04
    keep true rsy 0 pb 5.0000 gap 2: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    keep true rsy 0 pb 5.0000 gap 3: token 4000/0 2c00/0 2a0/0 5800/0; data ok
    |}]
;;
(* F17: a gated segment (seg with rep) queued behind a repeating RX word
   waits for the lend end: the host's DATA0 (8 bytes) read by one 8-bit
   repeating RX word, the gated J segment of [c] cycles queued as soon as
   that word is current, then (once the segment is current) SYNC + ACK,
   SE0, J, released. The bytes all read, the reply [c] + 2 cycles after
   the lend (the first SE0 read), so a fixed time after the host's
   SE0-to-J. Without rep the segment is an ordinary pending item: the
   word does not repeat, the stream ends after its first word. *)
let%expect_test "ahead: a gated segment behind a repeating RX word starts at the lend end (USB ACK)" =
  let run ~gate ~pb ~c =
    let h = UA.create () in
    UA.cfg h ~mode:[ m_idle_lvl, 1; m_rsy, 1; m_erise, 1; m_efall, 1; m_hs, 1 ] ~a:2 ~b:3;
    line_cfg_a h;
    UA.cfgx h x_line ((1 lsl xl_rel) lor (1 lsl xl_inv) lor (1 lsl xl_end) lor (1 lsl xl_keep) lor (1 lsl xl_pair));
    ignore (UA.stop h : int);
    UA.steps h 3;
    let o = 40 in
    let data = [ 0xC3; 0x80; 0x06; 0x00; 0x01; 0x00; 0x00; 0x40; 0x00; 0xBB; 0x29 ] in
    let bits = bytes_lsb (0x80 :: data) in
    let wave = host_wave ~o ~pb bits in
    let nb = List.length (usb_stuff bits) in
    let j = o + Float.to_int (Float.round_up (pb *. Float.of_int (nb + 2))) in
    h.other <- (fun t -> fst (wave t));
    h.nets <- (fun k t -> if k = 0 && Poly.(wave t = (0, 0)) then 1 else 0);
    ignore (UA.item h ~keep:true ~n:2 0b01 : int) (* KK *);
    let queue = ref [ `Rx6; `Rx8; `Gseg; `Tx 0x80; `Tx 0xD2; `Se0; `J; `Rel ] in
    let got = ref [] and lend = ref None in
    while h.now < 900 do
      if UA.rxv h = 1 then (
        let fl = UA.flags h in
        if fl land 8 <> 0 && Option.is_none !lend then lend := Some h.now;
        got := snd (UA.read h) :: !got)
      else (
        match !queue with
        | x :: rest when Bits.to_int !(h.oa.txr) = 1 ->
          queue := rest;
          ignore
            (match x with
             | `Rx6 -> UA.item h ~keep:true ~rep:true ~n:6 0
             | `Rx8 -> UA.item h ~keep:true ~rep:true ~n:8 0
             | `Gseg -> UA.item h ~seg:true ~keep:true ~rep:gate ~n:1 c
             | `Tx v -> UA.item h ~tx:true ~n:8 v
             | `Se0 -> UA.item h ~seg:true ~tx:true ~mon:true ~n:1 10
             | `J -> UA.item h ~seg:true ~tx:true ~keep:true ~n:1 5
             | `Rel -> UA.item h ~seg:true ~keep:true ~last:true ~n:1 1
              : int)
        | _ -> UA.step h)
    done;
    let r = List.rev !got in
    let k = UA.first (fun t -> UA.ours_oe h t = 1) ~lo:j ~hi:900 in
    Stdio.printf "gate %b pb %.4f c %d: %d words, lend %s; J %d, reply %s\n" gate pb c (List.length r)
      (match !lend with Some t -> Int.to_string t | None -> "-")
      j (match k with Some t -> Printf.sprintf "%d (+%d)" t (t - j) | None -> "-")
  in
  List.iter [ 5.0; 5.0 *. 1.0025; 5.0 *. 0.9975 ] ~f:(fun pb -> run ~gate:true ~pb ~c:20);
  run ~gate:true ~pb:5.0 ~c:10;
  run ~gate:false ~pb:5.0 ~c:20;
  [%expect {|
    gate true pb 5.0000 c 20: 76 words, lend 525; J 530, reply 547 (+17)
    gate true pb 5.0125 c 20: 76 words, lend 527; J 532, reply 549 (+17)
    gate true pb 4.9875 c 20: 76 words, lend 524; J 529, reply 546 (+17)
    gate true pb 5.0000 c 10: 76 words, lend 525; J 530, reply 537 (+7)
    gate false pb 5.0000 c 20: 3 words, lend -; J 530, reply -
    |}]
;;
(* ---- end F8 + F9 ---- *)

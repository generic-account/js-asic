(* 10BASE-T on the coder (linecode-2.md section 6): the real port's timer
   (hw/src/tport.ml, Cyclesim) reads 3-cycle cells with resync on both
   edges (mode rsy, a = 1, b = 2); the cells it reads go through the
   coder's receive (coder.ml: eth_rx, the SFD hunt then Manchester), as
   the port's coder would step at those E_reads. The other side sends at a
   skewed clock (and, swept, with edge jitter), from a random phase, its
   first preamble cells possibly lost. Also: the port sending the coder's
   cells at a = 1, b = 2 (each cell exactly 3 cycles), and the old manch
   mode on the same waves, for comparison. Run: eth.sh. *)
open! Base
open Hardcaml
module Tp = Js_asic.Tport

module T = Tp.Make (struct
    let p = Tp.default
  end)

module Sim = Cyclesim.With_interface (T.I) (T.O)

type h =
  { sim : Sim.t
  ; i : Bits.t ref T.I.t
  ; o : Bits.t ref T.O.t
  ; oa : Bits.t ref T.O.t
  ; mutable now : int
  ; mutable other : int -> int
  ; mutable bus : unit -> unit
  ; ours : (int, int) Hashtbl.t
  }

let set (r : Bits.t ref) w v = r := Bits.of_int ~width:w v

let create () =
  let sim = Sim.create T.create in
  let h =
    { sim
    ; i = Cyclesim.inputs sim
    ; o = Cyclesim.outputs ~clock_edge:Before sim
    ; oa = Cyclesim.outputs sim
    ; now = 0
    ; other = (fun _ -> 0)
    ; bus = (fun () -> ())
    ; ours = Hashtbl.create (module Int)
    }
  in
  h.i.reset := Bits.vdd;
  Cyclesim.cycle sim;
  h.i.reset := Bits.gnd;
  h
;;

(* the wire in cycle t: ours when we drive, else the other side's; the
   port sees it 2 cycles late (the chip's synchroniser) *)
let pad h t =
  match Hashtbl.find h.ours t with
  | Some v -> v
  | None -> if t < 0 then 0 else h.other t
;;

let step h =
  let t = h.now in
  set h.i.pin_s 1 (if t < 2 then 0 else h.other (t - 2));
  set h.i.tbase 16 (t land 0xffff);
  h.bus ();
  Cyclesim.cycle h.sim;
  if Bits.to_int !(h.o.pin_oe) = 1 then Hashtbl.set h.ours ~key:t ~data:(Bits.to_int !(h.o.pin_o));
  h.i.wr := Bits.gnd;
  h.i.rd := Bits.gnd;
  h.bus <- (fun () -> ());
  h.now <- t + 1
;;

let write h ~op ~f ~wd =
  let t = h.now in
  h.bus
  <- (fun () ->
       h.i.wr := Bits.vdd;
       set h.i.op 2 op;
       set h.i.f Tp.f_width f;
       set h.i.wd 16 wd);
  step h;
  set h.i.f_q Tp.f_width f;
  set h.i.wd_q 16 wd;
  t
;;

let cfg h ~mode ~a ~b =
  let mb = List.fold mode ~init:0 ~f:(fun acc k -> acc lor (1 lsl k)) in
  ignore (write h ~op:Tp.op_cfg ~f:Tp.r_mode ~wd:mb : int);
  ignore (write h ~op:Tp.op_cfg ~f:Tp.r_a ~wd:a : int);
  ignore (write h ~op:Tp.op_cfg ~f:Tp.r_b ~wd:b : int)
;;

let item ?(alt = false) ?(mon = false) ?(tx = false) ?(keep = false) ?(last = false) ?(rep = false) h ~n data =
  let b x k = if x then 1 lsl k else 0 in
  let f = ((n - 1) land 0xf) lor b tx Tp.f_tx lor b keep Tp.f_keep lor b last Tp.f_last lor b rep Tp.f_rep lor b alt Tp.f_late lor b mon Tp.f_mon in
  write h ~op:Tp.op_item ~f ~wd:data
;;

let rxv h = Bits.to_int !(h.oa.rxv)
let txr h = Bits.to_int !(h.oa.txr)
let q h = Bits.to_int !(h.oa.q)

let read h =
  let v = q h in
  h.bus <- (fun () -> h.i.rd := Bits.vdd);
  step h;
  v
;;

(* ---- the other side: Manchester cells at a skewed clock, with jitter ---- *)

let bits_of_bytes l = List.concat_map l ~f:(fun v -> List.init 8 ~f:(fun k -> (v lsr k) land 1 = 1))
let flags h = Bits.to_int !(h.oa.flags)
let cfgx h x v = ignore (write h ~op:Tp.op_cfg ~f:(Tp.f_ext x) ~wd:v : int)

(* the pin's changes while driven *)
let run_edges h n =
  let ed = ref [] and last = ref (-1) in
  for _ = 1 to n do
    let t = h.now in
    step h;
    let v = Bits.to_int !(h.o.pin_o) in
    if v <> !last then (ed := (t, v) :: !ed; last := v)
  done;
  List.rev !ed

let rate () =
  let h = create () in
  cfg h ~mode:[ Tp.m_idle_lvl; Tp.m_idle_drv ] ~a:6 ~b:6;
  cfgx h Tp.x_a2 2; cfgx h Tp.x_b2 2;
  let ed = ref [] and last = ref (-1) in
  let rec room () = if txr h = 0 then (step h; let v = Bits.to_int !(h.o.pin_o) in if v <> !last then (ed := (h.now - 1, v) :: !ed; last := v); room ()) in
  ignore (item h ~tx:true ~n:4 0b0101 : int); room ();
  ignore (item h ~tx:true ~alt:true ~n:4 0b0101 : int); room ();
  ignore (item h ~tx:true ~last:true ~n:4 0b0101 : int);
  let e = List.rev !ed @ run_edges h 200 in
  Stdio.printf "rate (%s): %s\n" Tp.variant (String.concat ~sep:" " (List.map e ~f:(fun (t, v) -> Printf.sprintf "%d:%d" t v)))

(* the other side sends [bits] (lsb first, 12 cycles a bit) from t0; the
   port (no drive) reads them in a shadow word of [want] *)
let shadow ~want ~sent =
  let h = create () in
  let t0 = 30 in
  h.other <- (fun t -> if t < t0 || t >= t0 + 48 then 1 else (sent lsr ((t - t0) / 12)) land 1);
  cfg h ~mode:[ Tp.m_idle_lvl; Tp.m_rsy; Tp.m_efall; Tp.m_erise ] ~a:6 ~b:6;
  ignore (item h ~mon:true ~keep:true ~last:true ~n:4 want : int);
  for _ = 1 to 120 do step h done;
  Stdio.printf "shadow (%s) want %x sent %x: mis %d, result %b q %x\n" Tp.variant want sent ((flags h lsr Tp.fl_mis) land 1) (rxv h = 1) (q h)

let tdc ~dly =
  let h = create () in
  h.other <- (fun t -> match Hashtbl.find h.ours (t - 6) with Some v -> v | None -> 1);
  cfg h ~mode:[ Tp.m_idle_lvl; Tp.m_idle_drv ] ~a:3 ~b:9;
  if dly > 0 then cfgx h Tp.x_tdc dly;
  ignore (item h ~tx:true ~mon:true ~last:true ~n:8 0b01100101 : int);
  for _ = 1 to 150 do step h done;
  Stdio.printf "tdc (%s) delay 8, dly %d: mis %d\n" Tp.variant dly ((flags h lsr Tp.fl_mis) land 1)

let () = tdc ~dly:0; tdc ~dly:6; rate (); shadow ~want:0b0110 ~sent:0b0110; shadow ~want:0b0110 ~sent:0b0100

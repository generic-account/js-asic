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

let item ?(tx = false) ?(keep = false) ?(last = false) ?(rep = false) h ~n data =
  let b x k = if x then 1 lsl k else 0 in
  let f = ((n - 1) land 0xf) lor b tx Tp.f_tx lor b keep Tp.f_keep lor b last Tp.f_last lor b rep Tp.f_rep in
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
let preamble = [ 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0x55; 0xD5 ]

(* the wave: cells [cells] from time t0 (cycles, fractional), each h0
   cycles (3 x (1 + skew)), each boundary moved by a jitter in [-j, j];
   low before, then a TP_IDL-like high of 6 cells, then low *)
let wave ~t0 ~h0 ~j cells =
  let cells = Array.of_list (cells @ List.init 6 ~f:(fun _ -> true)) in
  let n = Array.length cells in
  let bnd = Array.init (n + 1) ~f:(fun k -> t0 +. (Float.of_int k *. h0) +. if k = 0 || k = n then 0. else Random.float (2. *. j) -. j) in
  fun t ->
    let x = Float.of_int t in
    if Float.(x < bnd.(0)) || Float.(x >= bnd.(n)) then 0
    else (
      (* binary search the cell *)
      let lo = ref 0 and hi = ref n in
      while !hi - !lo > 1 do
        let m = (!lo + !hi) / 2 in
        if Float.(x >= bnd.(m)) then lo := m else hi := m
      done;
      Bool.to_int cells.(!lo))
;;

(* ---- RX: the port reads cells (rsy, both edges, a = 1, b = 2), the coder decodes ---- *)

let rx_run ~skew ~j ~payload_n ~lost =
  let h = create () in
  let payload = List.init payload_n ~f:(fun _ -> Random.int 256) in
  let frame = Coder.levels (fst (Coder.encode Coder.eth_tx (bits_of_bytes (preamble @ payload)))) in
  let frame = List.drop frame lost in
  let t0 = 40. +. Random.float 3. in
  let h0 = 3. *. (1. +. skew) in
  h.other <- wave ~t0 ~h0 ~j frame;
  cfg h ~mode:[ Tp.m_rsy; Tp.m_erise; Tp.m_efall ] ~a:1 ~b:2;
  ignore (item h ~keep:true ~rep:true ~n:16 0 : int);
  let cells = ref [] in
  let tend = Float.to_int (t0 +. (Float.of_int (List.length frame + 6) *. h0)) + 60 in
  while h.now < tend do
    if rxv h = 1 then (
      let v = read h in
      cells := List.rev (List.init 16 ~f:(fun k -> (v lsr k) land 1 = 1)) @ !cells)
    else step h
  done;
  let cells = List.rev !cells in
  let got, _, _ = Coder.decode Coder.eth_rx cells in
  let want = bits_of_bytes payload in
  let got = List.take got (List.length want) in
  let errs = List.length want - List.length got + List.fold2_exn got (List.take want (List.length got)) ~init:0 ~f:(fun a x y -> if Bool.equal x y then a else a + 1) in
  errs
;;

(* the old manch mode on the same wave: E_read at an edge, then edges ignored a cycles; one bit a read *)
let manch_run ?(debug = false) ~skew ~j ~payload_n ~lost () =
  let h = create () in
  let payload = List.init payload_n ~f:(fun _ -> Random.int 256) in
  let frame = Coder.levels (fst (Coder.encode Coder.eth_tx (bits_of_bytes (preamble @ payload)))) in
  let frame = List.drop frame lost in
  let t0 = 40. +. Random.float 3. in
  let h0 = 3. *. (1. +. skew) in
  h.other <- wave ~t0 ~h0 ~j frame;
  cfg h ~mode:[ Tp.m_manch ] ~a:4 ~b:2; (* the compiler's a = 3p/4 (barrel_lower.ml) *)
  ignore (item h ~keep:true ~rep:true ~n:16 0 : int);
  let bits = ref [] in
  let tend = Float.to_int (t0 +. (Float.of_int (List.length frame + 6) *. h0)) + 60 in
  while h.now < tend do
    if rxv h = 1 then (
      let v = read h in
      bits := List.rev (List.init 16 ~f:(fun k -> (v lsr k) land 1 = 1)) @ !bits)
    else step h
  done;
  let bits = List.rev !bits in
  if debug then Stdio.printf "manch bits: %s\n" (String.concat (List.map (List.take bits 120) ~f:(fun b -> if b then "1" else "0")));
  (* the payload after the SFD's end, 01011 (software's hunt: a stray first bit can make an earlier 11) *)
  let want = bits_of_bytes payload in
  let rec after = function
    | false :: true :: false :: true :: true :: r -> Some r
    | _ :: r -> after r
    | [] -> None
  in
  if debug then Stdio.printf "want      : %s\n" (String.concat (List.map want ~f:(fun b -> if b then "1" else "0")));
  match after bits with
  | None -> List.length want
  | Some r ->
    let got = List.take r (List.length want) in
    (* a partial last word is not delivered (no edges after the frame): up to 15 bits short is not an error *)
    Int.max 0 (List.length want - List.length got - 15) + List.fold2_exn got (List.take want (List.length got)) ~init:0 ~f:(fun a x y -> if Bool.equal x y then a else a + 1)
;;

(* ---- TX: the coder's cells, 16 a word, a = 1, b = 2: every cell 3 cycles ---- *)

let tx_run ~payload_n =
  let h = create () in
  let payload = List.init payload_n ~f:(fun _ -> Random.int 256) in
  let bits = bits_of_bytes (preamble @ payload) in
  let cells = Coder.levels (fst (Coder.encode Coder.eth_tx bits)) in
  cfg h ~mode:[ Tp.m_idle_drv ] ~a:1 ~b:2;
  let words =
    List.groupi cells ~break:(fun i _ _ -> i % 16 = 0)
    |> List.map ~f:(fun l -> List.length l, List.foldi l ~init:0 ~f:(fun k acc b -> if b then acc lor (1 lsl k) else acc))
  in
  let nw = List.length words in
  let w0 = ref (-1) in
  List.iteri words ~f:(fun k (n, v) ->
    while txr h = 0 && k > 0 do
      step h
    done;
    let w = item h ~tx:true ~last:(k = nw - 1) ~n v in
    if k = 0 then w0 := w);
  for _ = 1 to 200 do
    step h
  done;
  (* cell i on the pin from w0 + 3 + 3 i, for 3 cycles exactly *)
  let s = !w0 + 3 in
  let bad = ref 0 in
  List.iteri cells ~f:(fun i b ->
    for k = 0 to 2 do
      if pad h (s + (3 * i) + k) <> Bool.to_int b then (
        if !bad < 4 then Stdio.printf "  TX cell %d cycle %d: pin %d want %d\n" i (s + (3 * i) + k) (pad h (s + (3 * i) + k)) (Bool.to_int b);
        Int.incr bad)
    done);
  (* and an independent decode of the pin: the second half of each bit *)
  let pin_bits = List.init (List.length bits) ~f:(fun k -> pad h (s + (6 * k) + 4) = 1) in
  let dec_ok = List.equal Bool.equal pin_bits bits in
  !bad, dec_ok, List.length cells
;;

let () =
  Random.init 11;
  if Array.length (Sys.get_argv ()) > 1 then (ignore (manch_run ~debug:true ~skew:0. ~j:0. ~payload_n:4 ~lost:0 () : int); Stdlib.exit 0);
  let bad, dec, n = tx_run ~payload_n:64 in
  Stdio.printf "TX: %d cells (72 bytes), cycles off the 3-cycle grid: %d; pin decodes to the frame: %b\n" n bad dec;
  Stdio.printf "RX (cells + rsy + eth_rx) vs manch mode, payload bit errors over the frames (64-byte payload, random phase, 0-40 preamble cells lost):\n";
  Stdio.printf "%-10s %-6s %8s %14s %14s\n" "skew" "jitter" "frames" "coder errors" "manch errors";
  List.iter
    [ 0., 0.; 1e-4, 0.; -1e-4, 0.; 1e-3, 0.; -1e-3, 0.; 1e-2, 0.; -1e-2, 0.; 3e-2, 0.; -3e-2, 0.; 1e-4, 0.25; 1e-4, 0.5; -1e-4, 0.5; 1e-4, 0.75; -1e-4, 0.75; 1e-4, 1.0 ]
    ~f:(fun (skew, j) ->
      let frames = if Float.(j = 0.) && Float.(abs skew <= 1e-4) then 20 else 10 in
      let ce = ref 0 and me = ref 0 in
      for _ = 1 to frames do
        let lost = Random.int 40 in
        ce := !ce + rx_run ~skew ~j ~payload_n:64 ~lost;
        me := !me + manch_run ~skew ~j ~payload_n:64 ~lost ()
      done;
      Stdio.printf "%-+10g %-6g %8d %14d %14d\n" skew j frames !ce !me);
  (* one long frame at each skew: 1500 bytes, the 10BASE-T maximum *)
  List.iter [ 1e-4; -1e-4 ] ~f:(fun skew ->
    let e = rx_run ~skew ~j:0. ~payload_n:1500 ~lost:(Random.int 40) in
    Stdio.printf "1500-byte frame at skew %+g: %d payload bit errors\n" skew e)
;;

(* Scratch variants of hw/src/bchan.ml for area-c.md's follow-up: the same
   logic with [channels] a parameter, optionally without the host's read
   back ([readback] false), and the power-of-two ring ([pow2]): size 2^k
   (k register 4 bits, 0..10, 15 = off), base aligned to the size, word j at
   base | (j & mask); head / tail free-running k+1 bits, count = tail -
   head (k+1 bits), empty / full from (tail ^ head) & mask1 (0 / only bit k). Not proven; area only. *)
open! Base
open Hardcaml
open Signal

module Make (P : sig
    val channels : int
    val pow2 : bool
    val readback : bool
  end) =
struct
  let channels = P.channels
  let cb = Int.ceil_log2 channels
  let base_addr = Js_asic.Hostmap.chan_base

  module I = struct
    type 'a t =
      { clock : 'a
      ; reset : 'a
      ; bus : 'a Js_asic.Reg_bus.Master.t [@rtlprefix "bus_"]
      ; t_push : 'a
      ; t_pop : 'a
      ; t_ch : 'a [@bits cb]
      ; h_push : 'a
      ; h_pop : 'a
      ; h_ch : 'a [@bits cb]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { has_data : 'a [@bits channels]
      ; has_room : 'a [@bits channels]
      ; t_ok : 'a
      ; t_addr : 'a [@bits 10]
      ; h_ok : 'a
      ; h_addr : 'a [@bits 10]
      ; rdata : 'a [@bits 8]
      }
    [@@deriving hardcaml]
  end

  let create (i : _ I.t) : _ O.t =
    let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
    let r ?enable d = reg spec ?enable d in
    let b = i.bus in
    let in_range = (b.addr >=:. base_addr) &: (b.addr <:. base_addr + (8 * channels)) in
    let reg_ch = select b.addr (2 + cb) 3
    and reg_k = select b.addr 2 0 in
    let wr k c = b.write &: in_range &: (reg_k ==:. k) &: (reg_ch ==:. c) in
    let pick l ch = mux ch l in
    let bases =
      List.init channels ~f:(fun c ->
        let base = wire 10 in
        base <== r (mux2 (wr 0 c) (select base 9 8 @: b.wdata) (mux2 (wr 1 c) (sel_bottom b.wdata 2 @: select base 7 0) base));
        base)
    in
    let empty_it c = wr 0 c |: wr 1 c |: wr 2 c |: wr 3 c |: wr 6 c in
    let head = List.init channels ~f:(fun _ -> wire 11)
    and tail = List.init channels ~f:(fun _ -> wire 11)
    and full = List.init channels ~f:(fun _ -> wire 1) in
    if not P.pow2
    then (
      let sizes =
        List.init channels ~f:(fun c ->
          let size = wire 11 in
          size <== r (mux2 (wr 2 c) (select size 10 8 @: b.wdata) (mux2 (wr 3 c) (sel_bottom b.wdata 3 @: select size 7 0) size));
          size)
      in
      let count_of hd tl f size = mux2 f size (mux2 (tl >=: hd) (tl -: hd) (tl +: size -: hd)) in
      let has_data = List.map3_exn head tail full ~f:(fun hd tl f -> f |: (hd <>: tl)) in
      let has_room = List.map2_exn full sizes ~f:(fun f s -> ~:f &: (s <>:. 0)) in
      let h_ok = (i.h_push &: pick has_room i.h_ch) |: (i.h_pop &: pick has_data i.h_ch) in
      let same = i.h_ch ==: i.t_ch in
      let conflict = same &: ((i.t_push &: i.h_push) |: (i.t_pop &: i.h_pop)) in
      let t_ok = ~:conflict &: ((i.t_push &: pick has_room i.t_ch) |: (i.t_pop &: pick has_data i.t_ch)) in
      let side ch push =
        let size = pick sizes ch in
        let p = mux2 push (pick tail ch) (pick head ch) in
        let p1 = p +:. 1 in
        let next = mux2 (p1 ==: size) (zero 11) p1 in
        next, next ==: pick head ch
      in
      let t_next, t_meet = side i.t_ch i.t_push
      and h_next, h_meet = side i.h_ch i.h_push in
      List.iteri head ~f:(fun c hd ->
        let me ch = ch ==:. c in
        let t_push = t_ok &: i.t_push &: me i.t_ch
        and t_pop = t_ok &: i.t_pop &: me i.t_ch
        and h_push = h_ok &: i.h_push &: me i.h_ch
        and h_pop = h_ok &: i.h_pop &: me i.h_ch in
        let push = t_push |: h_push
        and pop = t_pop |: h_pop in
        let tl = List.nth_exn tail c
        and f = List.nth_exn full c in
        let e = empty_it c in
        hd <== r (mux2 e (zero 11) (mux2 t_pop t_next (mux2 h_pop h_next hd)));
        tl <== r (mux2 e (zero 11) (mux2 t_push t_next (mux2 h_push h_next tl)));
        f <== r (~:e &: mux2 (push &: ~:pop) (mux2 t_push t_meet h_meet) (f &: ~:pop)));
      let addr ch push = pick bases ch +: sel_bottom (mux2 push (pick tail ch) (pick head ch)) 10 in
      let level = count_of (pick head reg_ch) (pick tail reg_ch) (pick full reg_ch) (pick sizes reg_ch) in
      let rd_sel =
        mux reg_k
          [ select (pick bases reg_ch) 7 0; uresize (select (pick bases reg_ch) 9 8) 8
          ; select (pick sizes reg_ch) 7 0; uresize (select (pick sizes reg_ch) 10 8) 8
          ; select level 7 0; uresize (select level 10 8) 8; zero 8 ]
      in
      { has_data = concat_lsb has_data; has_room = concat_lsb has_room; t_ok; t_addr = addr i.t_ch i.t_push; h_ok
      ; h_addr = addr i.h_ch i.h_push
      ; rdata = (if P.readback then r (mux2 in_range rd_sel (zero 8)) else zero 8) })
    else (
      (* k: 4 bits (0..10 = 2^k words, else off), written at +2 *)
      let ks =
        List.init channels ~f:(fun c ->
          let k = wire 4 in
          k <== r (mux2 (wr 2 c) (sel_bottom b.wdata 4) k);
          k)
      in
      let on = List.map ks ~f:(fun k -> k <=:. 10) in
      (* mask of the low k bits (10 bits) and of k + 1 bits (11) *)
      let mask k = sel_bottom (log_shift srl (ones 11) (of_int ~width:4 11 -: k)) 11 in
      let masks = List.map ks ~f:mask in
      let mask1 = List.map masks ~f:(fun m -> sel_bottom m 10 @: vdd) in
      (* x = (tail ^ head) & mask1: empty if 0, full if only bit k (no subtract) *)
      let xs = List.map3_exn head tail mask1 ~f:(fun hd tl m1 -> (tl ^: hd) &: m1) in
      let is_full = List.map3_exn xs masks mask1 ~f:(fun x m m1 -> x ==: (m1 ^: sel_bottom m 11)) in
      let has_data = List.map xs ~f:(fun x -> x <>:. 0) in
      let has_room = List.map2_exn is_full on ~f:(fun f o -> ~:f &: o) in
      ignore full;
      let h_ok = (i.h_push &: pick has_room i.h_ch) |: (i.h_pop &: pick has_data i.h_ch) in
      let same = i.h_ch ==: i.t_ch in
      let conflict = same &: ((i.t_push &: i.h_push) |: (i.t_pop &: i.h_pop)) in
      let t_ok = ~:conflict &: ((i.t_push &: pick has_room i.t_ch) |: (i.t_pop &: pick has_data i.t_ch)) in
      let side ch push =
        let p = mux2 push (pick tail ch) (pick head ch) in
        (p +:. 1) &: pick mask1 ch
      in
      let t_next = side i.t_ch i.t_push
      and h_next = side i.h_ch i.h_push in
      List.iteri head ~f:(fun c hd ->
        let me ch = ch ==:. c in
        let t_push = t_ok &: i.t_push &: me i.t_ch
        and t_pop = t_ok &: i.t_pop &: me i.t_ch
        and h_push = h_ok &: i.h_push &: me i.h_ch
        and h_pop = h_ok &: i.h_pop &: me i.h_ch in
        let tl = List.nth_exn tail c in
        let e = empty_it c in
        hd <== r (mux2 e (zero 11) (mux2 t_pop t_next (mux2 h_pop h_next hd)));
        tl <== r (mux2 e (zero 11) (mux2 t_push t_next (mux2 h_push h_next tl))));
      let addr ch push =
        pick bases ch |: (sel_bottom (mux2 push (pick tail ch) (pick head ch)) 10 &: sel_bottom (pick masks ch) 10)
      in
      let level = (pick tail reg_ch -: pick head reg_ch) &: pick mask1 reg_ch in
      let rd_sel =
        mux reg_k
          [ select (pick bases reg_ch) 7 0; uresize (select (pick bases reg_ch) 9 8) 8
          ; uresize (pick ks reg_ch) 8; zero 8
          ; select level 7 0; uresize (select level 10 8) 8; zero 8 ]
      in
      { has_data = concat_lsb has_data; has_room = concat_lsb has_room; t_ok; t_addr = addr i.t_ch i.t_push; h_ok
      ; h_addr = addr i.h_ch i.h_push
      ; rdata = (if P.readback then r (mux2 in_range rd_sel (zero 8)) else zero 8) })
end

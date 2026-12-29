(* Channels of the barrel chip: 8 FIFOs, each a ring buffer in the data
   SRAM (words of 16 bits), with hardware pointers. Either side may push or
   pop any channel: the threads (one op per cycle, from the barrel's X
   stage) and the host (bchip.ml's data windows).

   Per channel: base (10 bits) and size (0..2047 words; 0 = off: never
   data, never room), head, tail and a full bit (count is derived:
   tail - head mod size, or size when full). Word j of the ring is SRAM word
   base + j (mod 1024), so a size above 1024 overlaps itself (the pointers
   stay consistent; the data does not). Writing base or size, or the reset register,
   empties the channel, so the pointers are always consistent:
     head < size, tail < size (0 when size = 0), count <= size,
     tail = head + count (mod size)            (bchan_props.ml proves it)

   One push and one pop per channel per cycle. If both sides push (or both
   pop) one channel in the same cycle, the host's op is taken and the
   thread's is refused ([t_ok] low: its instruction blocks and retries).
   A push is taken if count < size, a pop if count > 0 (before this
   cycle's ops: a push into a full channel is refused even when a pop
   frees a word in the same cycle).

   Ops take effect at the clock edge; [t_addr] / [h_addr] are the SRAM
   words of this cycle's op (push: base + tail, pop: base + head) and
   h_addr is base + head when the host is not pushing (its preview of the
   head word).

   Host registers at [base_addr] + 8 * ch (reg bus):
     +0 / +1  base low / high (bits 9:8)    +2 / +3  size low / high (bits 10:8)
     +4 / +5  count low / high (read only)  +6       write: empty the channel *)
open! Base
open Hardcaml
open Signal

let channels = 8
let base_addr = Hostmap.chan_base

module I = struct
  type 'a t =
    { clock : 'a
    ; reset : 'a
    ; bus : 'a Reg_bus.Master.t [@rtlprefix "bus_"]
    ; t_push : 'a
    ; t_pop : 'a
    ; t_ch : 'a [@bits 3]
    ; h_push : 'a
    ; h_pop : 'a
    ; h_ch : 'a [@bits 3]
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { has_data : 'a [@bits 8]
    ; has_room : 'a [@bits 8]
    ; t_ok : 'a (* the thread's push / pop is taken *)
    ; t_addr : 'a [@bits 10]
    ; h_ok : 'a
    ; h_addr : 'a [@bits 10]
    ; rdata : 'a [@bits 8] (* config / count read back, registered *)
    }
  [@@deriving hardcaml]
end

(* the state, for the proofs *)
type monitor =
  { head : Signal.t list
  ; tail : Signal.t list
  ; count : Signal.t list (* derived: head, tail, full *)
  ; full : Signal.t list
  ; size : Signal.t list
  ; base : Signal.t list
  ; rdata_hi : Signal.t
      (* hsnap (bchip.ml): at the read address of count low (+4), count's
         high byte, registered as [rdata]; otherwise 0 (base and size are
         the host's own, never torn) *)
  }

(* [no_push_conflict] (bchip, 1P with yield): a thread push is not
   refused for a host push of the same channel in the same cycle. There a
   host push goes only in a cycle with no thread op going (data1p's
   service), and a thread push whose channel has room goes, so the two never
   meet (a full channel refuses both); the term would close a loop t_ok ->
   the thread's request -> service -> h_push -> t_ok. *)
let create_with_monitor ?(no_push_conflict = false) (i : _ I.t) =
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
  let r ?enable d = reg spec ?enable d in
  let b = i.bus in
  let in_range = (b.addr >=:. base_addr) &: (b.addr <:. base_addr + (Hostmap.chan_stride * channels)) in
  let reg_ch = select b.addr 5 3
  and reg_k = select b.addr 2 0 in
  let wr k c = b.write &: in_range &: (reg_k ==:. k) &: (reg_ch ==:. c) in
  let chans =
    List.init channels ~f:(fun c ->
      let base = wire 10
      and size = wire 11 in
      base <== r (mux2 (wr 0 c) (select base 9 8 @: b.wdata) (mux2 (wr 1 c) (sel_bottom b.wdata 2 @: select base 7 0) base));
      size
      <== r (mux2 (wr 2 c) (select size 10 8 @: b.wdata) (mux2 (wr 3 c) (sel_bottom b.wdata 3 @: select size 7 0) size));
      let empty_it = wr 0 c |: wr 1 c |: wr 2 c |: wr 3 c |: wr 6 c in
      c, base, size, empty_it)
  in
  let head = List.init channels ~f:(fun _ -> wire 11)
  and tail = List.init channels ~f:(fun _ -> wire 11)
  and full = List.init channels ~f:(fun _ -> wire 1) in
  let sizes = List.map chans ~f:(fun (_, _, s, _) -> s) in
  let bases = List.map chans ~f:(fun (_, b, _, _) -> b) in
  (* occupancy: head = tail is empty or, with [full], size words *)
  let count_of hd tl f size =
    mux2 f size (mux2 (tl >=: hd) (tl -: hd) (tl +: size -: hd))
  in
  let has_data = List.map3_exn head tail full ~f:(fun hd tl f -> f |: (hd <>: tl)) in
  let has_room = List.map2_exn full sizes ~f:(fun f s -> ~:f &: (s <>:. 0)) in
  let pick l ch = mux ch l in
  let h_ok =
    (i.h_push &: pick has_room i.h_ch) |: (i.h_pop &: pick has_data i.h_ch)
  in
  let same = i.h_ch ==: i.t_ch in
  let conflict =
    if no_push_conflict
    then same &: i.t_pop &: i.h_pop
    else same &: ((i.t_push &: i.h_push) |: (i.t_pop &: i.h_pop))
  in
  let t_ok =
    ~:conflict &: ((i.t_push &: pick has_room i.t_ch) |: (i.t_pop &: pick has_data i.t_ch))
  in
  let wrap10 x = sel_bottom x 10 in
  (* one increment per side: the pointer its op moves, and whether a push
     meets the head (the channel becomes full) *)
  let side ch push =
    let size = pick sizes ch in
    let p = mux2 push (pick tail ch) (pick head ch) in
    let p1 = p +:. 1 in
    let next = mux2 (p1 ==: size) (zero 11) p1 in
    next, next ==: pick head ch
  in
  let t_next, t_meet = side i.t_ch i.t_push
  and h_next, h_meet = side i.h_ch i.h_push in
  List.iteri chans ~f:(fun c (_, _, _, empty_it) ->
    let me ch = ch ==:. c in
    let t_push = t_ok &: i.t_push &: me i.t_ch
    and t_pop = t_ok &: i.t_pop &: me i.t_ch
    and h_push = h_ok &: i.h_push &: me i.h_ch
    and h_pop = h_ok &: i.h_pop &: me i.h_ch in
    let push = t_push |: h_push
    and pop = t_pop |: h_pop in
    let hd = List.nth_exn head c
    and tl = List.nth_exn tail c
    and f = List.nth_exn full c in
    hd <== r (mux2 empty_it (zero 11) (mux2 t_pop t_next (mux2 h_pop h_next hd)));
    tl <== r (mux2 empty_it (zero 11) (mux2 t_push t_next (mux2 h_push h_next tl)));
    (* full after a lone push that meets the head; a pop empties a word *)
    f <== r (~:empty_it &: mux2 (push &: ~:pop) (mux2 t_push t_meet h_meet) (f &: ~:pop)));
  let count = List.init channels ~f:(fun c ->
    count_of (List.nth_exn head c) (List.nth_exn tail c) (List.nth_exn full c) (List.nth_exn sizes c))
  in
  let addr ch push =
    pick bases ch +: wrap10 (mux2 push (pick tail ch) (pick head ch))
  in
  let level = count_of (pick head reg_ch) (pick tail reg_ch) (pick full reg_ch) (pick sizes reg_ch) in
  let rd_sel =
    mux
      reg_k
      [ select (pick bases reg_ch) 7 0
      ; uresize (select (pick bases reg_ch) 9 8) 8
      ; select (pick sizes reg_ch) 7 0
      ; uresize (select (pick sizes reg_ch) 10 8) 8
      ; select level 7 0
      ; uresize (select level 10 8) 8
      ; zero 8
      ]
  in
  let o : _ O.t =
    { has_data = concat_lsb has_data
    ; has_room = concat_lsb has_room
    ; t_ok
    ; t_addr = addr i.t_ch i.t_push
    ; h_ok
    ; h_addr = addr i.h_ch i.h_push
    ; rdata = r (mux2 in_range rd_sel (zero 8))
    }
  in
  let rdata_hi = uresize (r (mux2 (in_range &: (reg_k ==:. 4)) (select level 10 8) (zero 3))) 8 in
  o, { head; tail; count; full; size = sizes; base = bases; rdata_hi }
;;

let create ?no_push_conflict i = fst (create_with_monitor ?no_push_conflict i)

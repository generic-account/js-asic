(* Channels of the barrel chip: [channels] FIFOs (the package's,
   Chip_pkg.Pkg.channels: 8 at default, 6 at C and R5), each a ring of
   16-bit words in the data SRAM, with hardware pointers. Either side may
   push or pop any channel: the threads (one op per cycle, from the
   barrel's X stage) and the host (bchip.ml's data windows). The channel
   number is 3 bits (the ISA's field); a number >= [channels] is a channel
   that is always off.

   Rings are powers of two (docs/arch.md section 3.4). Per channel: base
   (10 bits) and k (4 bits): the ring is 2^k words (k = 0..10), any other
   k is off (never data, never room; reset is off). Word j of the ring is
   SRAM word (base & ~mask) | (j & mask), mask = 2^k - 1: the ring is the
   aligned block of 2^k words that holds base (base's low k bits are
   ignored; the image builder writes them 0). head and tail run free in
   k + 1 bits (mask1
   = 2^(k+1) - 1); count = (tail - head) & mask1, empty when tail = head,
   full when they differ in bit k only. Writing base, k or the reset
   register empties the channel, so the pointers are always consistent:
     off: head = tail = 0;  on: head, tail <= mask1, count <= 2^k
                                               (bchan_props.ml proves it)

   One push and one pop per channel per cycle. If both sides push (or both
   pop) one channel in the same cycle, the host's op is taken and the
   thread's is refused ([t_ok] low: its instruction blocks and retries).
   A push is taken if count < 2^k, a pop if count > 0 (before this cycle's
   ops: a push into a full channel is refused even when a pop frees a word
   in the same cycle).

   Ops take effect at the clock edge; [t_addr] / [h_addr] are the SRAM
   words of this cycle's op (push: the tail's word, pop: the head's) and
   h_addr is the head's word when the host is not pushing (its preview of
   the head word).

   Host registers at [base_addr] + 8 * ch (reg bus):
     +0 / +1  base low / high (bits 9:8)    +2  k (bits 3:0)    +3  (empties)
     +4 / +5  count low / high (read only)  +6  write: empty the channel
   Only count reads back (base and k read 0). *)
open! Base
open Hardcaml
open Signal

let channels = Chip_pkg.Pkg.current.channels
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
    { has_data : 'a [@bits channels]
    ; has_room : 'a [@bits channels]
    ; t_ok : 'a (* the thread's push / pop is taken *)
    ; t_addr : 'a [@bits 10]
    ; h_ok : 'a
    ; h_addr : 'a [@bits 10]
    ; rdata : 'a [@bits 8] (* count read back, registered *)
    }
  [@@deriving hardcaml]
end

(* the state, for the proofs *)
type monitor =
  { head : Signal.t list
  ; tail : Signal.t list
  ; count : Signal.t list (* derived: (tail - head) & mask1 *)
  ; k : Signal.t list
  ; base : Signal.t list
  ; rdata_hi : Signal.t
      (* hsnap (bchip.ml): at the read address of count low (+4), count's
         high byte, registered as [rdata]; otherwise 0 (base and k are the
         host's own, never torn) *)
  }

(* [no_push_conflict] (bchip, 1P with yield): a thread push is not
   refused for a host push of the same channel in the same cycle. There a
   host push goes only in a cycle with no thread op going (data1p's
   service), and a thread push whose channel has room goes, so the two
   never meet (bchan_props assumes it under yield); the term would close
   a loop t_ok -> the thread's request -> service -> h_push -> t_ok *)
let create_with_monitor ?(no_push_conflict = false) (i : _ I.t) =
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.reset () in
  let r ?enable d = reg spec ?enable d in
  let b = i.bus in
  let in_range = (b.addr >=:. base_addr) &: (b.addr <:. base_addr + (Hostmap.chan_stride * channels)) in
  let reg_ch = select b.addr 5 3
  and reg_k = select b.addr 2 0 in
  let wr k c = b.write &: in_range &: (reg_k ==:. k) &: (reg_ch ==:. c) in
  (* a pick by a 3-bit channel number; numbers >= channels read [off] *)
  let pick ?(off = gnd) l ch = mux ch (l @ List.init (8 - channels) ~f:(fun _ -> zero (width off))) in
  let bases =
    List.init channels ~f:(fun c ->
      let base = wire 10 in
      base <== r (mux2 (wr 0 c) (select base 9 8 @: b.wdata) (mux2 (wr 1 c) (sel_bottom b.wdata 2 @: select base 7 0) base));
      base)
  in
  (* k is held inverted, so the reset value (0) is k = 15: off *)
  let ks =
    List.init channels ~f:(fun c ->
      let kn = wire 4 in
      kn <== r (mux2 (wr 2 c) ~:(sel_bottom b.wdata 4) kn);
      ~:kn)
  in
  let empty_it c = wr 0 c |: wr 1 c |: wr 2 c |: wr 3 c |: wr 6 c in
  let on = List.map ks ~f:(fun k -> k <=:. 10) in
  (* the low k bits (10) and the low k + 1 bits (11) *)
  let masks = List.map ks ~f:(fun k -> log_shift srl (ones 10) (of_int ~width:4 10 -: k)) in
  let mask1 = List.map masks ~f:(fun m -> m @: vdd) in
  let head = List.init channels ~f:(fun _ -> wire 11)
  and tail = List.init channels ~f:(fun _ -> wire 11) in
  (* x = (tail ^ head) & mask1: empty if 0, full if bit k only *)
  let xs = List.map3_exn head tail mask1 ~f:(fun hd tl m1 -> (tl ^: hd) &: m1) in
  let has_data = List.map xs ~f:(fun x -> x <>:. 0) in
  let has_room =
    List.map3_exn xs mask1 on ~f:(fun x m1 o -> o &: (x <>: (m1 ^: srl m1 1)))
  in
  let h_ok = (i.h_push &: pick has_room i.h_ch) |: (i.h_pop &: pick has_data i.h_ch) in
  let same = i.h_ch ==: i.t_ch in
  let conflict =
    if no_push_conflict then same &: i.t_pop &: i.h_pop else same &: ((i.t_push &: i.h_push) |: (i.t_pop &: i.h_pop))
  in
  let t_ok = ~:conflict &: ((i.t_push &: pick has_room i.t_ch) |: (i.t_pop &: pick has_data i.t_ch)) in
  let ptr ch push = mux2 push (pick ~off:(zero 11) tail ch) (pick ~off:(zero 11) head ch) in
  (* one increment per side: the pointer its op moves, wrapped to k + 1 bits *)
  let next ch push = (ptr ch push +:. 1) &: pick ~off:(zero 11) mask1 ch in
  let t_next = next i.t_ch i.t_push
  and h_next = next i.h_ch i.h_push in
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
  let count = List.map3_exn head tail mask1 ~f:(fun hd tl m1 -> (tl -: hd) &: m1) in
  (* base's bits above the mask, the pointer's below it *)
  let addr ch push =
    let m = pick ~off:(zero 10) masks ch in
    (pick ~off:(zero 10) bases ch &: ~:m) |: (sel_bottom (ptr ch push) 10 &: m)
  in
  let level = pick ~off:(zero 11) count reg_ch in
  let rd_sel = mux reg_k [ zero 8; zero 8; zero 8; zero 8; select level 7 0; uresize (select level 10 8) 8; zero 8 ] in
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
  o, { head; tail; count; k = ks; base = bases; rdata_hi }
;;

let create ?no_push_conflict i = fst (create_with_monitor ?no_push_conflict i)

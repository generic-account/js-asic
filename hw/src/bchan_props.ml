(* Properties of the barrel chip's channel pointers (bchan.ml). All
   inputs free: the host bus (config writes, empties), the thread's and the
   host's push / pop requests; [legal] assumes each side asks for one op
   at a time (the barrel and bchip never ask for both; under yield, no
   host push of a channel whose thread push has room). [clear] is the
   block's reset, held in cycle 0. [ok] in every later cycle, for every
   channel, with size = 2^k when k <= 10, else 0 (off):

   1. ptrs: size = 0 -> head = tail = count = 0; else head and tail fit
      k + 1 bits, count <= size and count = (tail - head) mod 2^(k+1).
   2. flags: has_data = (count > 0), has_room = (count < size).
   3. ops: a taken op is legal (push: room, pop: data), the two sides never
      both push or both pop one channel in a cycle, and the SRAM word of a
      taken op is in the channel's ring: the aligned block of size words
      that holds base, at the pointer's word (push: tail, pop: head,
      mod size).
   4. count: a model counter, from the taken ops (t_ok / h_ok) and the host
      writes that empty a channel (decoded again here), equals count.
   A channel number >= Bchan.channels takes no op. *)
open! Base
open Hardcaml
open Signal

let name = "bchan_props"

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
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
    { ok : 'a
    ; legal : 'a
    }
  [@@deriving hardcaml]
end

(* yield (bchip: Bchan's [no_push_conflict]): the chip never pushes a
   channel from both sides in one cycle while the thread's has room *)
let yield_ = Chip_pkg.Pkg.yields Chip_pkg.Pkg.current

let create (i : _ I.t) : _ O.t =
  let o, m =
    Bchan.create_with_monitor
      ~no_push_conflict:yield_
      { clock = i.clock
      ; reset = i.clear
      ; bus = i.bus
      ; t_push = i.t_push
      ; t_pop = i.t_pop
      ; t_ch = i.t_ch
      ; h_push = i.h_push
      ; h_pop = i.h_pop
      ; h_ch = i.h_ch
      }
  in
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.clear () in
  let implies a b = ~:a |: b in
  let all l = List.fold l ~init:vdd ~f:( &: ) in
  let b = i.bus in
  (* the word is base + (ptr mod 1024) for a ptr < size *)
  (* the word of pointer p in the ring of [size] words holding base *)
  let word base size p =
    let m = sel_bottom (size -:. 1) 10 in
    (base &: ~:m) |: (sel_bottom p 10 &: m)
  in
  let per c =
    let hd = List.nth_exn m.head c
    and tl = List.nth_exn m.tail c
    and n = List.nth_exn m.count c
    and k = List.nth_exn m.k c
    and base = List.nth_exn m.base c in
    let on = k <=:. 10 in
    let size = mux2 on (log_shift sll (one 12) k) (zero 12) in
    let n12 = uresize n 12 in
    (* 2^(k+1) - 1 *)
    let mask1 = sel_bottom (size @: gnd) 12 -:. 1 in
    let fits x = (uresize x 12 &: ~:mask1) ==:. 0 in
    let modk1 x = uresize x 12 &: mask1 in
    let ptrs =
      mux2
        on
        (fits hd &: fits tl &: (n12 <=: size) &: (n12 ==: modk1 (tl -: hd)))
        ((hd ==:. 0) &: (tl ==:. 0) &: (n ==:. 0))
    in
    let flags = (bit o.has_data c ==: (n12 <>:. 0)) &: (bit o.has_room c ==: (n12 <: size)) in
    let t_me = i.t_ch ==:. c
    and h_me = i.h_ch ==:. c in
    let t_push = o.t_ok &: i.t_push &: t_me
    and t_pop = o.t_ok &: i.t_pop &: t_me
    and h_push = o.h_ok &: i.h_push &: h_me
    and h_pop = o.h_ok &: i.h_pop &: h_me in
    let ops =
      implies (t_push |: h_push) (n12 <: size)
      &: implies (t_pop |: h_pop) (n12 <>:. 0)
      &: ~:(t_push &: h_push)
      &: ~:(t_pop &: h_pop)
      &: implies t_push (o.t_addr ==: word base size tl)
      &: implies t_pop (o.t_addr ==: word base size hd)
      &: implies h_push (o.h_addr ==: word base size tl)
      &: implies h_pop (o.h_addr ==: word base size hd)
    in
    (* 4: the model counter *)
    let reg_at k = b.addr ==:. Bchan.base_addr + (8 * c) + k in
    let emptied = b.write &: List.fold [ 0; 1; 2; 3; 6 ] ~init:gnd ~f:(fun acc k -> acc |: reg_at k) in
    let push = t_push |: h_push
    and pop = t_pop |: h_pop in
    let mc =
      reg_fb spec ~width:12 ~f:(fun x ->
        mux2 emptied (zero 12) (x +: uresize push 12 -: uresize pop 12))
    in
    let name s x = x -- Printf.sprintf "ok_c%d_%s" c s in
    all [ name "1_ptrs" ptrs; name "2_flags" flags; name "3_ops" ops; name "4_count" (mc ==: n12) ]
  in
  (* channel numbers past the package's take no op *)
  let none_past =
    let past ch = if Bchan.channels >= 8 then gnd else ch >=:. Bchan.channels in
    ~:(o.t_ok &: past i.t_ch) &: ~:(o.h_ok &: past i.h_ch)
  in
  { ok = all ((none_past -- "ok_past") :: List.init Bchan.channels ~f:per)
  ; legal =
      ~:(i.t_push &: i.t_pop)
      &: ~:(i.h_push &: i.h_pop)
      &:
      if yield_
      then
        ~:(i.t_push &: i.h_push &: (i.t_ch ==: i.h_ch)
           &: mux i.t_ch (bits_lsb o.has_room @ List.init (8 - Bchan.channels) ~f:(fun _ -> gnd)))
      else vdd
  }
;;

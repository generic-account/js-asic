(* Properties of the barrel chip's channel pointers (bchan.ml). All
   inputs free: the host bus (config writes, empties), the thread's and the
   host's push / pop requests; [legal] assumes each side asks for one op
   at a time (the barrel and bchip never ask for both). [clear] is the
   block's reset, held in cycle 0. [ok] in every later cycle, for every
   channel:

   1. ptrs: size = 0 -> head = tail = count = 0; else head < size,
      tail < size, count <= size and tail = head + count (mod size).
   2. flags: has_data = (count > 0), has_room = (count < size).
   3. ops: a taken op is legal (push: room, pop: data), the two sides never
      both push or both pop one channel in a cycle, and the SRAM word of a
      taken op is in the channel's ring: (addr - base) mod 1024 < size.
   4. count: a model counter, from the taken ops (t_ok / h_ok) and the host
      writes that empty a channel (decoded again here), equals count. *)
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

let create (i : _ I.t) : _ O.t =
  let o, m =
    Bchan.create_with_monitor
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
  let in_ring addr base size = (uresize (addr -: base) 11 <: size) |: (size >:. 1024) in
  let per c =
    let hd = List.nth_exn m.head c
    and tl = List.nth_exn m.tail c
    and n = List.nth_exn m.count c
    and size = List.nth_exn m.size c
    and base = List.nth_exn m.base c in
    let sum = uresize hd 12 +: uresize n 12 in
    let wrapped = mux2 (sum >=: uresize size 12) (sum -: uresize size 12) sum in
    let ptrs =
      mux2
        (size ==:. 0)
        ((hd ==:. 0) &: (tl ==:. 0) &: ~:(List.nth_exn m.full c))
        ((hd <: size) &: (tl <: size) &: (n <=: size) &: (uresize tl 12 ==: wrapped)
         &: implies (List.nth_exn m.full c) (hd ==: tl))
    in
    let flags = (bit o.has_data c ==: (n <>:. 0)) &: (bit o.has_room c ==: (n <: size)) in
    let t_me = i.t_ch ==:. c
    and h_me = i.h_ch ==:. c in
    let t_push = o.t_ok &: i.t_push &: t_me
    and t_pop = o.t_ok &: i.t_pop &: t_me
    and h_push = o.h_ok &: i.h_push &: h_me
    and h_pop = o.h_ok &: i.h_pop &: h_me in
    let ops =
      implies (t_push |: h_push) (n <: size)
      &: implies (t_pop |: h_pop) (n <>:. 0)
      &: ~:(t_push &: h_push)
      &: ~:(t_pop &: h_pop)
      &: implies (t_push |: t_pop) (in_ring o.t_addr base size)
      &: implies (h_push |: h_pop) (in_ring o.h_addr base size)
    in
    (* 4: the model counter *)
    let reg_at k = b.addr ==:. Bchan.base_addr + (8 * c) + k in
    let emptied = b.write &: List.fold [ 0; 1; 2; 3; 6 ] ~init:gnd ~f:(fun acc k -> acc |: reg_at k) in
    let push = t_push |: h_push
    and pop = t_pop |: h_pop in
    let mc =
      reg_fb spec ~width:11 ~f:(fun x ->
        mux2 emptied (zero 11) (x +: uresize push 11 -: uresize pop 11))
    in
    let name s x = x -- Printf.sprintf "ok_c%d_%s" c s in
    all [ name "1_ptrs" ptrs; name "2_flags" flags; name "3_ops" ops; name "4_count" (mc ==: n) ]
  in
  { ok = all (List.init Bchan.channels ~f:per)
  ; legal = ~:(i.t_push &: i.t_pop) &: ~:(i.h_push &: i.h_pop)
  }
;;

(* Properties of the barrel chip's channel pointers (bchan.ml), at the
   package's tokens (bytes, cursor, thresh: CHIP_PKG). All inputs free: the
   host bus (config writes, empties, thresholds), the thread's and the
   host's push / pop requests and the thread's CHK sub-op; [legal] assumes
   each side asks for one op at a time (the barrel and bchip never ask for
   both; a CHK is not a push or a pop). [clear] is the block's reset, held
   in cycle 0. [ok] in every later cycle, for every channel (cap = size,
   or 2 * size on a bytes channel):

   1. ptrs: size = 0 -> head = tail = count = 0; else head < cap,
      tail < cap, count <= cap and tail = head + count (mod cap).
   2. flags: has_room = (count < cap); has_data (the thread's) = count > k,
      k the words taken (0 out of take mode).
   3. ops: a taken op is legal (push: room, pop: data; a host pop never in
      take mode), the two sides never both push or both pop one channel in
      a cycle, and the SRAM word of a taken op is in the channel's ring:
      (addr - base) mod 1024 < size.
   4. count: a model counter, from the taken ops (t_ok / h_ok), the
      COMMITs (minus k) and the host writes that empty a channel (decoded
      again here), equals count.
   5. cursor (channels 0, 1): a model of take and k from the sub-ops and
      the take-mode pops: take is the model's; in take mode k <= count,
      rd = head + k (mod cap) and moved = (k > 0); out of it, not moved.
   6. thresh (channels 2, 3): flag j = count < thr_j, thr_j a model of the
      host's writes. *)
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
    ; t_cur : 'a [@bits 2]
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
      ; t_cur = i.t_cur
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
    and cap = List.nth_exn m.cap c
    and base = List.nth_exn m.base c in
    let pw = Bchan.pw in
    let w = pw + 1 in
    let wrap x = mux2 (x >=: uresize cap w) (x -: uresize cap w) x in
    let ptrs =
      mux2
        (size ==:. 0)
        ((hd ==:. 0) &: (tl ==:. 0) &: ~:(List.nth_exn m.full c))
        ((hd <: cap) &: (tl <: cap) &: (n <=: cap) &: (uresize tl w ==: wrap (uresize hd w +: uresize n w))
         &: implies (List.nth_exn m.full c) (hd ==: tl))
    in
    let t_me = i.t_ch ==:. c
    and h_me = i.h_ch ==:. c in
    let cur k = t_me &: (i.t_cur ==:. Bisa.chk_sub_code k) in
    let reg_at k = b.addr ==:. Bchan.base_addr + (8 * c) + k in
    let emptied = b.write &: List.fold [ 0; 1; 2; 3; 6 ] ~init:gnd ~f:(fun acc k -> acc |: reg_at k) in
    let take = List.nth_exn m.take c in
    (* 5: the take model (k: mk) *)
    let mk = wire pw in
    let t_push = o.t_ok &: i.t_push &: t_me
    and t_pop = o.t_ok &: i.t_pop &: t_me
    and h_push = o.h_ok &: i.h_push &: h_me
    and h_pop = o.h_ok &: i.h_pop &: h_me in
    let cursor =
      if not (Bchan.has_cursor c)
      then (
        mk <== zero pw;
        vdd)
      else (
        let g_take = wire 1 in
        g_take <== reg spec (~:emptied &: (cur Bisa.Mark |: (g_take &: ~:(cur Bisa.Commit) &: ~:(cur Bisa.Rewind))));
        mk
        <== reg spec
              (mux2
                 (emptied |: cur Bisa.Mark |: cur Bisa.Commit |: cur Bisa.Rewind)
                 (zero pw)
                 (mux2 (t_pop &: take) (mk +:. 1) mk));
        let rd = List.nth_exn m.rd c
        and moved = List.nth_exn m.moved c in
        (take ==: g_take)
        &: implies take ((mk <=: n) &: (uresize rd w ==: wrap (uresize hd w +: uresize mk w)) &: (moved ==: (mk <>:. 0)))
        &: implies ~:take ((mk ==:. 0) &: ~:moved))
    in
    let flags = (bit o.has_data c ==: (n >: mk)) &: (bit o.has_room c ==: (n <: cap)) in
    let ops =
      implies (t_push |: h_push) (n <: cap)
      &: implies t_pop (n >: mk)
      &: implies h_pop ((n <>:. 0) &: ~:take)
      &: ~:(t_push &: h_push)
      &: ~:(t_pop &: h_pop)
      &: implies (t_push |: t_pop) (in_ring o.t_addr base size)
      &: implies (h_push |: h_pop) (in_ring o.h_addr base size)
    in
    (* 4: the model counter *)
    let push = t_push |: h_push
    and pop = (t_pop &: ~:take) |: h_pop in
    let commit = cur Bisa.Commit &: take in
    let mc =
      reg_fb spec ~width:pw ~f:(fun x ->
        mux2 emptied (zero pw) (x +: uresize push pw -: uresize pop pw -: mux2 commit mk (zero pw)))
    in
    (* 6: the threshold *)
    let thr =
      if not (Bchan.has_thr c)
      then vdd
      else (
        let j = c - Bisa.thr_first in
        let a = Hostmap.chan_thr_base + (2 * j) in
        let t =
          reg_fb spec ~width:pw ~f:(fun t ->
            mux2 (b.write &: (b.addr ==:. a)) (select t (pw - 1) 8 @: b.wdata)
              (mux2 (b.write &: (b.addr ==:. a + 1)) (sel_bottom b.wdata (pw - 8) @: select t 7 0) t))
        in
        (t ==: List.nth_exn m.thr_reg j) &: (bit o.thr j ==: (n <: t)))
    in
    let name s x = x -- Printf.sprintf "ok_c%d_%s" c s in
    all
      [ name "1_ptrs" ptrs; name "2_flags" flags; name "3_ops" ops; name "4_count" (mc ==: n); name "5_cursor" cursor
      ; name "6_thr" thr
      ]
  in
  { ok = all (List.init Bchan.channels ~f:per)
  ; legal =
      ~:(i.t_push &: i.t_pop) &: ~:(i.h_push &: i.h_pop) &: implies (i.t_cur <>:. 0) (~:(i.t_push) &: ~:(i.t_pop))
  }
;;

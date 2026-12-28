(* Properties of the 1P packages' data SRAM arbiter (data1p.ml), with a
   model of the 1P macro (registered read, held when not read; one op a
   cycle) at aw = 3, dw = 4; every input free, [clear] (the reset) held in
   cycle 0, the contract [legal]: the threads' request is one op (ren and
   wen not both, only with t_req). Proved:
   1. The threads first: with t_req the macro port is the threads'
      request, unchanged (their timing is the 2P chip's).
   2. One op a cycle: never ren and wen together.
   3. Coherence: the buffer holds the macro's word, qv => q = mem[qa]; so
      hit => q = mem[ra] (the host's preview is the SRAM's word).
   4. The host's write: pending until it goes; it goes in the first cycle
      with no thread request and no pop (service), and then a data word is
      in mem[addr] after the edge (a push: at bchan's ring word if taken).
   5. The fetch: with want, no hit, no fill, no write pending and no
      thread request, the macro reads ra in this cycle; the next cycle
      fills the buffer at that word, valid the cycle after (so a host
      that waits sees it: hit, unless its address moved).
   6. No host op in a thread cycle: a host write or fetch only without
      t_req. *)
open! Base
open Hardcaml
open Signal

let name = "data1p_props"
let aw = 3
let dw = 4

module D = Data1p.Make (struct
    let aw = aw
    let dw = dw
  end)

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; t_req : 'a
    ; t_addr : 'a [@bits aw]
    ; t_ren : 'a
    ; t_wen : 'a
    ; t_din : 'a [@bits dw]
    ; h_wr : 'a
    ; h_push : 'a
    ; h_waddr : 'a [@bits aw]
    ; h_wdata : 'a [@bits dw]
    ; h_pop : 'a
    ; want : 'a
    ; ra : 'a [@bits aw]
    ; ch_addr : 'a [@bits aw]
    ; ch_ok : 'a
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

let ( ==> ) a b = ~:a |: b

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~reset:i.clear () in
  let r ?enable d = reg spec ?enable d in
  let dout = wire dw in
  let o =
    D.create
      { D.I.clock = i.clock
      ; reset = i.clear
      ; t_req = i.t_req
      ; t_addr = i.t_addr
      ; t_ren = i.t_ren
      ; t_wen = i.t_wen
      ; t_din = i.t_din
      ; h_wr = i.h_wr
      ; h_push = i.h_push
      ; h_waddr = i.h_waddr
      ; h_wdata = i.h_wdata
      ; h_pop = i.h_pop
      ; want = i.want
      ; ra = i.ra
      ; ch_addr = i.ch_addr
      ; ch_ok = i.ch_ok
      ; dout
      }
  in
  (* the macro: words, registered read *)
  let n = 1 lsl aw in
  let mem = List.init n ~f:(fun k -> r ~enable:(o.wen &: (o.addr ==:. k)) o.din) in
  let at a = mux a mem in
  dout <== r ~enable:o.ren (at o.addr);
  let legal = ~:(i.t_ren &: i.t_wen) &: ((i.t_ren |: i.t_wen) ==> i.t_req) in
  (* ghosts: the pending write as latched (and whether one is), the fetch *)
  let g_pend = r (i.h_wr |: (o.pend &: ~:(o.service))) in
  let g_push = r ~enable:i.h_wr i.h_push
  and g_addr = r ~enable:(i.h_wr &: ~:(i.h_push)) i.h_waddr
  and g_data = r ~enable:i.h_wr i.h_wdata in
  let fetch = o.ren &: ~:(i.t_req) in
  let fetch_a = r ~enable:fetch o.addr in
  let fetched = r fetch in
  (* the data write that went last cycle (its word) *)
  let wrote = r (o.service &: ~:g_push) in
  let p1 =
    i.t_req ==> ((o.addr ==: i.t_addr) &: (o.ren ==: i.t_ren) &: (o.wen ==: i.t_wen) &: (o.din ==: i.t_din))
  in
  let p2 = ~:(o.ren &: o.wen) in
  let p3 = (o.qv ==> (o.q ==: at o.qa)) &: (o.hit ==> (o.q ==: at i.ra)) in
  let p4 =
    (o.pend ==: g_pend)
    &: (o.service ==: (o.pend &: ~:(i.t_req) &: ~:(i.h_pop)))
    &: ((o.service &: ~:g_push) ==> (o.wen &: (o.addr ==: g_addr) &: (o.din ==: g_data)))
    &: ((o.service &: g_push) ==> ((o.addr ==: i.ch_addr) &: (o.wen ==: i.ch_ok) &: (o.din ==: g_data) &: o.push))
    &: (wrote ==> (at (r g_addr) ==: r g_data))
  in
  let p5 =
    ((i.want &: ~:(o.hit) &: ~:(o.pend) &: ~:(i.t_req) &: ~:(r fetch))
     ==> (o.ren &: (o.addr ==: i.ra)))
    &: (fetched ==> ((o.qa ==: fetch_a) &: o.qf))
    &: (r fetched ==> o.qv)
  in
  let p6 = i.t_req ==> ~:(o.service) in
  (* helpers for induction: a fill in flight is not valid yet, and its
     word is what the macro outputs now unless written since; the
     arbiter's latched write is the ghosts' *)
  let h = (o.qf ==> (~:(o.qv) &: (dout ==: at o.qa))) &: (o.qf ==: fetched) in
  let h2 = (o.wp ==: g_push) &: (o.wa ==: g_addr) &: (o.wd ==: g_data) in
  { ok = p1 &: p2 &: p3 &: p4 &: p5 &: p6 &: h &: h2; legal }
;;

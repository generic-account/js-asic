(* Properties of host_spi.ml's byte snapshot ([?snap], chip token
   "hsnap", rev-chip #5), every input free (the pins, rdata, the high byte
   [hi] and its valid), [clear] held in cycle 0. Ghosts: at each read data
   byte's sample (its first rise) the address, [hi] and its valid. Proved:
   1. The pair is untorn: while the address is the one after the last
      sample's (the odd partner of an even address with [hi] valid, in the
      same frame), the byte shown (bit 7's preview and the 7 bits the
      shift register takes at the sample) is [hi] as it was in the cycle
      of the even byte's sample, the cycle whose rdata the even byte took.
   2. Nothing else changes: when the kept byte is not shown, the byte
      shown is rdata.
   3. The kept byte is shown only for that partner: between bytes (count
      0), only at the address after the sample's.
   bchip.ml gives [hi] aligned with rdata (the same registered address);
   hw/test_pkg checks it on the chip (hsnap). *)
open! Base
open Hardcaml
open Signal

let name = "host_snap_props"

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; sclk : 'a
    ; cs_n : 'a
    ; mosi : 'a
    ; rdata : 'a [@bits 8]
    ; hi : 'a [@bits 8]
    ; hi_valid : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let ( ==> ) a b = ~:a |: b

let create (i : _ I.t) : _ O.t =
  let o, (selected, _rise, _mosi, count), m =
    Host_spi.create_with_monitor
      ~snap:{ With_valid.valid = i.hi_valid; value = i.hi }
      { Host_spi.I.clock = i.clock; clear = i.clear; sclk = i.sclk; cs_n = i.cs_n; mosi = i.mosi; slave = { rdata = i.rdata } }
  in
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let frame = Reg_spec.create ~clock:i.clock ~clear:(i.clear |: ~:selected) () in
  let addr = o.bus.addr in
  let even = ~:(lsb addr) in
  let g_a = reg spec ~enable:m.sample addr
  and g_hi = reg spec ~enable:m.sample i.hi
  and g_v = reg frame ~enable:m.sample (even &: i.hi_valid) in
  let partner = g_v &: (addr ==: g_a +:. 1) in
  let p1 = (partner &: (count ==:. 0)) ==> (m.eff ==: g_hi) in
  let p2 = ~:(m.kept) ==> (m.eff ==: i.rdata) in
  let p3 = (m.kept &: (count ==:. 0)) ==> partner in
  (* induction helpers: the kept byte is the ghost's; after a sample the
     address is the sample's until the byte ends, then the next (or the
     same, fixed) *)
  let h = (m.kept ==: (g_v &: ~:(m.fixed))) &: (m.kept ==> (m.eff ==: g_hi)) in
  let h2 =
    g_v
    ==> (m.in_read
         &: ((count <>:. 0) ==> (addr ==: g_a))
         &: ((count ==:. 0) ==> (addr ==: mux2 m.fixed g_a (g_a +:. 1))))
  in
  List.iter
    [ p1, "check_p1"; p2, "check_p2"; p3, "check_p3"; h, "check_h"; h2, "check_h2"; m.kept, "g_kept"; g_v, "g_v"; g_a, "g_a"; count, "g_count"; addr, "g_addr"; m.fixed, "g_fixed"; m.in_read, "g_in_read"; m.sample, "g_sample" ]
    ~f:(fun (x, n) -> ignore (x -- n : Signal.t));
  { ok = p1 &: p2 &: p3 &: h &: h2 }
;;

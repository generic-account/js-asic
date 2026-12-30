(* Free pins and slave response. Check synchronized events, including
   arbitrarily short phases, without assuming a well-behaved host. *)
open! Base
open Hardcaml
open Signal
let name = "host_spi_props"
module I = Host_spi.I
module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let o, (selected, rise, mosi, count), _ = Host_spi.create_with_monitor i in
  let b = o.bus in
  let strobe = b.write |: b.read in
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  (* Track the last seven samples individually, newest first. Check the
     history even between writes to make the invariant inductive. *)
  let rec history n x =
    if n = 0 then [] else
      let delayed = reg spec ~enable:rise x in
      delayed :: history (n - 1) delayed
  in
  let expected = concat_lsb (mosi :: history 7 mosi) in
  (* Saturating count of rises since any access. A frame boundary
     restarts the count, so it cannot shorten the required interval. *)
  let gap_spec = Reg_spec.create ~clock:i.clock ~clear:(i.clear |: ~:selected |: strobe) () in
  let gap = reg_fb gap_spec ~width:3 ~f:(fun x ->
    mux2 (rise &: (x <>:. 7)) (x +:. 1) x) in
  { ok =
      (selected |: (~:strobe &: ~:(o.miso_oe)))
      &: (~:(i.cs_n) |: ~:(o.miso_oe))
      &: ~:(b.read &: b.write)
      &: (gap >=: count)
      &: (~:strobe |: (rise &: (gap ==:. 7)))
      &: (b.wdata ==: expected)
  }
;;

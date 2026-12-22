(* Properties of [Crc]. All inputs are free, including the configuration
   (width, poly, init, xor_out may change in any cycle); [ok] must be 1 in
   every cycle after the first ([clear] is held in cycle 0).

   Two CRC units get the same width and the same strobes:
     tx  sends: its [check] is 0, [send] is the free [advance];
     rx  checks: its [check] is [advance], [send] is 0, and the bit it
         checks is tx's [send_bit], inverted when the free input [flip]
         is high.
   rx's poly, init and xor_out are tx's with free junk in the bits at
   and above [width].
   1. Masking: tx and rx always have the same CRC register and the same
      [send_bit] (the junk never matters).
   2. Send/check agree: rx's [ok] is 1 exactly when no flipped bit was
      checked since the last [start] (or [clear]), for any width and poly.
      So a check of the bits [send_bit] produced keeps [ok], and any
      wrong bit clears it. *)
open! Base
open Hardcaml
open Signal

let name = "crc_props"

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; width_m1 : 'a [@bits 5]
    ; poly : 'a [@bits 32]
    ; init : 'a [@bits 32]
    ; xor_out : 'a [@bits 32]
    ; junk_poly : 'a [@bits 32]
    ; junk_init : 'a [@bits 32]
    ; junk_xor_out : 'a [@bits 32]
    ; start : 'a
    ; feed : 'a
    ; advance : 'a
    ; data : 'a
    ; flip : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t = { ok : 'a } [@@deriving hardcaml]
end

let create (i : _ I.t) : _ O.t =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let above_width = ~:(Crc.mask_of_width i.width_m1) in
  let unit ~poly ~init ~xor_out ~check ~send ~data =
    Crc.create_with_reg
      { Crc.I.clock = i.clock
      ; clear = i.clear
      ; width_m1 = i.width_m1
      ; poly
      ; init
      ; xor_out
      ; start = i.start
      ; feed = i.feed
      ; check
      ; send
      ; data
      }
  in
  let tx, tx_crc =
    unit
      ~poly:i.poly
      ~init:i.init
      ~xor_out:i.xor_out
      ~check:gnd
      ~send:i.advance
      ~data:i.data
  in
  (* rx feeds [data] like tx, and checks tx's bit (maybe flipped) *)
  let checks = i.advance &: ~:(i.start |: i.feed) in
  let rx, rx_crc =
    unit
      ~poly:(i.poly ^: (i.junk_poly &: above_width))
      ~init:(i.init ^: (i.junk_init &: above_width))
      ~xor_out:(i.xor_out ^: (i.junk_xor_out &: above_width))
      ~check:i.advance
      ~send:gnd
      ~data:(mux2 checks (tx.send_bit ^: i.flip) i.data)
  in
  let flipped = wire 1 in
  flipped <== reg spec (~:(i.start) &: (flipped |: (checks &: i.flip)));
  let masking_ok = (tx_crc ==: rx_crc) &: (tx.send_bit ==: rx.send_bit) in
  let check_ok = rx.ok ==: ~:flipped in
  { O.ok = masking_ok &: check_ok }
;;

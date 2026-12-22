(* Bit-serial CRC of run-time width 1..32.

   Definition (as in the DSL spec): from reg = init, for each data bit b
   in wire order
     f = b xor reg[width-1];  reg = (reg << 1) xor (f ? poly : 0)
   and the CRC sent is reg xor xor_out, bit width-1 first. Only bits
   0..width-1 of reg, poly, init and xor_out count; the bits at and above
   [width] never affect anything. Parity is width 1, poly 1 (even parity;
   xor_out 1 for odd).

   Configuration inputs (the engine's registers; hold them steady from
   [start] to the end of the trailer)
     width_m1  width - 1 (0..31 for widths 1..32)
     poly, init, xor_out

   Operations: one strobe per cycle. If several are high, the first in
   this list wins ([send] and [check] together act as [check]).
     start   reg := init; ok := 1
     feed    one data bit [data] goes through the definition above
     check   compare [data] with [send_bit]: on a mismatch ok := 0;
             then go to the next CRC bit (as [send])
     send    go to the next CRC bit
   The trailer is the [width] [send]s or [check]s after the last [feed].
   [send] and [check] shift the CRC sent (reg xor xor_out) left by one,
   so the next CRC bit is always at position width-1.

   Outputs
     send_bit  the next CRC bit to send: bit width-1 of (reg xor xor_out).
               Combinational from the CRC register and the width_m1 /
               xor_out inputs: the engine sends it in the same cycle as
               the [send] strobe that moves past it.
     ok        sticky match flag (a register): set by [start] and [clear],
               cleared by a [check] mismatch.

   [clear] sets reg := 0 and ok := 1. *)
open! Base
open Hardcaml
open Signal

module I = struct
  type 'a t =
    { clock : 'a
    ; clear : 'a
    ; width_m1 : 'a [@bits 5]
    ; poly : 'a [@bits 32]
    ; init : 'a [@bits 32]
    ; xor_out : 'a [@bits 32]
    ; start : 'a
    ; feed : 'a
    ; check : 'a
    ; send : 'a
    ; data : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { send_bit : 'a
    ; ok : 'a
    }
  [@@deriving hardcaml]
end

(* Bit k of the result is 1 for k < width. *)
let mask_of_width width_m1 =
  concat_lsb (List.init 32 ~f:(fun k -> width_m1 >=:. k))
;;

(* Bit width-1 of [x]. *)
let top_bit width_m1 x = mux width_m1 (bits_lsb x)

(* The outputs, plus the CRC register, for the properties. *)
let create_with_reg (i : _ I.t) =
  let spec = Reg_spec.create ~clock:i.clock ~clear:i.clear () in
  let mask = mask_of_width i.width_m1 in
  let crc = wire 32 in
  let sent = crc ^: i.xor_out in
  let send_bit = top_bit i.width_m1 sent in
  (* feed *)
  let f = i.data ^: top_bit i.width_m1 crc in
  let fed = (sll crc 1 ^: mux2 f i.poly (zero 32)) &: mask in
  (* send or check: shift the CRC sent, keep reg = sent xor xor_out *)
  let shifted = (sll sent 1 ^: i.xor_out) &: mask in
  let advance = i.send |: i.check in
  crc
  <== reg
        spec
        (mux2
           i.start
           (i.init &: mask)
           (mux2 i.feed fed (mux2 advance shifted crc)));
  let mismatch = i.check &: ~:(i.start |: i.feed) &: (i.data <>: send_bit) in
  let ok = wire 1 in
  ok <== reg (Reg_spec.override spec ~clear_to:vdd) (i.start |: (ok &: ~:mismatch));
  { O.send_bit; ok }, crc
;;

let create i = fst (create_with_reg i)

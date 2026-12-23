(* Bit-serial CRC of run-time width 1..32.

   Definition (as in the DSL spec): from reg = init, for each data bit b
   in wire order
     f = b xor reg[width-1];  reg = (reg << 1) xor (f ? poly : 0)
   and the CRC sent is reg xor xor_out, bit width-1 first. Only bits
   0..width-1 of reg, poly, init, xor_out and residue count; the bits at
   and above [width] never affect anything. Parity is width 1, poly 1
   (even parity; xor_out 1 for odd).

   Configuration inputs (the engine's registers; hold them steady from
   [start] to the end of the trailer)
     width_m1  width - 1 (0..31 for widths 1..32)
     poly, init, xor_out
     residue   x^width * xor_out mod G (G = x^width + poly): the register
               after feeding xor_out's bits, bit width-1 first, from 0

   Operations, in one cycle: [start] (reg := init, ok := 1), then on that
   register the first of
     feed    one data bit [data] goes through the definition above
     check   compare [data] with [send_bit]: on a mismatch ok := 0;
             then go to the next CRC bit (as [send])
     send    go to the next CRC bit
   ([send] and [check] together act as [check].) So [start] with [feed]
   feeds [data] from init. The trailer is the [width] [send]s or [check]s
   after the last [feed]. [send] and [check] shift the CRC sent (reg xor
   xor_out) left by one, so the next CRC bit is always at position
   width-1.

   Outputs (combinational, for this cycle's operations)
     send_bit    the next CRC bit to send: bit width-1 of (reg xor
                 xor_out), reg after a [start] in this cycle
     ok          the match flag after this cycle's [check] (a register
                 holds it: set by [start] and [clear], cleared by a
                 mismatch)
     at_residue  reg = residue after this cycle's operations

   Residue. A reader that feeds the data and then the [width] CRC bits
   (feed, not check: a stream ~count, where the trailer's place is not
   known) ends at residue iff the CRC bits were right, when poly bit 0
   is 1 (G(0) = 1: every standard CRC, and parity). Feeding w bits T from
   reg s gives x^w (s + T) mod G, so the right T (s xor xor_out) gives
   residue, and a wrong one T + E (E <> 0, degree < w) residue + x^w E,
   where x^w E <> 0 mod G as x is invertible mod G iff G(0) = 1. With
   poly bit 0 = 0 (G = x^a H), every E that H divides passes too: there
   a residue check is not sound; compare instead (a w-bit delay line of
   the bits read and a second CRC register fed from its end, w bits
   behind: the last w bits are right iff they equal its reg xor
   xor_out), or the language rejects an even poly in a crc that ends in
   a stream ~count. A [check] (the trailer's place known) is sound for
   any poly.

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
    ; residue : 'a [@bits 32]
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
    ; at_residue : 'a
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
  let crc = wire 32 and ok = wire 1 in
  (* the register this cycle's operation starts from *)
  let base = mux2 i.start (i.init &: mask) crc in
  let sent = base ^: i.xor_out in
  let send_bit = top_bit i.width_m1 sent in
  (* feed *)
  let f = i.data ^: top_bit i.width_m1 base in
  let fed = (sll base 1 ^: mux2 f i.poly (zero 32)) &: mask in
  (* send or check: shift the CRC sent, keep reg = sent xor xor_out *)
  let shifted = (sll sent 1 ^: i.xor_out) &: mask in
  let next = mux2 i.feed fed (mux2 (i.send |: i.check) shifted base) in
  crc <== reg spec next;
  let mismatch = i.check &: ~:(i.feed) &: (i.data <>: send_bit) in
  let ok_next = (i.start |: ok) &: ~:mismatch in
  ok <== reg (Reg_spec.override spec ~clear_to:vdd) ok_next;
  let at_residue = (next ^: i.residue) &: mask ==:. 0 in
  { O.send_bit; ok = ok_next; at_residue }, crc
;;

let create i = fst (create_with_reg i)

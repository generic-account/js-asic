(* Properties of [Crc]. All inputs are free, including the configuration
   (width, poly, init, xor_out, residue may change in any cycle); [ok]
   must be 1 in every cycle after the first ([clear] is held in cycle 0).

   Units get the same width and [start] / [feed] strobes:
     tx  sends: its [check] is 0, [send] is the free [advance];
     rx  checks: its [check] is [advance], [send] is 0, and the bit it
         checks is tx's [send_bit], inverted when the free input [flip]
         is high;
     ur  reads a trailer as data (an until stream): it feeds what tx
         sends, so its [feed] is [feed] or [advance];
     z   computes the residue: started at 0 by tx's first send after a
         start or feed, it is fed xor_out's bit width-1-j at tx's send j.
   rx's poly, init, xor_out and residue are tx's with free junk in the
   bits at and above [width].
   1. Masking: tx and rx always have the same CRC register, [send_bit]
      and [at_residue] (the junk never matters).
   2. Send/check agree: rx's [ok] is 1 exactly when no flipped bit was
      checked since the last [start] (or [clear]), this cycle's check
      included, for any width and poly.
   3. Definition: while only [start] and [feed] were used since a start,
      tx's register is the definition's (a model of it, written again),
      [start] and [feed] in one cycle included.
   4. Residue: [at_residue] is reg = residue after the cycle; and with
      the configuration steady since the last start, after j = 1..width
      sends since the last start or feed (no send before that feed),
        ur xor z = tx xor xor_out xor (xor_out << j)   (within width)
      so at j = width (tx = xor_out) ur = z: a reader fed the right
      trailer ends at z, the residue as defined, whatever the data. *)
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
    ; residue : 'a [@bits 32]
    ; junk_poly : 'a [@bits 32]
    ; junk_init : 'a [@bits 32]
    ; junk_xor_out : 'a [@bits 32]
    ; junk_residue : 'a [@bits 32]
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
  let mask = Crc.mask_of_width i.width_m1 in
  let above_width = ~:mask in
  let unit ?(init = i.init) ?(start = i.start) ?(poly = i.poly) ?(xor_out = i.xor_out)
      ?(residue = i.residue) ~feed ~check ~send data =
    Crc.create_with_reg
      { Crc.I.clock = i.clock; clear = i.clear; width_m1 = i.width_m1; poly; init; xor_out
      ; residue; start; feed; check; send; data }
  in
  let tx, tx_crc = unit ~feed:i.feed ~check:gnd ~send:i.advance i.data in
  (* rx feeds [data] like tx, and checks tx's bit (maybe flipped) *)
  let checks = i.advance &: ~:(i.feed) in
  let junk j = j &: above_width in
  let rx, rx_crc =
    unit
      ~poly:(i.poly ^: junk i.junk_poly)
      ~init:(i.init ^: junk i.junk_init)
      ~xor_out:(i.xor_out ^: junk i.junk_xor_out)
      ~residue:(i.residue ^: junk i.junk_residue)
      ~feed:i.feed ~check:i.advance ~send:gnd
      (mux2 checks (tx.send_bit ^: i.flip) i.data)
  in
  (* 1, 2 *)
  let flipped = wire 1 in
  let flipped_now = (~:(i.start) &: flipped) |: (checks &: i.flip) in
  flipped <== reg spec flipped_now;
  let masking_ok =
    (tx_crc ==: rx_crc) &: (tx.send_bit ==: rx.send_bit) &: (tx.at_residue ==: rx.at_residue)
  in
  let check_ok = rx.ok ==: ~:flipped_now in
  (* 3: the definition, from reg = init, feeds only *)
  let model = wire 32 and fed_only = wire 1 in
  let from = mux2 i.start (i.init &: mask) model in
  let f = i.data ^: Crc.top_bit i.width_m1 from in
  model <== reg spec (mux2 i.feed ((sll from 1 ^: mux2 f i.poly (zero 32)) &: mask) from);
  fed_only <== reg spec ((i.start |: fed_only) &: ~:(i.advance));
  let definition_ok = ~:fed_only |: (tx_crc ==: model) in
  (* 4 *)
  let sends = i.advance &: ~:(i.feed) in
  (* j: sends since the last start or feed (saturating at 33) *)
  let j = wire 6 and steady = wire 1 in
  let j_now = mux2 i.start (zero 6) j in
  j <== reg spec (mux2 i.feed (zero 6) (mux2 (sends &: (j_now <=:. 32)) (j_now +:. 1) j_now));
  let cfg = concat_msb [ i.width_m1; i.poly; i.init; i.xor_out ] in
  let same = cfg ==: reg spec cfg in
  steady <== reg spec (i.start |: (steady &: same));
  let ur, ur_crc =
    unit ~feed:(i.feed |: i.advance) ~check:gnd ~send:gnd (mux2 sends tx.send_bit i.data)
  in
  let _, z_crc =
    unit ~init:(zero 32) ~start:(sends &: (j_now ==:. 0)) ~feed:sends ~check:gnd ~send:gnd
      (mux (i.width_m1 -: uresize j_now 5) (bits_lsb i.xor_out))
  in
  (* ur = tx when the window starts: no send since the start but these *)
  let clean = wire 1 in
  clean <== reg spec (i.start |: (clean &: ~:(i.feed &: (j_now <>:. 0))));
  let in_window = clean &: (j >=:. 1) &: (j <=: uresize i.width_m1 6 +:. 1) in
  let x_shifted = log_shift sll i.xor_out j in
  let residue_ok =
    (~:(steady &: same &: in_window)
     |: ((ur_crc ^: z_crc) &: mask ==: ((tx_crc ^: i.xor_out ^: x_shifted) &: mask)))
    (* helper: before the window, ur = tx *)
    &: (~:(clean &: (j ==:. 0)) |: (ur_crc ==: tx_crc))
  in
  (* at_residue, registered: reg = residue after the cycle *)
  let at_residue_ok =
    ~:(reg spec vdd)
    |: (reg spec ur.at_residue ==: ((ur_crc ^: reg spec i.residue) &: reg spec mask ==:. 0))
  in
  { O.ok =
      (masking_ok -- "ok_1_masking")
      &: (check_ok -- "ok_2_check")
      &: (definition_ok -- "ok_3_definition")
      &: (residue_ok -- "ok_4_residue")
      &: (at_residue_ok -- "ok_4_at_residue")
  }
;;

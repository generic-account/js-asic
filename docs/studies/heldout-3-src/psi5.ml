(* PSI5 (Peripheral Sensor Interface 5, Technical Specification v2.1),
   synchronous mode: sensors answering an ECU's sync pulses in time slots,
   and the ECU, on one chip.

   From the spec (section numbers of v2.1, "Physical layer" and "Data link
   layer"):
   - sensor -> ECU: current modulation; here a digital output, high = the
     modulation current on (the transceiver turns it into current).
   - bit rate 125 kbit/s (T_bit = 8 us = 480 cycles); 189 kbit/s is the
     option (not used here).
   - bit coding: Manchester, "a logical 0 is a rising edge and a logical 1
     a falling edge in the middle of the bit" (the reverse of IEEE 802.3,
     whose 1 is low then high: the DSL's [Manchester]). Idle = quiescent
     current (low).
   - frame: 2 start bits "00", 10 data bits LSB first, then a 3-bit CRC
     (g(x) = x^3 + x + 1, start value 111, over the data bits only, sent
     MSB first) or one even parity bit.
   - sync mode: the ECU modulates the supply voltage (a sync pulse); the
     sensor's trigger point is the pulse's rising edge crossing the trigger
     threshold, modelled as a digital input's rise. Each sensor starts its
     frame t_slot after the trigger; slot times are application profile
     values (e.g. PSI5-P10P-500/3L: a 500 us sync period, 3 slots). Here
     the slot start is a param (cycles), example values in the bench (a
     2-slot 500 us layout: 50 us and 200 us); the sync pulse is 25 us wide
     (an example inside the profile's range; only its rise matters here).

   WORKAROUND (dsl-v4): no inverted line. The PSI5 polarity is the
   complement of the line's Manchester, so the sensor sends the complement
   of every bit (start bits 11, ~data, ~CRC) and the ECU reads the
   complement. The line's [crc] item would then cover the complemented
   bits, so the CRC is worked out in software: OCaml runs the CRC register
   symbolically at build time and writes each CRC bit as an XOR of data
   bits (and a constant). The tidier workaround, the line on an internal
   pin and a [copy ~inverted:true] onto the real one (and the bus read
   through an inverted copy onto a uio pin), keeps the [crc] item and
   passes both checkers, but fails on the RTL: bchip has no copy path
   (compile/barrel_image.ml: "copies: bchip has no copy path"; e2e
   FAIL, see results_psi5.md). *)
open Protodsl.Proto

let t_bit = us 8 (* 125 kbit/s *)
(* the CRC register (x^3 + x + 1, start 111; the DSL's [crc] rule: f = b
   xor r2, r = (r << 1) xor (f ? 011 : 0)) run on symbols: each bit an XOR
   of data bits and a constant, over the 10 data bits in wire order (d0
   first) *)
let crc3_forms =
  let xor (a, c) (b, d) = (List.filter (fun i -> not (List.mem i b)) a @ List.filter (fun i -> not (List.mem i a)) b, c <> d) in
  let r = Array.make 3 ([], true) in
  for i = 0 to 9 do
    let f = xor ([ i ], false) r.(2) in
    let r0 = r.(0) in
    r.(2) <- r.(1);
    r.(1) <- xor r0 f;
    r.(0) <- f
  done;
  r

(* CRC bit k of [v] as an expression: a left-deep XOR chain (one temp) *)
let crc_bit v k =
  let idx, c = crc3_forms.(k) in
  let x = match List.sort compare idx with [] -> gnd | i :: r -> List.fold_left (fun a j -> a ^: v.:(j)) v.:(i) r in
  if c then ~:x else x

(* the 3 CRC bits as a var sent LSB first: bit 0 = r2 (x^2, sent first) *)
let crc3_into c v = seq [ c := crc_bit v 0 @: crc_bit v 1 @: crc_bit v 2 ]

(* ---------------- Sensor ---------------- *)

let%pin s_sync = input and s_out = output
let%param slot = bits 16 (* the slot start after the trigger, cycles *)
let%from_host sample = bits 10 (* the latest value is kept *)
let%var value = bits 10 and nvalue = bits 10 and c3 = bits 3

(* the wire's levels; the line's bits are the complement of PSI5's *)
let psi5_tx = line ~tx:s_out ~idle:low ~bit_order:Lsb_first ~coding:Manchester (Timing.period t_bit)

let%transaction answer =
  [ forever
      [ (* the next frame, worked out before the trigger: only the hold's
           setup lies between the trigger and the slot's count *)
        branch (has_data sample) [ pop sample ~into:value ];
        crc3_into c3 value;
        c3 := ~:c3;
        nvalue := ~:value;
        wait (rises s_sync) (* the trigger point *);
        hold (cycles_of slot);
        send psi5_tx [ reserved (ones 2) (* start bits 00 *); field nvalue; field c3 ] ] ]

let%process psi5_sensor = [ answer ]

(* ---------------- ECU ---------------- *)

let%pin e_sync = output and e_in = input
let%to_host frames = bits 12 (* crc ok, start ok, data(10) *)
let%var rdata = bits 10 and rcrc = bits 3 and want = bits 3 and crc_ok = bits 1 and per = bits 1

let psi5_rx = line ~rx:e_in ~bit_order:Lsb_first ~coding:Manchester (Timing.period t_bit)
let sync_line = line ~tx:e_sync ~idle:low (Timing.period (us 25)) (* the sync pulse: 25 us *)
let period_over = stable per ~for_:(us 500) (* the sync period *)

type ecu_state = Sync | Frame | Bad_start

let%transaction ecu =
  [ machine Sync ~on:[ (period_over, Sync) ] (function
      | Sync -> [ per := vdd; send sync_line [ reserved vdd ]; goto Frame ]
      | Frame ->
          (* every frame until the next sync; the receive waits for S1's middle *)
          [ receive psi5_rx [ expect (ones 2) ~else_:[ goto Bad_start ]; field rdata; field rcrc ];
            (* the bus idle (low) for 1.5 bits: the frame's last edge has
               passed, so the next receive starts fresh (waits for the next
               frame's first middle) instead of continuing this frame's grid
               with the CRC work in between *)
            wait (stable (is e_in low) ~for_:(cycles 720));
            rdata := ~:rdata;
            crc3_into want rdata;
            crc_ok := want ==: ~:rcrc;
            push frames (crc_ok @: vdd @: rdata);
            goto Frame ]
      | Bad_start -> [ push frames (zero 2 @: zero 10); goto Frame ]) ]

let%process psi5_ecu = [ ecu ]

let%program psi5_board =
  chip
    ~engines:Chip.[ times 3 std ]
    [ place psi5_sensor [ s_sync => ui 2; s_out => uo 0 ];
      place psi5_sensor [ s_sync => ui 2; s_out => uo 2 ];
      place psi5_ecu [ e_sync => uo 4; e_in => ui 1 ] ]

let programs = [ ("psi5_board", psi5_board) ]

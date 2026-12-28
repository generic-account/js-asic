(* lang-ext variant of psi5.ml.
   PSI5 (Peripheral Sensor Interface 5, Technical Specification v2.1),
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

   lang-ext: the polarity is [line ~inverted:true] (lang-ext-alpha), on tx
   and rx: no copies, no extra pins; the CRC sees the logical bits. *)
open Protodsl.Proto

let t_bit = us 8 (* 125 kbit/s *)
let crc3 ?ok items = crc ?ok ~width:3 ~poly:0b011 ~init:0b111 items (* x^3 + x + 1, start 111 *)

(* ---------------- Sensor ---------------- *)

let%pin s_sync = input and s_out = output
let%param slot = bits 16 (* the slot start after the trigger, cycles *)
let%from_host sample = bits 10 (* the latest value is kept *)
let%var value = bits 10

(* logical levels: idle high is low on the wire *)
let psi5_tx = line ~tx:s_out ~idle:high ~inverted:true ~bit_order:Lsb_first ~coding:Manchester (Timing.period t_bit)

let%transaction answer =
  [ forever
      [ wait (rises s_sync) (* the trigger point *);
        branch (has_data sample) [ pop sample ~into:value ];
        hold (cycles_of slot);
        send psi5_tx [ reserved (zero 2) (* start bits 00 *); crc3 [ field value ] ] ] ]

let%process psi5_sensor = [ answer ]

(* ---------------- ECU ---------------- *)

let%pin e_sync = output and e_in = input
let%to_host frames = bits 12 (* crc ok, start ok, data(10) *)
let%var rdata = bits 10 and crc_ok = bits 1 and start_ok = bits 1 and per = bits 1

let psi5_rx = line ~rx:e_in ~inverted:true ~bit_order:Lsb_first ~coding:Manchester (Timing.period t_bit)
let sync_line = line ~tx:e_sync ~idle:low (Timing.period (us 25)) (* the sync pulse: 25 us *)
let period_over = stable per ~for_:(us 500) (* the sync period *)

type ecu_state = Sync | Frame | Bad_start

let%transaction ecu =
  [ machine Sync ~on:[ (period_over, Sync) ] (function
      | Sync -> [ per := vdd; send sync_line [ reserved vdd ]; goto Frame ]
      | Frame ->
          (* every frame until the next sync; the receive waits for S1's middle *)
          [ receive psi5_rx [ expect (zero 2) ~else_:[ goto Bad_start ]; crc3 ~ok:crc_ok [ field rdata ] ];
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

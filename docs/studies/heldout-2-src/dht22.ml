(* DHT22 / AM2302 single-bus temperature and humidity sensor (Aosong AM2302
   data sheet, "single-bus communication"), host side and a sensor model.

   One open-drain wire with a pull-up (1 = released).
     host:   low T_be >= 1 ms (0.8..20), release
     sensor: after T_go 20..200 us (typ 30) low T_rel 80 us (75..85), high T_reh 80 us (75..85)
     40 bits MSB first, each low T_LOW 50 us (48..55) then high
       26 us (0: 22..30) or 70 us (1: 68..75)
     sensor: low T_en 50 us (45..55), release.
   Data: RH x10 (16 bits), T x10 (16 bits, bit 15 sign), checksum = low
   8 bits of the sum of the 4 bytes. At most one read per 2 s. *)
open Protodsl.Proto

type error = Bus_low | No_response | Bad_preamble | Checksum | Too_soon

let%pin dq = open_drain

(* Workaround: the symbols differ only in how long their last level
   lasts, so where they first differ the shorter has already ended; a
   read there is "outside symbol". So the host frames each bit from its
   RISE: high 22..30 (0) or 68..75 (1), then the next bit's low 48..55,
   read 48 us after the rise (0: low again by 30 us; 1: still high).
   Lengths are the data sheet minimums: the reader takes the next rise
   only "at least the shorter symbol on" (70 us). The first symbol is the
   response's T_reh high (80 us, a 1) after its T_rel low; the last data
   bit is closed by the sensor's T_en low and release. *)
let bus =
  line ~rx:dq ~bit_order:Msb_first
    (Timing.pulses ~zero:[ (high, us 22); (low, us 48) ] ~one:[ (high, us 68); (low, us 48) ] ~read:(us 48) ())

let%param min_interval = bits 28 (* 2 s = 120_000_000 cycles *)
let%result rh = bits 16 and temp = bits 16
let%var sum = bits 8 and waiting = bits 1 and polled = bits 1

type state = Rx | Timed_out

(* The whole response is 80 + 80 + 40 x (76..120) + 50 us < 5 ms. *)
let silent = stable waiting ~for_:(ms 6)

let%transaction read =
  [ (* the sensor needs 2 s between reads (and after power-up) *)
    branch (~:(stable (~:polled) ~for_:(cycles_of min_interval))) [ fail Too_soon ];
    branch (is dq low) [ fail Bus_low ];
    polled := gnd (* restarts the interval *);
    drive dq low;
    hold (ms 1);
    drive dq released;
    hold (us 5);
    (* T_go: the sensor pulls low 20..200 us after the release; the receive
       then waits for T_rel's end (the first rise) *)
    wait (falls dq) ~timeout:(us 250) ~else_:[ fail No_response ];
    waiting := vdd;
    machine Rx ~on:[ (silent, Timed_out) ] (function
      | Rx ->
          [ receive bus
              [ expect vdd ~else_:[ fail Bad_preamble ] (* T_rel + T_reh *);
                field rh;
                field temp;
                field sum ] ]
      | Timed_out -> [ fail No_response ]);
    waiting := gnd;
    branch (sum <>: (rh.:[15, 8] +: rh.:[7, 0] +: temp.:[15, 8] +: temp.:[7, 0])) [ fail Checksum ] ]

let%process dht22_host = [ read ]

(* ---------------- the sensor, for the bench ---------------- *)

let%pin sdq = open_drain
let%param s_rh = bits 16 and s_temp = bits 16 and s_bad = bits 1
let%var low_len = bits 20 and s_sum = bits 8

let sbus =
  line ~tx:sdq ~rx:sdq ~bit_order:Msb_first
    (Timing.pulses ~zero:[ (low, us 50); (released, us 26) ] ~one:[ (low, us 50); (released, us 70) ] ())

type sstate = Listen

let%transaction sense =
  [ machine Listen (function
      | Listen ->
          [ wait (falls sdq);
            wait (rises sdq) ~elapsed:low_len;
            branch (low_len <:. 48_000) [ goto Listen ] (* T_be < 0.8 ms: not a start *);
            s_sum := s_rh.:[15, 8] +: s_rh.:[7, 0] +: s_temp.:[15, 8] +: s_temp.:[7, 0] +: (zero 7 @: s_bad);
            hold (us 30) (* T_go *);
            drive sdq low;
            hold (us 80);
            drive sdq released;
            hold (us 80);
            send sbus [ field s_rh; field s_temp; field s_sum ];
            drive sdq low;
            hold (us 50) (* T_en *);
            drive sdq released;
            goto Listen ]) ]

let%process dht22_sensor = [ sense ]

let%program dht22_board = chip [ place dht22_host [ dq => uio 0 ] ]
let%program dht22_loop = chip [ place dht22_host [ dq => uio 0 ]; place dht22_sensor [ sdq => uio 1 ] ]

let programs = [ ("dht22", dht22_board); ("dht22_loop", dht22_loop) ]

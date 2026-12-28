(* DHT22 / AM2302 single-bus temperature and humidity sensor (Aosong AM2302
   data sheet, "single-bus communication"), host side and a sensor model;
   rewritten with the language extensions (docs/studies/lang-ext.md; v1:
   docs/studies/heldout-2-src/dht22.ml).

   One open-drain wire with a pull-up (1 = released).
     host:   low T_be >= 1 ms (0.8..20), release
     sensor: after T_go 20..200 us (typ 30) low T_rel 80 us (75..85), high T_reh 80 us (75..85)
     40 bits MSB first, each low T_LOW 50 us (48..55) then high
       26 us (0: 22..30) or 70 us (1: 68..75)
     sensor: low T_en 50 us (45..55), release.
   Data: RH x10 (16 bits), T x10 (16 bits, bit 15 sign), checksum = low
   8 bits of the sum of the 4 bytes. At most one read per 2 s.

   The line is an alphabet ([Timing.pulses ~others ~tol]): the bits framed
   from their fall as the data sheet draws them, the start pulse, the
   response and T_en are symbols ([sym]); the host reads by lengths, each
   segment within 8 us of its typical (every data sheet range fits), so a
   pulse out of range is a code violation ([coded]). The response window
   (T_go) is a [receive ~at]; the checksum a [sum_acc]. *)
open Protodsl.Proto

type error = Bus_low | No_response | Bad_preamble | Checksum | Too_soon | Bad_bit

let bit0 = [ (low, us 50); (released, us 26) ]
let bit1 = [ (low, us 50); (released, us 70) ]
let start = [ (low, ms 1) ] (* T_be *)
let response = [ (low, us 80); (released, us 80) ] (* T_rel, T_reh *)
let t_en = [ (low, us 50) ]
let alphabet = Timing.pulses ~zero:bit0 ~one:bit1 ~others:[ start; response; t_en ] ~tol:(us 8) ()

(* ---------------- host ---------------- *)

let%pin dq = open_drain

(* the host sends on one line and reads on another (a send then a receive
   on one line continue a grid, and the receive's ~at needs a fresh one) *)
let bus_tx = line ~tx:dq ~bit_order:Msb_first alphabet
let bus = line ~rx:dq ~bit_order:Msb_first alphabet
let%param min_interval = bits 28 (* 2 s = 120_000_000 cycles *)
let%result rh = bits 16 and temp = bits 16
let%acc sum = sum_acc ~width:8 ()
let%var polled = bits 1
let%anchor t_be = anchor

let%transaction read =
  [ (* the sensor needs 2 s between reads (and after power-up) *)
    branch (~:(stable (~:polled) ~for_:(cycles_of min_interval))) [ fail Too_soon ];
    branch (is dq low) [ fail Bus_low ];
    polled := gnd (* restarts the interval *);
    reset sum;
    send ~mark:t_be bus_tx [ sym start ];
    (* T_go: the sensor pulls low 20..200 us after the release (taken from
       10 us on: the release's own rise is not a start). From the start
       pulse's mark, not [previous]: Interp's previous after a pulses send
       is its last segment's start (symbol_send's finish_bit), 1 ms before
       the send ends. *)
    receive ~from:t_be ~at:(window (us 1010) (us 1205)) ~else_:[ fail No_response ] bus
      [ coded ~else_:[ fail Bad_bit ] [ sym ~else_:[ fail Bad_preamble ] response; feed sum [ field rh; field temp ]; checksum sum ~else_:[ fail Checksum ] ] ] ]

let%process dht22_host = [ read ]

(* ---------------- the sensor, for the bench ---------------- *)

let%pin sdq = open_drain
let sbus = line ~tx:sdq ~bit_order:Msb_first alphabet
let%param s_rh = bits 16 and s_temp = bits 16 and s_bad = bits 1
let%acc s_sum = sum_acc ~width:8 ()
let%var low_len = bits 20

type sstate = Listen

let%transaction sense =
  [ machine Listen (function
      | Listen ->
          [ wait (falls sdq);
            wait (rises sdq) ~elapsed:low_len;
            branch (low_len <:. 48_000) [ goto Listen ] (* T_be < 0.8 ms: not a start *);
            reset s_sum;
            (* T_go 30 us after the release *)
            send ~at:(exactly (us 30)) sbus
              [ sym response; feed s_sum [ field s_rh; field s_temp ]; field (value s_sum +: (zero 7 @: s_bad)); sym t_en ];
            goto Listen ]) ]

let%process dht22_sensor = [ sense ]

(* Protocols the tests need besides the examples: the other side of a
   pair, and a machine with two ~ons. *)

(* An SPI controller, mode 0, MSB first, SCK = 60 MHz / 12: three bytes
   out on MOSI while three come in on MISO. CS is inout (released at rest,
   so a pull-up keeps it high). *)
module Spi_controller = struct
  open Protodsl.Proto

  let%pin sck = output and mosi = output and miso = input
  let%pin cs_n = inout
  let%param b0 = bits 8 and b1 = bits 8 and b2 = bits 8
  let%result r0 = bits 8 and r1 = bits 8 and r2 = bits 8

  let spi = line ~tx:mosi ~rx:miso (Timing.clocked ~sample:Rise sck ~t_low:(cycles 6) ~t_high:(cycles 6))

  let%transaction transfer =
    [ drive cs_n low;
      hold (cycles 10);
      send spi [ field b0 ~into:r0; field b1 ~into:r1; field b2 ~into:r2 ];
      hold (cycles 10);
      drive cs_n high;
      hold (cycles 10) ]

  let%process spi_controller = [ transfer ]
end

(* A 1-Wire device at standard speed: answers a reset with a presence
   pulse, takes a ROM command and a function byte, then sends two bytes in
   the master's read slots. *)
module Onewire_device = struct
  open Protodsl.Proto

  let%pin dq = open_drain

  let slots =
    line ~tx:dq ~rx:dq ~bit_order:Lsb_first
      (Timing.pulses ~zero:[ (low, us 60); (released, us 10) ] ~one:[ (low, us 6); (released, us 64) ] ~read:(us 30) ())

  let%var cmd = bits 8 and func = bits 8
  let%param d0 = bits 8 and d1 = bits 8

  let%transaction serve =
    [ forever
        [ wait (stable (is dq low) ~for_:(us 400));
          wait (is dq high);
          hold (us 15);
          drive dq low;
          hold (us 120);
          drive dq released;
          receive slots [ field cmd ];
          receive slots [ field func ];
          receive slots [ by_receiver [ field d0; field d1 ] ] ] ]

  let%process onewire_device = [ serve ]
end

(* Two ~ons around a wait: [a] high goes to A, [b] high to B; [c] ends the
   wait. Each state logs itself; A and B show on [o]. *)
module Watcher = struct
  open Protodsl.Proto

  let%pin a = input and b = input and c = input and o = output
  let%to_host log = bits 4

  type state = Idle | A | B

  let entry n = push log (of_int ~width:4 n)

  let%transaction watch =
    [ machine Idle ~on:[ (is a high, A); (is b high, B) ] (function
        | Idle -> [ wait (is c high) ~timeout:(cycles 3000) ~else_:[ entry 15; goto Idle ]; entry 1; hold (cycles 20); goto Idle ]
        | A -> [ entry 2; drive o high; hold (cycles 50); drive o low; hold (cycles 50); goto Idle ]
        | B -> [ entry 3; drive o low; hold (cycles 30); goto Idle ]) ]

  let%process watcher = [ watch ]
end

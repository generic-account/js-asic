(* smbus (smbus.ml) for the core bench (r5, set 1): the targets chip with
   each target on its own pins (device uio 0 / 1, the ARP agents uio 2 / 3
   and uio 4 / 5), tied on the board: a chip pin has one driver
   (Core.Wiring), the open-drain bus outside the chip. The controller's
   chip is Smbus_ctl's, as is. *)
include Smbus
open Protodsl.Proto

let%program smbus_targets_core =
  chip
    [ Smbus_dev.(place smbus_device [ sda => uio 0; scl => uio 1 ]);
      Smbus_dev.(place arp_agent [ asda => uio 2; ascl => uio 3 ]);
      Smbus_dev.(place arp_agent [ asda => uio 4; ascl => uio 5 ]) ]

let programs = [ ("smbus_ctl", Smbus_ctl.smbus_ctl_board); ("smbus_core", smbus_targets_core) ]

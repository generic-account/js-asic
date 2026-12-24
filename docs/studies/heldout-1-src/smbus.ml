(* SMBus boards. Each process alone (both targets build them); the bench
   (smbus_test.ml) puts the controller on one chip and the device plus two
   ARP agents on another (engine target only: on the barrel that chip is
   1136 program words > 1024). *)
open Protodsl.Proto

let targets_chip () =
  Declare.program "smbus_targets"
    (chip ~engines:Chip.[ times 3 std ]
       [ Smbus_dev.(place smbus_device [ sda => uio 0; scl => uio 1 ]);
         Smbus_dev.(place arp_agent [ asda => uio 0; ascl => uio 1 ]);
         Smbus_dev.(place arp_agent [ asda => uio 0; ascl => uio 1 ]) ])

let programs = Smbus_ctl.programs @ Smbus_dev.programs

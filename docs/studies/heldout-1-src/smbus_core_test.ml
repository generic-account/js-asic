(* the smbus bench (smbus_test.ml) on smbus_core.ml's targets chip: its six pins tied to the bus *)
let run = Smbus_test.run_with ~targets:Smbus_core.smbus_targets_core ~sda:[ (1, Protodsl.Proto.uio 0); (1, Protodsl.Proto.uio 2); (1, Protodsl.Proto.uio 4) ] ~scl:[ (1, Protodsl.Proto.uio 1); (1, Protodsl.Proto.uio 3); (1, Protodsl.Proto.uio 5) ]

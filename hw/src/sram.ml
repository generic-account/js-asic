open! Base

(* The build target of the memories: bchip.ml and barrel.ml read it while
   a circuit is built (IHP macro instances and latch arrays on Silicon,
   behavioural models in Simulation), so set it around the build
   ([silicon]). *)
type target =
  | Simulation
  | Silicon

let target = ref Simulation

let silicon f =
  let before = !target in
  target := Silicon;
  Exn.protect ~f ~finally:(fun () -> target := before)
;;

(* Randomised cases: each scenario module (scen_*.ml) registers its
   generators at init. A generator gets the case's random state and runs
   one case (benches, host operations, Tap notes); oracle.exe gen dumps
   each case's trace for the Python side to check. *)

type gen = Random.State.t -> unit

let all : (string * gen) list ref = ref []
let register name (g : gen) = all := !all @ [ (name, g) ]

(* Helpers the generators share. *)
let int_in st lo hi = lo + Random.State.int st (hi - lo + 1)
let bytes st n = List.init n (fun _ -> Random.State.int st 256)
let pick st l = List.nth l (Random.State.int st (List.length l))
let float_in st lo hi = lo +. Random.State.float st (hi -. lo)

(* lang-ext (timing): each construct against a partner (docs/studies/lang-ext.md). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let _ = (check, I.create, Proto.ui)
let tests : (string * (unit -> unit)) list = []

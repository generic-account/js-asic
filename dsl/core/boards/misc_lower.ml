(* Family (e): the t_lower.ml benches' processes in the core (W7e), by
   their old names and host names; the library: lib.ml, lib_misc.ml. *)
[@@@warning "-33"]

open Jscore
open Core
open Lib
open Lib_misc

(* the registry's entries (registry.ml): old name, core version, min periods *)
let all : (string * (unit -> process) * (string * int) list) list = []

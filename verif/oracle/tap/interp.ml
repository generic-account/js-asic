(* The interpreter with the host side logged: every param written,
   transaction started, word pushed or popped and result read, with the
   chip and the cycle. The oracle's board tests and scenarios (../bin) are
   compiled with this as [Interp] (dsl/interp's, extended), so they run
   unchanged; ../rtltap has the same interface over the RTL chip. *)
module Interp_real = Protointerp.Interp
include Interp_real

type host_op = { chip : int; at : int; op : string; inst : string; port : string; value : string }

let chips : (Interp_real.t * int) list ref = ref []
let next_chip = ref 0
let log : host_op list ref = ref [] (* reversed *)

(* Every chip's pin levels as stepped (the wire it was given), as edges:
   for tests that step a chip without a bench (Tap dumps these as a bench
   of the chip's 24 pins). *)
type pins_rec = { mutable last : bool array option; edges : (int * bool) list array; mutable first : bool array; mutable steps : int }

let pin_log : (Interp_real.t * pins_rec) list ref = ref []

let id t = try List.assq t !chips with Not_found -> -1

let hex b = "0x" ^ Hardcaml.Constant.to_hex_string ~signedness:Unsigned (Hardcaml.Bits.to_constant b)

let record t op inst port value = log := { chip = id t; at = cycle t; op; inst; port; value } :: !log

let reset () =
  chips := [];
  next_chip := 0;
  pin_log := [];
  log := []

let create p =
  let t = Interp_real.create p in
  chips := (t, !next_chip) :: !chips;
  incr next_chip;
  t

let start t inst tr =
  record t "start" inst tr "";
  Interp_real.start t inst tr

let stop t inst =
  record t "stop" inst "" "";
  Interp_real.stop t inst

let write t inst name v =
  record t "write" inst name (hex v);
  Interp_real.write t inst name v

let read t inst name =
  let v = Interp_real.read t inst name in
  record t "read" inst name (hex v);
  v

let push t inst ch v =
  let ok = Interp_real.push t inst ch v in
  record t (if ok then "push" else "push_full") inst ch (hex v);
  ok

let step t wire =
  let r =
    match List.assq_opt t !pin_log with
    | Some r -> r
    | None ->
        let r = { last = None; edges = Array.make Interp_real.pins []; first = Array.copy wire; steps = 0 } in
        pin_log := (t, r) :: !pin_log;
        r
  in
  let c = cycle t in
  (match r.last with
  | Some l -> Array.iteri (fun i v -> if v <> l.(i) then r.edges.(i) <- (c, v) :: r.edges.(i)) wire
  | None -> r.first <- Array.copy wire);
  r.last <- Some (Array.copy wire);
  r.steps <- c + 1;
  Interp_real.step t wire

let pop t inst ch =
  let v = Interp_real.pop t inst ch in
  Option.iter (fun v -> record t "pop" inst ch (hex v)) v;
  v

(* The RTL side's hooks (../rtltap): none here. *)
let mode = "interp"
let has_rtl (_ : t) = false
let rtl_busy (_ : t) = false
let rtl_host () : host_op list = []
let chip_notes () : (string * string) list = []

(* What the chip's own receiver has for the host, popped to the end: here
   the interpreter's (the RTL's in ../rtltap). *)
let final_pops t inst ch =
  let rec go acc = match pop t inst ch with Some v -> go (v :: acc) | None -> List.rev acc in
  go []
let rtl_note (_ : t) = "the interpreter"

(* The status and a read as the host sees them now (the RTL's in ../rtltap). *)
let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"
let status_now t inst = show_status (status t inst)
let final_read t inst name = read t inst name

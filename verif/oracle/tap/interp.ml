(* The core interpreter (Core_interp) on a core board (Jscore.Board),
   with the host side logged: every param written, transaction started,
   word pushed or popped and result read, with the chip and the cycle. The
   oracle's scenarios (../ocaml) run on this as [Interp]; ../rtltap has
   the same interface over the RTL chip (r5 W10c: the core harness). *)
module C = Jscore.Core_interp

type out = C.out = { value : bool; enable : bool }
type status = C.status = Idle | Busy | Done | Failed of int | Stopped
type t = C.t

exception Unsupported = C.Unsupported

let pins = C.pins
let resolve ?(pull = true) l = if List.exists (fun (o : out) -> o.enable && not o.value) l then false else if List.exists (fun (o : out) -> o.enable) l then true else pull
let mode = "interp"

type host_op = { chip : int; at : int; op : string; inst : string; port : string; value : string }

let chips : (t * int) list ref = ref []
let next_chip = ref 0
let log : host_op list ref = ref [] (* reversed *)

(* Every chip's pin levels as stepped (the wire it was given), as edges:
   for tests that step a chip without a bench (Tap dumps these as a bench
   of the chip's 24 pins). *)
type pins_rec = { mutable last : bool array option; edges : (int * bool) list array; mutable first : bool array; mutable steps : int }

let pin_log : (t * pins_rec) list ref = ref []
let id t = try List.assq t !chips with Not_found -> -1
let hex b = "0x" ^ Hardcaml.Constant.to_hex_string ~signedness:Unsigned (Hardcaml.Bits.to_constant b)
let cycle = C.cycle
let record t op inst port value = log := { chip = id t; at = cycle t; op; inst; port; value } :: !log

let reset () =
  chips := [];
  next_chip := 0;
  pin_log := [];
  log := []

let create (b : Jscore.Board.t) =
  let t = C.create_board b in
  chips := (t, !next_chip) :: !chips;
  incr next_chip;
  t

let outputs = C.outputs
let start t inst tr = record t "start" inst tr ""; C.start t inst tr
let stop t inst = record t "stop" inst "" ""; C.stop t inst
let status = C.status
(* a param, or an element of a host array ("name[k]": Core.Host) *)
let elt name = try Scanf.sscanf name "%[^[][%d]%!" (fun a i -> Some (a, i)) with _ -> None
let write t inst name v = record t "write" inst name (hex v); match elt name with Some (a, k) -> C.write_elt t inst a k v | None -> C.write t inst name v

let read t inst name =
  let v = C.read t inst name in
  record t "read" inst name (hex v);
  v

(* the 16-bit words of a host value, low first (Core.Host: a channel's
   element is one word; a wider value goes as its words) *)
let words16 v = let n = (Hardcaml.Bits.width v + 15) / 16 in List.init n (fun k -> Hardcaml.Bits.select (Hardcaml.Bits.uresize v (16 * n)) ((16 * k) + 15) (16 * k))

(* a push of a value of any width: its words, all or none *)
let push t inst ch v =
  let ws = words16 v in
  let ok = C.room t inst ch >= List.length ws && List.for_all (C.push t inst ch) ws in
  record t (if ok then "push" else "push_full") inst ch (hex v);
  ok

(* a pop of [w] bits (default 16): its words, low first *)
let pop ?(w = 16) t inst ch =
  let n = (w + 15) / 16 in
  if C.level t inst ch < n then None
  else
    let ws = List.init n (fun _ -> Option.get (C.pop t inst ch)) in
    let v = Hardcaml.Bits.uresize (Hardcaml.Bits.concat_lsb ws) w in
    record t "pop" inst ch (hex v);
    Some v

let ref_of (t : t) = t
let fifo_flags = C.fifo_flags

(* the words a push may add now *)
let room = C.room

(* host values waiting ([w] bits each: its words) *)
let level ?(w = 16) t inst ch = C.level t inst ch / ((w + 15) / 16)

let log_wire t wire =
  let r =
    match List.assq_opt t !pin_log with
    | Some r -> r
    | None ->
        let r = { last = None; edges = Array.make pins []; first = Array.copy wire; steps = 0 } in
        pin_log := (t, r) :: !pin_log;
        r
  in
  let c = cycle t in
  (match r.last with Some l -> Array.iteri (fun i v -> if v <> l.(i) then r.edges.(i) <- (c, v) :: r.edges.(i)) wire | None -> r.first <- Array.copy wire);
  r.last <- Some (Array.copy wire);
  r.steps <- c + 1

let step t wire = log_wire t wire; ignore (C.step t wire)

(* The RTL side's hooks (../rtltap): none here. *)
let has_rtl (_ : t) = false
let rtl_busy (_ : t) = false
let rtl_host () : host_op list = []
let chip_notes () : (string * string) list = []

(* What the chip's own receiver has for the host, popped to the end: here
   the interpreter's (the RTL's in ../rtltap). *)
let final_pops ?w t inst ch =
  let rec go acc = match pop ?w t inst ch with Some v -> go (v :: acc) | None -> List.rev acc in
  go []

let rtl_note (_ : t) = "the interpreter"
let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"
let status_now t inst = show_status (status t inst)
let final_read t inst name = read t inst name

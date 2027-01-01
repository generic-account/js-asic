(* The barrel chip's RTL in the oracle's benches, closed loop (r5 W10c: on
   the core): each chip a test builds is the core board's e2e chip
   (E2e.Chip: its corec image on the RTL, over its SPI host) beside the
   core interpreter of the same board, but here the chip's drive on the
   wire is the RTL's. So the peers answer what the RTL does, and the
   oracle decodes the RTL's waveform.

   The host calls go to both: the interpreter at once (its answers drive
   the test's flow), the RTL's host over SPI in real time (some hundred
   cycles later). What the oracle compares are the RTL's own results (its
   pops and reads, [rtl_host]), with the requests the test made.

   A chip whose image does not build stays the interpreter's; [has_rtl]
   says which. Until the RTL's first cycle (the bench's cycle 0) the
   chip's drive is the interpreter's. The same logging interface as
   ../tap/interp.ml. *)
module C = Jscore.Core_interp
module Chip = E2e.Chip
module Rtl = E2e.Rtl
module Trace = Jstrace.Trace
module Bits = Hardcaml.Bits

type out = C.out = { value : bool; enable : bool }
type status = C.status = Idle | Busy | Done | Failed of int | Stopped
type host_op = { chip : int; at : int; op : string; inst : string; port : string; value : string }
type t = { ci : C.t; chip : Chip.t; board : Jscore.Board.t; widths : (string * string, int) Hashtbl.t (* a channel's pop width *) }

exception Unsupported = C.Unsupported

let pins = C.pins
let resolve ?(pull = true) l = if List.exists (fun (o : out) -> o.enable && not o.value) l then false else if List.exists (fun (o : out) -> o.enable) l then true else pull
let mode = "rtl"


let chips : (t * int) list ref = ref []
let next_chip = ref 0
let log : host_op list ref = ref [] (* reversed *)

type pins_rec = { mutable last : bool array option; edges : (int * bool) list array; mutable first : bool array; mutable steps : int }

let pin_log : (t * pins_rec) list ref = ref []
let id t = try List.assq t !chips with Not_found -> -1
let hex b = "0x" ^ Hardcaml.Constant.to_hex_string ~signedness:Unsigned (Bits.to_constant b)
let cycle t = C.cycle t.ci
let record t op inst port value = log := { chip = id t; at = cycle t; op; inst; port; value } :: !log

let reset () =
  chips := [];
  next_chip := 0;
  pin_log := [];
  log := [];
  (* e2e's own verdicts are not for a closed loop *)
  Chip.chips := []

let rtl t = match t.chip.rtl with Some r when not t.chip.limit_hit -> Some r | _ -> None
let has_rtl t = t.chip.rtl <> None
let rtl_busy t = match rtl t with Some r -> not (Rtl.idle r) | None -> false
let ref_of t = t.ci

let create (b : Jscore.Board.t) =
  let t = { ci = C.create_board b; chip = Chip.create ~test:"oracle" b; board = b; widths = Hashtbl.create 4 } in
  chips := (t, !next_chip) :: !chips;
  incr next_chip;
  t

let outputs t =
  match rtl t with
  | Some r when Rtl.started r -> Array.map (fun (value, enable) -> { value; enable }) (Rtl.drive r)
  | _ -> C.outputs t.ci

let step t wire =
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
  r.steps <- c + 1;
  ignore (C.step t.ci wire);
  Chip.step t.chip wire

let words16 v = let n = (Bits.width v + 15) / 16 in List.init n (fun k -> Bits.select (Bits.uresize v (16 * n)) ((16 * k) + 15) (16 * k))

let start t inst tr = record t "start" inst tr ""; C.start t.ci inst tr; Chip.start t.chip inst tr
let stop t inst = record t "stop" inst "" ""; C.stop t.ci inst; Chip.stop t.chip inst
let status t inst = C.status t.ci inst
let write t inst name v =
  record t "write" inst name (hex v);
  (match Chip.elt name with Some (a, k) -> C.write_elt t.ci inst a k v | None -> C.write t.ci inst name v);
  Chip.write t.chip inst name v

let read t inst name =
  let v = C.read t.ci inst name in
  record t "read" inst name (hex v);
  Chip.read t.chip inst name ~wait:false;
  v

let push t inst ch v =
  let ws = words16 v in
  let ok = C.room t.ci inst ch >= List.length ws && List.for_all (C.push t.ci inst ch) ws in
  record t (if ok then "push" else "push_full") inst ch (hex v);
  if ok then List.iter (fun w -> Chip.push t.chip inst ch (Bits.to_int w)) ws;
  ok

let pop ?(w = 16) t inst ch =
  let n = (w + 15) / 16 in
  Hashtbl.replace t.widths (inst, ch) w;
  if C.level t.ci inst ch < n then None
  else
    let ws = List.init n (fun _ -> Option.get (C.pop t.ci inst ch)) in
    let v = Bits.uresize (Bits.concat_lsb ws) w in
    record t "pop" inst ch (hex v);
    for _ = 1 to n do Chip.pop t.chip inst ch done;
    Some v

let room t inst ch = C.room t.ci inst ch
let level ?(w = 16) t inst ch = C.level t.ci inst ch / ((w + 15) / 16)
let fifo_flags t inst ch = C.fifo_flags t.ci inst ch

let rtl_trace t = match t.chip.rtl with Some r -> Trace.events r.Rtl.trace | None -> []

(* a channel's popped words, as the host's elements (its pop width) *)
let join t inst ch words =
  let n = (Option.value ~default:16 (Hashtbl.find_opt t.widths (inst, ch)) + 15) / 16 in
  let rec go acc = function
    | l when List.length l >= n ->
        let now = List.filteri (fun i _ -> i < n) l and rest = List.filteri (fun i _ -> i >= n) l in
        let v = Bits.concat_lsb (List.map (fun (_, x) -> Bits.of_hex ~signedness:Unsigned ~width:16 x) now) in
        go ((fst (List.nth now (n - 1)), Hardcaml.Constant.to_hex_string ~signedness:Unsigned (Bits.to_constant v)) :: acc) rest
    | _ -> List.rev acc
  in
  go [] words

(* The RTL's results, as host ops at the RTL's cycles: what its host read
   and popped (a wide element's words joined), and the final status of
   each instance (queried here, after the host's queue). *)
let rtl_host () =
  List.concat_map
    (fun (t, cid) ->
      match t.chip.rtl with
      | None -> []
      | Some r ->
          (try
             List.iter (fun (i : Jscore.Board.inst) -> Rtl.status r i.name ~stopped:(List.mem i.name t.chip.stopped) ()) t.board.insts;
             ignore (Rtl.run_until_idle ~limit:200_000 r)
           with _ -> ());
          let evs = rtl_trace t in
          let pops = Hashtbl.create 4 in
          List.iter (function Trace.Host { t = at; op = "pop"; inst; name; value } -> Hashtbl.replace pops (inst, name) (Option.value ~default:[] (Hashtbl.find_opt pops (inst, name)) @ [ (at, value) ]) | _ -> ()) evs;
          let popped = Hashtbl.fold (fun (inst, name) ws acc -> List.map (fun (at, v) -> { chip = cid; at; op = "pop"; inst; port = name; value = "0x" ^ v }) (join t inst name ws) @ acc) pops [] in
          List.filter_map
            (function
              | Trace.Host { t = at; op; inst; name; value } when List.mem op [ "read"; "status" ] ->
                  Some { chip = cid; at; op; inst; port = name; value = (if op = "status" then value else "0x" ^ value) }
              | _ -> None)
            evs
          @ List.sort (fun a b -> compare a.at b.at) popped)
    (List.rev !chips)

(* per chip: why it is not on the RTL; the RTL's port faults *)
let chip_notes () =
  let miss = List.filter_map (fun (t, cid) -> if t.chip.rtl = None then Some (Printf.sprintf "chip %d %s: %s" cid t.board.b_name t.chip.note) else None) (List.rev !chips) in
  let faults =
    List.concat_map (fun (t, cid) -> List.filter_map (function Trace.Fault { t = at; what } -> Some (Printf.sprintf "chip %d @%d %s" cid at what) | _ -> None) (rtl_trace t)) (List.rev !chips)
  in
  let lim = List.filter_map (fun (t, cid) -> if t.chip.limit_hit then Some (Printf.sprintf "chip %d" cid) else None) (List.rev !chips) in
  (if miss = [] then [] else [ ("rtl_missing", String.concat "; " miss) ])
  @ (if faults = [] then [] else [ ("rtl_faults", String.concat "; " (List.filteri (fun i _ -> i < 8) faults)) ])
  @ if lim = [] then [] else [ ("rtl_limit", String.concat " " lim) ]

(* What the RTL's receiver has for the host, popped to the end (over its
   SPI host, the RTL running on with its levels held): the RTL's pops so
   far, then the rest (16-bit words). *)
let final_pops ?(w = 16) t inst ch =
  ignore w;
  match t.chip.rtl with
  | None -> []
  | Some r ->
      let pops () = List.filter_map (function Trace.Host { op = "pop"; inst = i; name; value; _ } when i = inst && name = ch -> Some value | _ -> None) (Trace.events r.Rtl.trace) in
      ignore (Rtl.run_until_idle ~limit:200_000 r);
      let rec more n =
        Rtl.pop r inst ch;
        ignore (Rtl.run_until_idle ~limit:200_000 r);
        let n' = List.length (pops ()) in
        if n' > n && n' < 100_000 then more n'
      in
      more (List.length (pops ()));
      List.map (fun v -> Bits.of_hex ~signedness:Unsigned ~width:64 v) (pops ())

let rtl_note t = if t.chip.rtl <> None then "" else if t.chip.note = "" then "no RTL" else t.chip.note
let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"

let last_host r op inst name =
  List.fold_left
    (fun acc e -> match e with Trace.Host { op = o; inst = i; name = n; value; _ } when o = op && i = inst && (name = "" || n = name) -> Some value | _ -> acc)
    None (Trace.events r.Rtl.trace)

(* The RTL's status as its host last read it (a new read queued; "busy"
   until the first answer): for polling while the bench runs. *)
let status_now t inst =
  match t.chip.rtl with
  | None -> show_status (status t inst)
  | Some r ->
      let seen = last_host r "status" inst "" in
      if Rtl.idle r then Rtl.status r inst ~stopped:(List.mem inst t.chip.stopped) ();
      Option.value seen ~default:"busy"

(* A param / result / var read from the RTL now (its host's queue run out,
   the RTL running on with its levels held). *)
let final_read t inst name =
  match t.chip.rtl with
  | None -> C.read t.ci inst name
  | Some r ->
      ignore (Rtl.run_until_idle ~limit:200_000 r);
      Rtl.read r inst name;
      ignore (Rtl.run_until_idle ~limit:200_000 r);
      Bits.of_hex ~signedness:Unsigned ~width:64 (Option.value (last_host r "read" inst name) ~default:"0")

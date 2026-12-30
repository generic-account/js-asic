(* The barrel chip's RTL in the oracle's benches, closed loop: each chip a
   test builds is e2e's pair (e2e/interp.ml: the interpreter, and the RTL
   chip of hw/src/bchip.ml loaded over its SPI host with the program's
   image), but here the chip's drive on the wire is the RTL's, not the
   interpreter's. So the peers (themselves RTL chips, or the outside
   drivers a test adds) answer what the RTL does, and the oracle decodes
   the RTL's waveform.

   The host calls go to both (e2e's queue: the RTL's host runs them over
   SPI in real time, so a push reaches the RTL some hundred cycles after
   the interpreter); the test sees the interpreter's answers, which drive
   its flow. What the oracle compares are the RTL's own results (its pops
   and reads, [rtl_host]), with the requests the test made.

   A chip whose program has no image (or whose RTL failed) stays the
   interpreter's; [has_rtl] says which. Until the RTL's first cycle (the
   bench's cycle 0) the chip's drive is the interpreter's. The pins of a
   cycle are the RTL's outputs after the clock edge that ends the previous
   one (Cyclesim's After: uo_out, uio_out and uio_oe are registers, checked
   with ORACLE_RTL_CHECK=1).

   The same logging interface as ../tap/interp.ml. *)
module E = E2e.Interp
module Rtl = E2e.Rtl
module R = Protointerp.Interp
module Cs = Hardcaml.Cyclesim
module Bits = Hardcaml.Bits
module Bc = Js_asic.Bchip

type out = R.out = { value : bool; enable : bool }

exception Unsupported = R.Unsupported

type status = R.status = Idle | Busy | Done | Failed of int | Stopped
type t = E.t

let pins = R.pins
let index = R.index
let resolve = R.resolve

(* the RTL is in the bench: the bench's peers are its own (Protointerp's no-ops) *)
let closed = R.closed
let peer = R.peer
let twin = R.twin
let mode = "rtl"

type host_op = { chip : int; at : int; op : string; inst : string; port : string; value : string }

let chips : (t * int) list ref = ref []
let next_chip = ref 0
let log : host_op list ref = ref [] (* reversed *)

type pins_rec = { mutable last : bool array option; edges : (int * bool) list array; mutable first : bool array; mutable steps : int }

let pin_log : (t * pins_rec) list ref = ref []
let id t = try List.assq t !chips with Not_found -> -1
let hex b = "0x" ^ Hardcaml.Constant.to_hex_string ~signedness:Unsigned (Hardcaml.Bits.to_constant b)
let record t op inst port value = log := { chip = id t; at = E.cycle t; op; inst; port; value } :: !log

(* per chip: the RTL's outputs after the edge (the pins of the next cycle) *)
let after : (t * Bits.t ref Bc.O.t) list ref = ref []
let check = Sys.getenv_opt "ORACLE_RTL_CHECK" = Some "1"
let check_bad = ref 0

let reset () =
  chips := [];
  next_chip := 0;
  pin_log := [];
  log := [];
  after := [];
  (* e2e's own at-exit comparison is not for a closed loop *)
  E.chips := []

let rtl t = match t.E.rtl with Some r when not t.E.limit_hit -> Some r | _ -> None
let has_rtl t = t.E.rtl <> None
let rtl_busy t = match rtl t with Some r -> not (Rtl.idle r) | None -> false

let create p =
  let t = E.create p in
  chips := (t, !next_chip) :: !chips;
  incr next_chip;
  (match t.E.rtl with Some r -> after := (t, Cs.outputs ~clock_edge:After r.Rtl.sim) :: !after | None -> ());
  t

let cycle = E.cycle

let pins_of (o : Bits.t ref Bc.O.t) =
  let v x = Bits.to_int !x in
  let uo = v o.uo_out and uio = v o.uio_out and oe = v o.uio_oe in
  Array.init R.pins (fun p ->
      if p < 8 || p = 15 then { value = false; enable = false }
      else if p < 15 then { value = (uo lsr (p - 8)) land 1 = 1; enable = true }
      else { value = (uio lsr (p - 16)) land 1 = 1; enable = (oe lsr (p - 16)) land 1 = 1 })

let outputs t =
  match rtl t with
  | Some r when Rtl.started r -> pins_of (List.assq t !after)
  | _ -> E.outputs t

let step t wire =
  let r =
    match List.assq_opt t !pin_log with
    | Some r -> r
    | None ->
        let r = { last = None; edges = Array.make R.pins []; first = Array.copy wire; steps = 0 } in
        pin_log := (t, r) :: !pin_log;
        r
  in
  let c = cycle t in
  (match r.last with
  | Some l -> Array.iteri (fun i v -> if v <> l.(i) then r.edges.(i) <- (c, v) :: r.edges.(i)) wire
  | None -> r.first <- Array.copy wire);
  r.last <- Some (Array.copy wire);
  r.steps <- c + 1;
  let prev = match rtl t with Some x when check && Rtl.started x -> Some (pins_of (List.assq t !after)) | _ -> None in
  let o = E.step t wire in
  (match (prev, rtl t) with
  | Some p, Some x ->
      (* this cycle's pins (Before) are what After gave at the last edge *)
      let now = pins_of x.Rtl.o in
      Array.iteri (fun i (a : out) -> if a.enable <> now.(i).enable || (a.enable && a.value <> now.(i).value) then incr check_bad) p;
      if !check_bad = 1 then (incr check_bad; Printf.eprintf "ORACLE_RTL_CHECK: After/Before differ at cycle %d\n%!" c)
  | _ -> ());
  o

let start t inst tr = record t "start" inst tr ""; E.start t inst tr
let stop t inst = record t "stop" inst "" ""; E.stop t inst
let status = E.status
let write t inst name v = record t "write" inst name (hex v); E.write t inst name v

let read t inst name =
  let v = E.read t inst name in
  record t "read" inst name (hex v);
  v

let push t inst ch v =
  let ok = E.push t inst ch v in
  record t (if ok then "push" else "push_full") inst ch (hex v);
  ok

let pop t inst ch =
  let v = E.pop t inst ch in
  Option.iter (fun v -> record t "pop" inst ch (hex v)) v;
  v

let level = E.level
let fifo_flags = E.fifo_flags
let clear_fifo_flags = E.clear_fifo_flags
let conflict = E.conflict
let clear_conflict = E.clear_conflict

(* The RTL's results, as host ops at the RTL's cycles: what its host read
   and popped, and the final status of each instance (queried here, after
   the host's queue). *)
let rtl_host () =
  List.concat_map
    (fun (t, cid) ->
      match t.E.rtl with
      | None -> []
      | Some r ->
          (try
             List.iter (fun (ii : Protodsl.Ir.instance) -> Rtl.status r ii.i_name ~stopped:(List.mem ii.i_name t.E.stopped) ()) t.E.prog.instances;
             ignore (Rtl.run_until_idle ~limit:200_000 r)
           with _ -> ());
          List.filter_map
            (function
              | Protodsl.Trace.Host { t = at; op; inst; name; value } when List.mem op [ "pop"; "read"; "status" ] ->
                  Some { chip = cid; at; op; inst; port = name; value = (if op = "status" then value else "0x" ^ value) }
              | _ -> None)
            (Protodsl.Trace.events r.Rtl.trace))
    (List.rev !chips)

(* per chip: why it is not on the RTL; the RTL's port faults *)
let chip_notes () =
  let miss = List.filter_map (fun (t, cid) -> if t.E.rtl = None then Some (Printf.sprintf "chip %d %s: %s" cid t.E.prog.prog_name t.E.note) else None) (List.rev !chips) in
  let faults =
    List.concat_map
      (fun (t, cid) ->
        match t.E.rtl with
        | None -> []
        | Some r -> List.filter_map (function Protodsl.Trace.Fault { t = at; what } -> Some (Printf.sprintf "chip %d @%d %s" cid at what) | _ -> None) (Protodsl.Trace.events r.Rtl.trace))
      (List.rev !chips)
  in
  let lim = List.filter_map (fun (t, cid) -> if t.E.limit_hit then Some (Printf.sprintf "chip %d" cid) else None) (List.rev !chips) in
  (if miss = [] then [] else [ ("rtl_missing", String.concat "; " miss) ])
  @ (if faults = [] then [] else [ ("rtl_faults", String.concat "; " (List.filteri (fun i _ -> i < 8) faults)) ])
  @ if lim = [] then [] else [ ("rtl_limit", String.concat " " lim) ]

(* What the RTL's receiver has for the host, popped to the end (over its
   SPI host, the RTL running on with its levels held): the RTL's pops so
   far, then the rest. *)
let final_pops t inst ch =
  match t.E.rtl with
  | None -> []
  | Some r ->
      let pops () =
        List.filter_map
          (function Protodsl.Trace.Host { op = "pop"; inst = i; name; value; _ } when i = inst && name = ch -> Some value | _ -> None)
          (Protodsl.Trace.events r.Rtl.trace)
      in
      ignore (Rtl.run_until_idle ~limit:200_000 r);
      let rec more n =
        Rtl.pop r inst ch;
        ignore (Rtl.run_until_idle ~limit:200_000 r);
        let n' = List.length (pops ()) in
        if n' > n && n' < 100_000 then more n'
      in
      more (List.length (pops ()));
      List.map (fun v -> Hardcaml.Bits.of_hex ~signedness:Unsigned ~width:64 v) (pops ())

(* why the chip is not on the RTL ("" if it is) *)
let rtl_note t = if t.E.rtl <> None then "" else if t.E.note = "" then "no RTL" else t.E.note

let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"

let last_host r op inst name =
  List.fold_left
    (fun acc e -> match e with Protodsl.Trace.Host { op = o; inst = i; name = n; value; _ } when o = op && i = inst && (name = "" || n = name) -> Some value | _ -> acc)
    None (Protodsl.Trace.events r.Rtl.trace)

(* The RTL's status as its host last read it (a new read queued; "busy"
   until the first answer): for polling while the bench runs. *)
let status_now t inst =
  match t.E.rtl with
  | None -> show_status (E.status t inst)
  | Some r ->
      let seen = last_host r "status" inst "" in
      if Rtl.idle r then Rtl.status r inst ~stopped:(List.mem inst t.E.stopped) ();
      Option.value seen ~default:"busy"

(* A param / result / var read from the RTL now (its host's queue run out,
   the RTL running on with its levels held). *)
let final_read t inst name =
  match t.E.rtl with
  | None -> E.read t inst name
  | Some r ->
      ignore (Rtl.run_until_idle ~limit:200_000 r);
      Rtl.read r inst name;
      ignore (Rtl.run_until_idle ~limit:200_000 r);
      Hardcaml.Bits.of_hex ~signedness:Unsigned ~width:64 (Option.value (last_host r "read" inst name) ~default:"0")

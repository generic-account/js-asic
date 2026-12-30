(* The core interpreter against the old one on the old benches: the core
   drives the bench (its own checks judge it); the old interpreter of the
   same program is stepped beside it on the same wires and given every
   host call in the same cycle (closed loop). At exit the two pin traces
   are compared (dsl/src/trace.ml, the program's tolerances: old =
   want, core = got) and each chip's line printed:
   "core <test> <program> PASS|FAIL|SKIP <detail>" (also appended to
   CORE_OUT=file). A program with a process that has no core version runs
   on the old interpreter alone (SKIP). *)
open Protodsl
module R = Protointerp.Interp
module C = Jscore.Core_interp
module B = Hardcaml.Bits

type out = R.out = { value : bool; enable : bool }
type status = R.status = Idle | Busy | Done | Failed of int | Stopped

exception Unsupported = R.Unsupported
exception Timing_violation = R.Timing_violation

let current_test = ref "-"
let begin_test n = current_test := n

type t = {
  core : C.t option;
  old : R.t;
  prog : Ir.program;
  test : string;
  otrace : Trace.t;
  orec : Trace.pins;
  ctrace : Trace.t;
  crec : Trace.pins;
  mutable note : string;
  opops : (string * string * int) Queue.t; (* pops the old side owes: instance, FIFO, its last cycle *)
  drivers : (string * Jscore.Host_bytes.driver) list; (* an instance's frame FIFO pairs (Registry.pairs) *)
  pend : (string * string * int) Queue.t; (* the driver's core pushes waiting for room: instance, channel, word *)
}

let chips : t list ref = ref []
let default_jitter = R.default_jitter
let jitter_of_string = R.jitter_of_string
let pins = R.pins
let index = R.index
let resolve = R.resolve
let closed = R.closed
let peer = R.peer
let twin = R.twin

let lookup (ii : Ir.instance) = Option.map fst (Jscore_boards.Registry.lookup ii)

let create ?jitter prog =
  let old = R.create ?jitter prog in
  let core, note = if C.covers ~lookup prog then ((try Some (C.create ~lookup prog) with C.Unsupported m -> prerr_endline ("core unsupported: " ^ m); None), "") else (None, "no core version") in
  let note = if core = None && note = "" then "core: unsupported" else note in
  let otrace = Trace.create () and ctrace = Trace.create () in
  let drivers = List.concat_map (fun (ii : Ir.instance) -> List.map (fun p -> (ii.i_name, Jscore.Host_bytes.driver p)) (Jscore_boards.Registry.pairs ii)) prog.instances in
  let t = { core; old; prog; test = !current_test; otrace; orec = Trace.pins otrace; ctrace; crec = Trace.pins ctrace; note; opops = Queue.create (); drivers; pend = Queue.create () } in
  chips := t :: !chips;
  t

let guard t f = try f () with e -> if t.note = "" then t.note <- Printf.sprintf "cycle %d: %s" (R.cycle t.old) (Printexc.to_string e)
let host tr t op inst name value = Trace.add tr (Trace.Host { t; op; inst; name; value })
let hex b = Printf.sprintf "%x" (B.to_int b)

let cycle t = match t.core with Some c -> C.cycle c | None -> R.cycle t.old
let outputs t = match t.core with Some c -> C.outputs c | None -> R.outputs t.old
let samp r n o = Trace.sample r n (Array.map (fun (o : out) -> (o.enable && o.value, o.enable)) o)

(* a pop the core made is the old side's next value within [pop_slack]
   cycles (its timing differs by design: e2e's rule, e2e/interp.ml) *)
let pop_slack = 64

let opops_run t =
  let rec go () =
    match Queue.peek_opt t.opops with
    | None -> ()
    | Some (i, n, last) -> (
        match (try R.pop t.old i n with _ -> None) with
        | Some x -> ignore (Queue.take t.opops); host t.otrace (R.cycle t.old) "pop" i n (hex x); go ()
        | None -> if R.cycle t.old >= last then (ignore (Queue.take t.opops); go ()))
  in
  go ()

(* the host driver's pushes, in order, as there is room *)
let pend_run t =
  match t.core with
  | None -> ()
  | Some c ->
      let rec go () =
        match Queue.peek_opt t.pend with
        | Some (i, n, w) when C.room c i n > 0 -> ignore (Queue.take t.pend); ignore (C.push c i n (B.of_int ~width:16 w)); go ()
        | _ -> ()
      in
      go ()

let step t levels =
  opops_run t;
  pend_run t;
  let n = R.cycle t.old in
  samp t.orec n (R.outputs t.old);
  let o = R.step t.old levels in
  match t.core with
  | None -> o
  | Some c ->
      samp t.crec n (C.outputs c);
      (try C.step c levels with e -> (match e with C.Unsupported m | C.Timing_violation m -> raise (Unsupported ("core: " ^ m)) | e -> raise e))

(* a call on both: the driver's answer is returned *)
let both t ~old ~core = match t.core with None -> old () | Some _ -> let r = core () in guard t (fun () -> ignore (old ())); r

let start t i tr =
  host t.otrace (R.cycle t.old) "start" i tr "-";
  host t.ctrace (R.cycle t.old) "start" i tr "-";
  both t ~old:(fun () -> R.start t.old i tr) ~core:(fun () -> C.start (Option.get t.core) i tr)

let stop t i = both t ~old:(fun () -> R.stop t.old i) ~core:(fun () -> C.stop (Option.get t.core) i)
let status t i = match t.core with Some c -> C.status c i | None -> R.status t.old i
let write t i n v = both t ~old:(fun () -> R.write t.old i n v) ~core:(fun () -> C.write (Option.get t.core) i n v)

let read t i n =
  let v = match t.core with Some c -> C.read c i n | None -> R.read t.old i n in
  host t.ctrace (R.cycle t.old) "read" i n (hex v);
  (try host t.otrace (R.cycle t.old) "read" i n (hex (R.read t.old i n)) with _ -> ());
  v

let write_elt t i n k v = both t ~old:(fun () -> R.write_elt t.old i n k v) ~core:(fun () -> C.write_elt (Option.get t.core) i n k v)
let read_elt t i n k = match t.core with Some c -> C.read_elt c i n k | None -> R.read_elt t.old i n k
let push t i n v =
  match List.find_opt (fun (i', (d : Jscore.Host_bytes.driver)) -> i' = i && (n = d.pair.bytes || n = d.pair.length)) t.drivers with
  | Some (_, d) when t.core <> None ->
      List.iter (fun (ch, w) -> Queue.add (i, ch, w) t.pend) (Jscore.Host_bytes.push d n (B.to_int v));
      pend_run t;
      guard t (fun () -> ignore (R.push t.old i n v));
      true
  | _ -> both t ~old:(fun () -> R.push t.old i n v) ~core:(fun () -> C.push (Option.get t.core) i n v)

let pop t i n =
  match t.core with
  | None -> R.pop t.old i n
  | Some c ->
      let v = C.pop c i n in
      (match v with Some x -> host t.ctrace (R.cycle t.old) "pop" i n (hex x) | None -> ());
      (match v with
      | Some _ -> Queue.add (i, n, R.cycle t.old + pop_slack) t.opops; opops_run t
      | None -> if Queue.is_empty t.opops then (match (try R.pop t.old i n with _ -> None) with Some x -> host t.otrace (R.cycle t.old) "pop" i n (hex x) | None -> ()));
      v

let level t i n = match t.core with Some c -> C.level c i n | None -> R.level t.old i n
let fifo_flags t i n = match t.core with Some c -> C.fifo_flags c i n | None -> R.fifo_flags t.old i n
let clear_fifo_flags t i n = match t.core with Some c -> C.clear_fifo_flags c i n | None -> R.clear_fifo_flags t.old i n
let conflict t x = match t.core with Some c -> C.conflict c x | None -> R.conflict t.old x
let clear_conflict t x = match t.core with Some c -> C.clear_conflict c x | None -> R.clear_conflict t.old x

let result t =
  match t.core with
  | None -> ("SKIP", t.note)
  | Some c ->
      List.iter
        (fun (ii : Ir.instance) ->
          let show = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped" in
          host t.otrace (R.cycle t.old) "status" ii.i_name "-" (show (R.status t.old ii.i_name));
          host t.ctrace (C.cycle c) "status" ii.i_name "-" (show (C.status c ii.i_name)))
        t.prog.instances;
      (match Sys.getenv_opt "CORE_TRACES" with
      | Some dir ->
          let f s = Filename.concat dir (Printf.sprintf "%s.%s.%s.trace" t.test t.prog.prog_name s) in
          Out_channel.with_open_text (f "old") (fun oc -> output_string oc (Trace.to_string t.otrace));
          Out_channel.with_open_text (f "core") (fun oc -> output_string oc (Trace.to_string t.ctrace))
      | None -> ());
      if List.exists (fun (ii : Ir.instance) -> List.mem ii.process.p_name Jscore_boards.Registry.core_only) t.prog.instances then
        (if t.note = "" then ("PASS", Printf.sprintf "%d cycles (core only: the bench's checks)" (C.cycle c)) else ("FAIL", t.note))
      else
      match Trace.compare ~tol:(E2e_rules.tolerances t.prog) t.otrace t.ctrace with
      | None when t.note = "" -> ("PASS", Printf.sprintf "%d cycles" (C.cycle c))
      | None -> ("FAIL", t.note)
      | Some d -> ("FAIL", Trace.show_div d ^ if t.note = "" then "" else "; " ^ t.note)

let () =
  at_exit (fun () ->
      let out = Option.map (fun f -> open_out_gen [ Open_append; Open_creat ] 0o644 f) (Sys.getenv_opt "CORE_OUT") in
      List.iter
        (fun t ->
          let v, d = result t in
          let line = Printf.sprintf "core %s %s %s %s" t.test t.prog.prog_name v d in
          print_endline line;
          Option.iter (fun oc -> output_string oc (line ^ "\n")) out)
        (List.rev !chips);
      Option.iter close_out out)

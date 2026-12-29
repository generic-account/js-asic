(* The reference interpreter's interface (dsl/interp/interp.mli) over the
   interpreter and the barrel chip's RTL (rtl.ml), for the interpreter's
   board tests (dsl/interp/test, copied in with Protointerp's Interp
   replaced by this one).

   Every call goes to the interpreter, whose answer is returned (it is the
   reference and drives the bench); the same call is queued for the RTL's
   host. Each chip of a bench is its own RTL chip, loaded with its
   program's image (compile/barrel.ml, barrel_image.ml); the other chips on
   its nets stay the interpreter's (the bench resolves nets from the
   interpreter's outputs), so the RTL sees the reference world, open loop.

   Both sides record a trace (dsl/src/trace.ml): the interpreter's pins and
   host calls, the RTL's pins, host results and late-port faults. At exit
   (or E2E_MAX_CYCLES RTL cycles, default 400000) the RTL's host finishes
   its queue, each side's final status of every instance is taken, and the
   traces are compared with the program's tolerances (Trace.tolerances).
   The result per chip is printed and, with E2E_OUT=file, appended there as
   "e2e <test> <program> <PASS|FAIL|SKIP> <detail>". E2E_TRACES=dir writes
   both traces of each chip; E2E_IMAGES=dir each program's image (.img) and its disassembly (.dis). *)
open Protodsl
module R = Protointerp.Interp
module B = Hardcaml.Bits

type out = R.out = { value : bool; enable : bool }

exception Unsupported = R.Unsupported
exception Timing_violation = R.Timing_violation

type status = R.status = Idle | Busy | Done | Failed of int | Stopped

type t = {
  i : R.t;
  mutable rtl : Rtl.t option;
  prog : Ir.program;
  test : string;
  mutable note : string; (* why there is no RTL *)
  itrace : Trace.t;
  irec : Trace.pins;
  mutable stopped : string list;
  mutable limit_hit : bool;
}

let current_test = ref "-"
let chips : t list ref = ref []
(* The RTL's cycle cap: E2E_MAX_CYCLES if set, else the test's entry in
   [long_tests], else 400k. An entry is the test's length (the cycle its
   last check reads, rounded up) where the RTL passes or fails on the
   protocol only then, or a cap past the first divergence the RTL shows
   (cec: its wire's first low at 720005). The RTL costs about 0.2 ms a
   cycle a chip, so ir_nec and ir_nec_bad_inverse (7.3M cycles: 20-30
   min each, still failing: ir_rx reports nothing) stay at 400k; run them
   by hand with E2E_MAX_CYCLES=7300000. docs/flow.md section 3. *)
let long_tests = [ ("wiegand_good", 3_420_000); ("wiegand_errors", 3_420_000); ("long_stable", 4_910_000); ("cec", 1_000_000) ]

(* r4-lowerfix: the timing switches' tests (dsl/interp/test/t_lower.ml,
   named flag_...) compare pins strictly: every change within [strict_k]
   cycles of the reference's, its absolute cycle (from cycle 0, the
   board's ready cycle) and each interval, inside frames or not (the
   default lets a gap between frames be anything). E2E_STRICT=k sets k;
   k: the RTL's measured spread with every switch on (the op issue: up
   to 8 cycles an op at 1 slot, and the threads' slot offsets there), the
   switch's error past it (t_lower.ml); 4 by default. *)
let strict_ks = [ ("flag_holds", 10); ("flag_drive_release", 20); ("flag_hoist", 10); ("flag_rest_after_send", 20) ]
let strict test = String.length test > 5 && String.sub test 0 5 = "flag_"

let strict_k test =
  match Sys.getenv_opt "E2E_STRICT" with Some s -> int_of_string s | None -> Option.value (List.assoc_opt test strict_ks) ~default:4

let tolerances test prog =
  let tol = Trace.tolerances prog in
  if strict test then (
    let k = strict_k test in
    fun _ -> { Trace.edge = k; gap = max_int; start = k })
  else tol

let max_cycles test =
  match Sys.getenv_opt "E2E_MAX_CYCLES" with
  | Some s -> int_of_string s
  | None -> Option.value (List.assoc_opt test long_tests) ~default:400_000
let begin_test name = current_test := name

(* images by program (a test builds the same program for several chips) *)
let images : (string, (Js_asic.Bhost.image, string) result) Hashtbl.t = Hashtbl.create 16

let image (prog : Ir.program) =
  let key = prog.prog_name ^ ":" ^ String.concat "," (List.map (fun (i : Ir.instance) -> i.i_name) prog.instances) in
  match Hashtbl.find_opt images key with
  | Some r -> r
  | None ->
      let r =
        try
          let insts = Jscompile.Barrel.compile_program prog.prog_name prog in
          let b = Jscompile.Barrel_image.of_program ~board:prog.prog_name prog insts in
          (* E2E_DETAILS: the compiler's per-instance report (jsc -v) *)
          if Sys.getenv_opt "E2E_DETAILS" <> None then List.iter (fun i -> Jscompile.Barrel.details i; Jscompile.Barrel.listing i) insts;
          (match Sys.getenv_opt "E2E_IMAGES" with
          | Some dir ->
              Out_channel.with_open_text (Filename.concat dir (prog.prog_name ^ ".img")) (fun oc -> output_string oc (Js_asic.Bhost.to_string b.image));
              Out_channel.with_open_text (Filename.concat dir (prog.prog_name ^ ".dis")) (fun oc ->
                  Array.iteri (fun k w -> Printf.fprintf oc "%4d %08x %s\n" k w (try Js_asic.Bisa.show (Js_asic.Bisa.decode_a w) with _ -> "?")) b.image.prog)
          | None -> ());
          if b.problems = [] then Ok b.image else Error ("image: " ^ String.concat "; " b.problems)
        with e -> Error ("compile: " ^ Printexc.to_string e)
      in
      Hashtbl.replace images key r;
      r

let pins = R.pins
let index = R.index
let resolve = R.resolve

(* [~jitter] is the interpreter's (the RTL has its own costs) *)
let create ?jitter (prog : Ir.program) =
  let i = R.create ?jitter prog in
  let itrace = Trace.create () in
  let t = { i; rtl = None; prog; test = !current_test; note = ""; itrace; irec = Trace.pins itrace; stopped = []; limit_hit = false } in
  (match image prog with
  | Ok img -> (
      try t.rtl <- Some (Rtl.create img) with e -> t.note <- "RTL not built: " ^ Printexc.to_string e)
  | Error m -> t.note <- m);
  chips := t :: !chips;
  t

let cycle t = R.cycle t.i
let outputs t = R.outputs t.i

(* the RTL, if it is there and running; an exception there ends it *)
let on_rtl t f =
  match t.rtl with
  | None -> ()
  | Some r -> ( try f r with e -> t.note <- "RTL host: " ^ Printexc.to_string e; t.rtl <- None)

let host t op inst name value = Trace.add t.itrace (Host { t = R.cycle t.i; op; inst; name; value })
let hex b = Printf.sprintf "%x" (B.to_int b)

let step t (levels : bool array) =
  let n = R.cycle t.i in
  let outs = R.outputs t.i in
  (* the interpreter's pins (the host SPI pins are not the program's) *)
  Trace.sample t.irec n (Array.map (fun (o : out) -> (o.enable && o.value, o.enable)) outs);
  if not t.limit_hit then
    on_rtl t (fun r ->
        if not (Rtl.started r) then (
          r.levels <- Array.copy levels;
          Rtl.flush_pushes r;
          Rtl.go r);
        if Rtl.now r >= max_cycles t.test then t.limit_hit <- true
        else (
          r.levels <- Array.copy levels;
          ignore (Rtl.cycle r)));
  R.step t.i levels

let start t inst name =
  R.start t.i inst name;
  host t "start" inst name "-";
  on_rtl t (fun r -> Rtl.start r inst name)

let stop t inst =
  R.stop t.i inst;
  t.stopped <- inst :: t.stopped;
  host t "stop" inst "-" "-";
  on_rtl t (fun r -> Rtl.stop r inst)

let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"

(* time-dependent: only the final status is compared (at exit) *)
let status t inst = R.status t.i inst

let write t inst name v =
  R.write t.i inst name v;
  host t "write" inst name (hex v);
  on_rtl t (fun r -> Rtl.write r inst name (B.to_int v))

(* lx-data: a read after the reference's transaction ended waits for the
   RTL's to end too (Rtl.wait_done) *)
let after_done t inst r = match R.status t.i inst with Done | Failed _ -> Rtl.wait_done r inst | _ -> ()

let read t inst name =
  let v = R.read t.i inst name in
  host t "read" inst name (hex v);
  on_rtl t (fun r -> after_done t inst r; Rtl.read r inst name);
  v

(* lx-data: array elements: each is a host reg [name[i]] of the image
   (barrel_image.ml), written and read as a reg is *)
let write_elt t inst name i v =
  R.write_elt t.i inst name i v;
  let n = Printf.sprintf "%s[%d]" name i in
  host t "write" inst n (hex v);
  on_rtl t (fun r -> Rtl.write r inst n (B.to_int v))

let read_elt t inst name i =
  let v = R.read_elt t.i inst name i in
  let n = Printf.sprintf "%s[%d]" name i in
  host t "read" inst n (hex v);
  on_rtl t (fun r -> after_done t inst r; Rtl.read r inst n);
  v
(* /lx-data *)

let push t inst name v =
  let ok = R.push t.i inst name v in
  if ok then (
    host t "push" inst name (hex v);
    on_rtl t (fun r -> Rtl.push r inst name (B.to_int v)));
  ok

(* A pop's slack on the RTL: the comparator's start tolerance of the
   program's pins, the largest (>= 64): the RTL may make a value that much
   later than the reference and still pass on its pins. A pop that finds the
   RTL's FIFO empty is retried until its RTL cycle is the reference's pop
   cycle plus this slack (docs/flow.md section 3); after it, the value is
   not there (a missing pop: the comparator fails it). *)
let pop_slack (prog : Ir.program) =
  let tol = Trace.tolerances prog in
  List.fold_left (fun acc p -> max acc (tol p).Trace.start) 64 (List.init R.pins Fun.id)

let pop t inst name =
  let v = R.pop t.i inst name in
  (match v with
  | Some x ->
      host t "pop" inst name (hex x);
      (* E2E_POP_RETRY=0: one count, no retry (the old bench, for comparison) *)
      let until = if Sys.getenv_opt "E2E_POP_RETRY" = Some "0" then min_int else R.cycle t.i + pop_slack t.prog in
      on_rtl t (fun r -> Rtl.pop r ~until inst name)
  | None -> ());
  v

let level t inst name = R.level t.i inst name
let fifo_flags t inst name = R.fifo_flags t.i inst name
let clear_fifo_flags t inst name = R.clear_fifo_flags t.i inst name
let conflict t x = R.conflict t.i x
let clear_conflict t x = R.clear_conflict t.i x

(* ---------------- At exit: finish, compare, report ---------------- *)

let isa = lazy (try Rtl.isa_probe () with e -> Error ("probe raised " ^ Printexc.to_string e))

let result t =
  match t.rtl with
  | None -> ("SKIP", if t.note = "" then "no RTL" else t.note)
  | Some _ when R.cycle t.i = 0 -> ("SKIP", "the test never stepped this chip")
  | Some r -> (
      (* the host's queue, then each instance's final status, both sides *)
      let finish () =
        Rtl.flush_pushes r;
        if not (Rtl.started r) then Rtl.go r;
        ignore (Rtl.run_until_idle ~limit:200_000 r);
        List.iter
          (fun (ii : Ir.instance) ->
            let s = R.status t.i ii.i_name in
            host t "status" ii.i_name "-" (show_status s);
            Rtl.status r ii.i_name ~stopped:(List.mem ii.i_name t.stopped) ())
          t.prog.instances;
        ignore (Rtl.run_until_idle ~limit:200_000 r)
      in
      match finish () with
      | exception e -> ("FAIL", "RTL host: " ^ Printexc.to_string e)
      | () -> (
          (* past the RTL's limit only what both reached is compared *)
          let cut = if t.limit_hit then Some (max_cycles t.test) else None in
          let trim (tr : Trace.t) =
            match cut with
            | None -> tr
            | Some c -> { tr with rev = List.filter (function Trace.Pin { t; _ } -> t < c | _ -> true) tr.rev }
          in
          let want = trim t.itrace and got = trim r.trace in
          (match Sys.getenv_opt "E2E_TRACES" with
          | Some dir ->
              let f s = Filename.concat dir (Printf.sprintf "%s.%s.%s.trace" t.test t.prog.prog_name s) in
              Out_channel.with_open_text (f "interp") (fun oc -> output_string oc (Trace.to_string want));
              Out_channel.with_open_text (f "rtl") (fun oc -> output_string oc (Trace.to_string got))
          | None -> ());
          match Trace.compare ~tol:(tolerances t.test t.prog) want got with
          | None ->
              ( "PASS",
                Printf.sprintf "%d cycles%s, %d pin changes" (R.cycle t.i) (if t.limit_hit then Printf.sprintf " (RTL to %d)" (max_cycles t.test) else "")
                  (List.length (List.filter (function Trace.Pin _ -> true | _ -> false) (Trace.events got))) )
          | Some d ->
              let n f = List.length (List.filter f (Trace.events got)) in
              ( "FAIL",
                Printf.sprintf "%s [RTL: %d pin changes, %d host results, %d faults]" (Trace.show_div d)
                  (n (function Trace.Pin _ -> true | _ -> false))
                  (n (function Trace.Host _ -> true | _ -> false))
                  (n (function Trace.Fault _ -> true | _ -> false)) )))

let () =
  at_exit (fun () ->
      let out = Option.map (fun f -> open_out_gen [ Open_append; Open_creat ] 0o644 f) (Sys.getenv_opt "E2E_OUT") in
      let isa_line = match Lazy.force isa with Ok m -> "isa ok " ^ m | Error m -> "isa FAIL " ^ m in
      Printf.printf "\n=== e2e (barrel chip RTL vs the interpreter): %d chips\n%s\n" (List.length !chips) isa_line;
      Option.iter (fun oc -> Printf.fprintf oc "%s\n" isa_line) out;
      List.iter
        (fun t ->
          let v, d = result t in
          let d = String.map (fun c -> if c = '\n' then ' ' else c) d in
          Printf.printf "%-22s %-18s %s %s\n%!" t.test t.prog.prog_name v d;
          (match t.rtl with
          | Some r ->
              List.iter
                (fun (inst, decl, seen) ->
                  Printf.printf "  ready %s: declared %s, first item in X at %s (cycles after go; the hold %d)\n%!" inst
                    (match decl with Some d -> string_of_int d | None -> "-")
                    (match seen with Some c -> string_of_int c | None -> "never") r.Rtl.ready)
                (Rtl.ready_report r)
          | None -> ());
          Option.iter (fun oc -> Printf.fprintf oc "e2e %s %s %s %s\n%!" t.test t.prog.prog_name v d) out)
        (List.rev !chips);
      Option.iter close_out out)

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

   The reference the RTL is compared with is closed-loop (r4-e2e-start): a
   second interpreter of the program per RTL chip, stepped with the RTL,
   cycle for cycle from the RTL's cycle 0, on the levels the RTL gets, and
   given each host call at the cycle the RTL's host completed it (the
   chip took it: its last SPI frame's end; Rtl.on_host). So a later start,
   push or pop is made on both sides in the same cycle, and the RTL's SPI
   latency is not a timing difference. The chip's own start latency is
   still checked: the first change on a started instance's pins after a
   later start is within [-edge, bound] of the reference's (Trace.compare,
   [late]), bound = the ready-cycle model's (Barrel_image.ready_cycles)
   from the entry at the worst slot phase, plus [latch_slack]; each chip's
   line reports the largest excess per instance. A start or param write
   the reference refuses (busy) waits there until idle (as the RTL host
   waits, Rtl.when_idle); a pop the RTL made is the reference's next value
   within [pop_slack] cycles; a pop the RTL gave up takes the reference's
   value if it has one then (the RTL then lacks it: a divergence).

   Both sides record a trace (dsl/src/trace.ml): the closed-loop
   reference's pins and host calls, the RTL's pins, host results and
   late-port faults. At exit (or E2E_MAX_CYCLES RTL cycles, default
   400000) the RTL's host finishes its queue, each side's final status of
   every instance is taken, both run [tail] cycles more, and the traces
   are compared with the program's tolerances (Trace.tolerances) up to the
   last cycle less [tail] (Trace.compare's [cut]). Where the bench's own
   interpreter (open loop) and the closed-loop reference differ in host
   values, the line says so ("open-loop ref differs"): the bench's
   stimulus, timed for the open-loop reference, met the RTL elsewhere.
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

(* The closed-loop reference is the core interpreter
   (dsl/core/core_interp.ml) for a program whose processes all have core
   versions (Core_interp.covers: the ported boards, registry.ml); else
   the old one. E2E_REF=old: the old one always (r5 W1: core is the
   default). *)
module Cref = struct
  module C = Jscore.Core_interp

  type t = Old of R.t | Core of C.t * (string -> string -> int) (* a FIFO's old width, by instance and name *)

  (* the core boards' registry (by the old process name), where the
     instance's host names match *)
  let lookup (ii : Ir.instance) =
    match Jscore_boards.Registry.find ii.process.p_name with
    | Some r -> let p = r.make () in if Jscore_compile.Core_barrel.matches ii p then Some p else None
    | None -> None

  let create prog =
    let width inst name =
      match List.find_opt (fun (ii : Ir.instance) -> ii.i_name = inst) prog.Ir.instances with
      | Some ii -> Hashtbl.fold (fun _ (c : Ir.channel) acc -> if c.chan_name = name then c.chan_width else acc) (Jscompile.Barrel_image.chans_of ii.process) 16
      | None -> 16
    in
    if Sys.getenv_opt "E2E_REF" <> Some "old" && C.covers ~lookup prog then Core (C.create ~lookup prog, width) else Old (R.create prog)

  let status = function Old r -> R.status r | Core (c, _) -> C.status c
  let start = function Old r -> R.start r | Core (c, _) -> C.start c
  let stop = function Old r -> R.stop r | Core (c, _) -> C.stop c
  let write = function Old r -> R.write r | Core (c, _) -> C.write c
  let write_elt = function Old r -> R.write_elt r | Core (c, _) -> C.write_elt c
  let push = function Old r -> R.push r | Core (c, _) -> C.push c
  let pop = function Old r -> R.pop r | Core (c, w) -> fun inst name -> C.pop ~width:(w inst name) c inst name
  let read = function Old r -> R.read r | Core (c, _) -> C.read c
  let read_elt = function Old r -> R.read_elt r | Core (c, _) -> C.read_elt c
  let cycle = function Old r -> R.cycle r | Core (c, _) -> C.cycle c
  let outputs = function Old r -> R.outputs r | Core (c, _) -> C.outputs c
  let step = function Old r -> R.step r | Core (c, _) -> C.step c
end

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
  (* r4-e2e-start: the closed-loop reference *)
  c : Cref.t;
  ctrace : Trace.t;
  crec : Trace.pins;
  cwait : (string * (unit -> unit)) Queue.t; (* calls waiting for an instance to be idle *)
  cpops : (string * string * int) Queue.t; (* pops the RTL made: instance, FIFO, the last cycle *)
  widths : (string * string, int) Hashtbl.t; (* a param's or FIFO's width, from the bench's calls *)
  mutable cnote : string; (* a call the reference refused *)
}

let current_test = ref "-"
let chips : t list ref = ref []
(* the RTL's cycle cap: Caps (one table) *)
(* r4-lowerfix: the timing switches' tests (dsl/interp/test/t_lower.ml,
   named flag_...) compare pins strictly: every change within [strict_k]
   cycles of the reference's, its absolute cycle (from cycle 0, the
   board's ready cycle) and each interval, inside frames or not (the
   default lets a gap between frames be anything). k: the RTL's measured spread with every switch on (the op issue: up
   to 8 cycles an op at 1 slot, and the threads' slot offsets there), the
   switch's error past it (t_lower.ml); 4 by default. *)
let strict_ks = [ ("flag_holds", 10); ("flag_drive_release", 20); ("flag_hoist", 10); ("flag_rest_after_send", 20); ("mdio_absent", 2) (* r4-tvfix bug L: the TA bit's last half (9 of 12 before); its start within 4 *) ]
let strict test = (String.length test > 5 && String.sub test 0 5 = "flag_") || List.mem_assoc test strict_ks

let strict_k test = Option.value (List.assoc_opt test strict_ks) ~default:4

let tolerances test prog =
  let tol = E2e_rules.tolerances prog in
  if strict test then (
    let k = strict_k test in
    fun _ -> { Trace.edge = k; gap = max_int; start = max k 4 })
  else tol

(* each pin's rule (E2e_rules): the clocks the chip drives under
   Core.Window.interval, their data at the sample edges; a strict test's
   pins all [Edges] *)
let rules test prog =
  let tol = tolerances test prog in
  if strict test then fun p -> Trace.Edges (tol p) else E2e_rules.rules ~lookup:(fun ii -> if Sys.getenv_opt "E2E_REF" = Some "old" then None else Cref.lookup ii) ~tol prog

let max_cycles test =
  match Sys.getenv_opt "E2E_MAX_CYCLES" with
  | Some s -> int_of_string s
  | None -> Caps.cap test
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
          (* r5-lower: E2E_CORE=1: an instance whose process has a core version
             (dsl/core/boards/registry.ml) runs the core-compiled code *)
          let insts, bank =
            if Sys.getenv_opt "E2E_CORE" = None then (insts, [])
            else
              let lookup (ii : Ir.instance) =
                match Jscore_boards.Registry.find ii.process.p_name with
                | Some r -> let p = r.make () in if Jscore_compile.Core_barrel.matches ii p then Some (p, r.min_period) else None (* else another process of that name *)
                | None -> None
              in
              (* one coder bank for the image (r5-coded: package R5) *)
              let l, bank, rows = Jscore_compile.Core_barrel.compile_program ~lookup ~board:prog.prog_name prog insts in
              List.iter2
                (fun (ii : Ir.instance) ((ci : Jscompile.Barrel.inst), c) ->
                  match (c : Jscore_compile.Core_barrel.compiled option) with
                  | None -> (match ci.error with Some m when lookup ii <> None -> Printf.printf "  core %s (%s): ERROR %s\n" ii.i_name ii.process.p_name m | _ -> ())
                  | Some c ->
                      let bi = List.nth insts (Option.get (List.find_index (fun (x : Ir.instance) -> x == ii) prog.instances)) in
                      Printf.printf "  core %s (%s): words %d slots %s (old: words %d slots %s)%s%s\n" ii.i_name ii.process.p_name c.inst.a_words
                        (match c.slots with Some k -> string_of_int k | None -> ">8") bi.a_words (match bi.slots_a with Some k -> string_of_int k | None -> ">8")
                        (match c.inst.error with Some m -> " ERROR " ^ m | None -> "") (if c.why = "" then "" else " (check: " ^ c.why ^ ")"))
                prog.instances l;
              if bank <> [] then Printf.printf "  core bank (%s): %d rows of %d\n" prog.prog_name rows (List.length bank);
              (List.map fst l, bank)
          in
          let b = Jscompile.Barrel_image.of_program ~bank ~board:prog.prog_name prog insts in
          (* E2E_DETAILS: the compiler's per-instance report (jsc -v) *)
          if Sys.getenv_opt "E2E_DETAILS" <> None then List.iter (fun i -> Jscompile.Barrel.details i; Jscompile.Barrel.listing i) insts;
          (match Sys.getenv_opt "E2E_IMAGES" with
          | Some dir ->
              Out_channel.with_open_text (Filename.concat dir (prog.prog_name ^ ".img")) (fun oc -> output_string oc (Js_asic.Bhost.to_string b.image));
              Out_channel.with_open_text (Filename.concat dir (prog.prog_name ^ ".dis")) (fun oc ->
                  Array.iteri (fun k w -> Printf.fprintf oc "%4d %08x %s\n" k w (try Js_asic.Bisa.show (Js_asic.Bisa.decode_a w) with _ -> "?")) b.image.prog)
          | None -> ());
          (* the image's timing gaps (what it runs late), in the test's log:
             the first cause of a timing FAIL is often here *)
          if b.image.gaps <> [] then Printf.printf "  image gaps (%s): %s\n" prog.prog_name (String.concat "; " b.image.gaps);
          if b.problems = [] then Ok b.image else Error ("image: " ^ String.concat "; " b.problems)
        with e -> Error ("compile: " ^ Printexc.to_string e)
      in
      Hashtbl.replace images key r;
      r

let pins = R.pins
let index = R.index
let resolve = R.resolve

(* A pop's slack on the RTL: the comparator's start tolerance of the
   program's pins, the largest (>= 64): the RTL may make a value that much
   later than the reference and still pass on its pins. A pop that finds the
   RTL's FIFO empty is retried until its RTL cycle is the reference's pop
   cycle plus this slack (docs/flow.md section 3); after it, the value is
   not there (a missing pop: the comparator fails it). *)
let pop_slack (prog : Ir.program) =
  let tol = E2e_rules.tolerances prog in
  List.fold_left (fun acc p -> max acc (tol p).Trace.start) 64 (List.init R.pins Fun.id)

(* ---------------- The closed-loop reference ---------------- *)

(* a value wider than an int (usb_ls's 68-bit ep0_in) whole: the closed
   loop reads its pushes back from these *)
let hex b =
  if B.width b <= 62 then Printf.sprintf "%x" (B.to_int b)
  else
    let s = Hardcaml.Constant.to_hex_string ~signedness:Unsigned (B.to_constant b) in
    let rec strip i = if i < String.length s - 1 && s.[i] = '0' then strip (i + 1) else i in
    String.sub s (strip 0) (String.length s - strip 0)
let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"

(* the cycles between the chip's taking a start (its frame's end) and the
   thread's first issue that the ready walk does not count (the host
   block's write to the thread's PC) *)
let latch_slack = 4

(* each instance's pins (the IR's indexes; a lanes pin's lanes too) *)
let inst_pins (inst : Ir.instance) =
  List.concat_map
    (fun ((p : Ir.pin), ph) ->
      let i = R.index ph in
      match p.kind with Lanes l -> i :: List.mapi (fun k _ -> i + k + 1) l | _ -> [ i ])
    inst.pins

(* a later start of [inst]'s [tr]: its pins and the bound on its latency:
   the ready walk from the entry (no pre-run after go) at the worst slot
   phase (the table's last entry first) *)
let late (prog : Ir.program) (img : Js_asic.Bhost.image) =
  let ops = lazy (Array.map (fun w -> try Js_asic.Bisa.decode_a w with _ -> Js_asic.Bisa.Nop) img.prog) in
  fun inst tr ->
    match (List.find_opt (fun (i : Ir.instance) -> i.i_name = inst) prog.instances, Js_asic.Bhost.thread img inst) with
    | Some i, Some th -> (
        match List.assoc_opt tr th.entries with
        | Some pc -> Some { Trace.l_pins = inst_pins i; bound = Jscompile.Barrel_image.ready_cycles ~first:7 (Lazy.force ops) pc th.t_slots + latch_slack }
        | None -> None)
    | _ -> None

let crecord t now op inst name value = Trace.add t.ctrace (Host { t = now; op; inst; name; value })

(* a call that needs the instance idle: now, or once it is *)
let cwhen_idle t inst f = if Queue.is_empty t.cwait && Cref.status t.c inst <> Busy then f () else Queue.add (inst, f) t.cwait

let crefuse t what e = if t.cnote = "" then t.cnote <- Printf.sprintf "the closed-loop reference refused %s: %s" what (Printexc.to_string e)

let cbits t inst name v =
  let w = Option.value ~default:62 (Hashtbl.find_opt t.widths (inst, name)) in
  if w <= 62 then B.of_int ~width:w (int_of_string ("0x" ^ v)) else B.of_hex ~width:w v

(* the pops waiting, in order; each tried once a cycle until its last *)
let cpops_run t now =
  let rec go () =
    match Queue.peek_opt t.cpops with
    | None -> ()
    | Some (inst, name, last) -> (
        match Cref.pop t.c inst name with
        | Some x -> ignore (Queue.take t.cpops); crecord t now "pop" inst name (hex x); go ()
        | None -> if now >= last then (ignore (Queue.take t.cpops); go ()))
  in
  go ()

(* lx-data: an array element's host name, [name[i]] (write_elt below) *)
let elt name = try Scanf.sscanf name "%[^[][%d]%!" (fun a i -> Some (a, i)) with _ -> None

let on_host t r op inst name v =
  let now = Rtl.now r in
  match (op, v) with
  | "start", _ -> cwhen_idle t inst (fun () -> (try Cref.start t.c inst name with e -> crefuse t "a start" e); crecord t (Rtl.now r) "start" inst name "-")
  | "stop", _ -> Cref.stop t.c inst; crecord t now "stop" inst "-" "-"
  | "write", Some v ->
      let w () = match elt name with Some (a, i) -> Cref.write_elt t.c inst a i (cbits t inst name v) | None -> Cref.write t.c inst name (cbits t inst name v) in
      cwhen_idle t inst (fun () -> (try w () with e -> crefuse t "a write" e); crecord t (Rtl.now r) "write" inst name v)
  | "push", Some v -> if Cref.push t.c inst name (cbits t inst name v) then crecord t now "push" inst name v else crefuse t "a push" (Failure "full")
  | "read", _ -> crecord t now "read" inst name (hex (match elt name with Some (a, i) -> Cref.read_elt t.c inst a i | None -> Cref.read t.c inst name))
  | "pop", Some _ -> Queue.add (inst, name, now + pop_slack t.prog) t.cpops; cpops_run t now
  | "pop", None -> Queue.add (inst, name, now) t.cpops; cpops_run t now
  | "status", _ -> crecord t now "status" inst "-" (show_status (Cref.status t.c inst))
  | _ -> ()

let on_cycle t n levels =
  if Cref.cycle t.c <> n then failwith (Printf.sprintf "e2e: the closed-loop reference at %d, the RTL at %d" (Cref.cycle t.c) n);
  (* the calls waiting for idle, in order *)
  let rec idle () =
    match Queue.peek_opt t.cwait with
    | Some (inst, f) when Cref.status t.c inst <> Busy -> ignore (Queue.take t.cwait); f (); idle ()
    | _ -> ()
  in
  idle ();
  cpops_run t n;
  Trace.sample t.crec n (Array.map (fun (o : out) -> (o.enable && o.value, o.enable)) (Cref.outputs t.c));
  ignore (Cref.step t.c levels)

(* [~jitter] is the interpreter's (the RTL and the closed-loop reference
   have their own costs) *)
let create ?jitter (prog : Ir.program) =
  let i = R.create ?jitter prog in
  let itrace = Trace.create () in
  let ctrace = Trace.create () in
  let t =
    { i; rtl = None; prog; test = !current_test; note = ""; itrace; irec = Trace.pins itrace; stopped = []; limit_hit = false;
      c = Cref.create prog; ctrace; crec = Trace.pins ctrace; cwait = Queue.create (); cpops = Queue.create (); widths = Hashtbl.create 8; cnote = "" }
  in
  (match image prog with
  | Ok img -> (
      try
        let r = Rtl.create img in
        r.on_cycle <- on_cycle t;
        (* the cycle-0 rule (Rtl.go) is the core's: its first Put is at cycle 0 *)
        r.first_item_zero <- (match t.c with Cref.Core _ -> true | Cref.Old _ -> false);
        r.on_host <- on_host t r;
        t.rtl <- Some r
      with e -> t.note <- "RTL not built: " ^ Printexc.to_string e)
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

(* time-dependent: only the final status is compared (at exit) *)
let status t inst = R.status t.i inst

let write t inst name v =
  R.write t.i inst name v;
  Hashtbl.replace t.widths (inst, name) (B.width v);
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
  Hashtbl.replace t.widths (inst, n) (B.width v);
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
  Hashtbl.replace t.widths (inst, name) (B.width v);
  if ok then (
    host t "push" inst name (hex v);
    (* a value wider than an int (usb_ls's 68-bit ep0_in) as its 16-bit words, low first *)
    let n = Js_asic.Bhost.words_of_width (B.width v) in
    if B.width v > 62 then on_rtl t (fun r -> Rtl.push_words r inst name ~shown:(hex v) (List.init n (fun k -> B.to_int (B.select (B.uresize v (16 * n)) ((16 * k) + 15) (16 * k)))))
    else on_rtl t (fun r -> Rtl.push r inst name (B.to_int v)));
  ok

let pop t inst name =
  let v = R.pop t.i inst name in
  (match v with
  | Some x ->
      host t "pop" inst name (hex x);
      let until = R.cycle t.i + pop_slack t.prog in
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
          (* both run [tail] cycles more (the RTL's lag at the end), the
             reference's pins compared up to the last cycle less it *)
          let tail = pop_slack t.prog in
          for _ = 1 to tail do
            ignore (Rtl.cycle r)
          done;
          let cut = Rtl.now r - tail in
          let want = t.ctrace and got = r.trace in
          (match Sys.getenv_opt "E2E_TRACES" with
          | Some dir ->
              let f s = Filename.concat dir (Printf.sprintf "%s.%s.%s.trace" t.test t.prog.prog_name s) in
              Out_channel.with_open_text (f "interp") (fun oc -> output_string oc (Trace.to_string want));
              Out_channel.with_open_text (f "open") (fun oc -> output_string oc (Trace.to_string t.itrace));
              Out_channel.with_open_text (f "rtl") (fun oc -> output_string oc (Trace.to_string got))
          | None -> ());
          let stretch = ref [] in
          let div, lats = Trace.compare_report ~rule:(rules t.test t.prog) ~interval:E2e_rules.interval ~stretch ~late:(late t.prog r.img) ~cut want got in
          (* the worst stretch of a clock the chip drives (Window.interval) *)
          let stretch =
            match List.sort (fun (_, a) (_, b) -> compare b a) !stretch with
            | (p, s) :: _ -> Printf.sprintf "; stretch %s %d" (Trace.pin_name p) s
            | [] -> ""
          in
          (* the start latency per instance: the largest excess over the
             reference's of a start's first change (its earliest pin) *)
          let per_start = Hashtbl.create 8 in
          List.iter
            (fun (l : Trace.latency) ->
              let k = (l.inst, l.s_at) in
              match Hashtbl.find_opt per_start k with Some (l' : Trace.latency) when l'.ref_lat <= l.ref_lat -> () | _ -> Hashtbl.replace per_start k l)
            lats;
          let per_inst = Hashtbl.create 4 in
          Hashtbl.iter
            (fun _ (l : Trace.latency) ->
              let n, mx, b = Option.value ~default:(0, min_int, l.lbound) (Hashtbl.find_opt per_inst l.inst) in
              Hashtbl.replace per_inst l.inst (n + 1, max mx (l.rtl_lat - l.ref_lat), b))
            per_start;
          let latency =
            Hashtbl.fold (fun inst (n, mx, b) acc -> Printf.sprintf "%s %d starts excess max %d/%d" inst n mx b :: acc) per_inst []
            |> List.sort compare |> String.concat ", "
          in
          let latency = if latency = "" then "" else "; later-start latency: " ^ latency in
          (* the bench's own (open-loop) interpreter against the closed-loop
             reference: host values only *)
          let hosts (tr : Trace.t) = { Trace.timed = false; rev = List.filter (function Trace.Host _ -> true | _ -> false) tr.rev } in
          let drift = Trace.compare (hosts t.itrace) (hosts want) in
          (* the RTL cut at its cap before the bench's end: the closed-loop
             reference stops with it, so the bench's results after the cut
             are not checked; where its host values differ from the
             bench's interpreter's the run fails (not reached) *)
          let capped = match drift with Some d when t.limit_hit -> Printf.sprintf "the RTL cut at %d (E2E_MAX_CYCLES, e2e/caps.ml) before the bench's results: open-loop ref %s" (max_cycles t.test) (Trace.show_div d) | _ -> "" in
          let cnote = String.concat "; " (List.filter (( <> ) "") [ t.cnote; capped ]) in
          let drift = match drift with Some d when capped = "" -> "; open-loop ref differs: " ^ Trace.show_div d | _ -> "" in
          let note = if cnote = "" then "" else "; " ^ cnote in
          match div with
          | None when cnote = "" ->
              ( "PASS",
                Printf.sprintf "%d cycles%s, %d pin changes%s%s%s" (R.cycle t.i) (if t.limit_hit then Printf.sprintf " (RTL to %d)" (max_cycles t.test) else "")
                  (List.length (List.filter (function Trace.Pin _ -> true | _ -> false) (Trace.events got))) latency stretch drift )
          | None -> ("FAIL", cnote ^ latency ^ stretch)
          | Some d ->
              let n f = List.length (List.filter f (Trace.events got)) in
              ( "FAIL",
                Printf.sprintf "%s [RTL: %d pin changes, %d host results, %d faults]%s%s%s%s" (Trace.show_div d)
                  (n (function Trace.Pin _ -> true | _ -> false))
                  (n (function Trace.Host _ -> true | _ -> false))
                  (n (function Trace.Fault _ -> true | _ -> false)) note latency stretch drift )))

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

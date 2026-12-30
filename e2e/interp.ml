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
(* the core image's Window.take lag per instance (prog/instance: its
   schedule check's at its slot count), for the core reference *)
let take_lags : (string, int) Hashtbl.t = Hashtbl.create 16

module Cref = struct
  module C = Jscore.Core_interp

  type t = Old of R.t | Core of C.t

  (* the core boards' registry (by the old process name), where the
     instance's host names match *)
  let lookup (ii : Ir.instance) = Option.map fst (Jscore_boards.Registry.lookup ii)

  let create prog =
    (* a program the core refuses (Core.Wiring: two drivers or port
       users of a pin) has no core image either: the old reference, the
       image's refusal its SKIP *)
    let take_lag (ii : Ir.instance) = Hashtbl.find_opt take_lags (prog.Ir.prog_name ^ "/" ^ ii.i_name) in
    if Sys.getenv_opt "E2E_REF" <> Some "old" && C.covers ~lookup prog then (match C.create ~take_lag ~lookup prog with c -> Core c | exception C.Unsupported _ -> Old (R.create prog)) else Old (R.create prog)

  let status = function Old r -> R.status r | Core c -> C.status c
  let start = function Old r -> R.start r | Core c -> C.start c
  let stop = function Old r -> R.stop r | Core c -> C.stop c
  let write = function Old r -> R.write r | Core c -> C.write c
  let write_elt = function Old r -> R.write_elt r | Core c -> C.write_elt c
  let push = function Old r -> R.push r | Core c -> C.push c
  let pop = function Old r -> R.pop r | Core c -> C.pop c
  let read = function Old r -> R.read r | Core c -> C.read c
  let read_elt = function Old r -> R.read_elt r | Core c -> C.read_elt c
  let cycle = function Old r -> R.cycle r | Core c -> C.cycle c
  let outputs = function Old r -> R.outputs r | Core c -> C.outputs c
  let step = function Old r -> R.step r | Core c -> C.step c
end

(* r5-w8b: closed-loop peers. A model of the other side of a clock the
   chip drives (a flash, a PHY, a card, an encoder, a TAP, an SWD target;
   dsl/interp/test/harness.ml [peer]) or another chip's program (a twin:
   [twin]) answers the edges it sees. The bench's copy sees the bench's
   (open-loop) interpreter; each chip with closed nets has two worlds more,
   each with its own copy of every model and twin: the RTL's (its pins
   from go on: Rtl.inputs, the chip's drive in the cycle, Rtl.drive) and
   the closed-loop reference's (its outputs, on_cycle). A world resolves
   each closed net (a net only the chip and its twins are on) from its
   side's drive, its twins' and its models' pins, as the bench does (a
   model runs first and sees the levels of the cycle before); the chip's
   other pins keep the bench's levels. So the RTL and the reference each
   meet a peer that follows their own clock, pauses (stretch) and latency
   included, and the same model code is all three copies. *)
type world = {
  wnets : (string * int list) array; (* a closed net: the chip's pins on it *)
  wlast : bool array; (* each closed net's level, the cycle before *)
  mutable wouts : out array; (* the side's drive in this cycle *)
  mutable wnow : int; (* the world's cycles *)
  mutable ticks : (unit -> unit) list; (* the models (reversed) *)
  mutable drives : (int * bool option ref) list; (* a model's pin: the net, its drive (None: released) *)
  mutable twins : (R.t * (int * int list) list * (int list * (unit -> bool)) list) list;
      (* a twin: its pins on closed nets, its pins on the others with the bench's level *)
}

let world_create nets =
  let wnets = Array.of_list nets in
  { wnets; wlast = Array.make (Array.length wnets) true; wouts = Array.make R.pins { value = false; enable = false }; wnow = 0; ticks = []; drives = []; twins = [] }

let world_net w name =
  let rec go i = if i >= Array.length w.wnets then None else if fst w.wnets.(i) = name then Some i else go (i + 1) in
  go 0

(* one cycle of a world: its side's drive [outs] in this cycle and the
   bench's [levels] for the chip in, the chip's levels out *)
let world_step w (outs : out array) levels =
  w.wouts <- outs;
  List.iter (fun f -> f ()) (List.rev w.ticks);
  let touts = List.map (fun (r, _, _) -> R.outputs r) w.twins in
  let lv = Array.copy levels in
  Array.iteri
    (fun i (_, pins) ->
      let ds =
        List.map (fun p -> outs.(p)) pins
        @ List.concat (List.map2 (fun (_, tp, _) (o : out array) -> List.map (fun p -> o.(p)) (Option.value ~default:[] (List.assoc_opt i tp))) w.twins touts)
        @ List.filter_map (fun (j, r) -> if j = i then Option.map (fun v -> { value = v; enable = true }) !r else None) w.drives
      in
      let v = R.resolve ds in
      w.wlast.(i) <- v;
      List.iter (fun p -> lv.(p) <- v) pins)
    w.wnets;
  List.iter2
    (fun (r, tp, others) (o : out array) ->
      let wires = Array.map (fun x -> R.resolve [ x ]) o in
      List.iter (fun (i, ps) -> List.iter (fun p -> wires.(p) <- w.wlast.(i)) ps) tp;
      List.iter (fun (ps, f) -> let v = f () in List.iter (fun p -> wires.(p) <- v) ps) others;
      ignore (R.step r wires))
    w.twins touts;
  w.wnow <- w.wnow + 1;
  lv

(* W10a, transition: E2E_RECORD=dir records each chip's scenario (what
   the RTL and the closed-loop reference are given: the levels at its pins
   each cycle, the host calls the RTL host makes, between which steps) as
   data, dir/<test>.scn, for the core-native e2e (e2e/play.ml), and runs
   neither the RTL nor the reference *)
let recdir = Sys.getenv_opt "E2E_RECORD"

type recd = { buf : Buffer.t; mutable lv : bool array option; mutable run : int; mutable twin_of : (int * string) list; mutable peers : int }

let rec_flush r = if r.run > 0 then (Printf.bprintf r.buf "s %d\n" r.run; r.run <- 0)
let rec_call r fmt = Printf.ksprintf (fun s -> rec_flush r; Buffer.add_string r.buf ("c " ^ s ^ "\n")) fmt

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
  mutable worlds : (world * world) option; (* r5-w8b: the RTL's, the reference's *)
  mutable mirrors : R.t list; (* r5-w8b: this chip's twins in other chips' worlds (its host calls go to them too) *)
  (* W7f: the host driver's frame FIFO pairs (Host_bytes, Registry.pairs):
     an instance's driver to the chip, and one back for an old reference *)
  drivers : (string * Jscore.Host_bytes.driver * Jscore.Host_bytes.driver) list;
  recd : recd option;
  mutable idx : int; (* the chip's number in its test (E2E_RECORD) *)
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

let core_lookup ii = if Sys.getenv_opt "E2E_REF" = Some "old" then None else Cref.lookup ii

let tolerances test prog =
  (* CORE_TAKE=late: each core instance's pins by its image's take lag
     (Core_interp's: Pkg.take_lag for one with none) *)
  let take (ii : Ir.instance) =
    if Sys.getenv_opt "CORE_TAKE" <> Some "late" then 0
    else Option.value ~default:(snd (Jscore.Core.Window.take ~now:0 ())) (Hashtbl.find_opt take_lags (prog.Ir.prog_name ^ "/" ^ ii.i_name))
  in
  let tol = E2e_rules.tolerances ~lookup:core_lookup ~take prog in
  if strict test then (
    let k = strict_k test in
    fun _ -> { Trace.edge = k; gap = max_int; start = max k 4 })
  else tol

(* each pin's rule (E2e_rules): the clocks the chip drives under
   Core.Window.interval, their data at the sample edges; a strict test's
   pins all [Edges] *)
let rules test prog =
  let tol = tolerances test prog in
  if strict test then fun p -> Trace.Edges (tol p) else E2e_rules.rules ~lookup:core_lookup ~tol prog

let max_cycles test =
  match Sys.getenv_opt "E2E_MAX_CYCLES" with
  | Some s -> int_of_string s
  | None -> Caps.cap test
let begin_test name = current_test := name

(* the core instances an image runs past their schedule check (Barrel.inst
   unchecked: no slot count passed), by program: each verdict says so *)
let unchecked : (string, string list) Hashtbl.t = Hashtbl.create 8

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
              let lookup (ii : Ir.instance) = Option.map (fun (p, (r : Jscore_boards.Registry.entry)) -> (p, r.min_period)) (Jscore_boards.Registry.lookup ii) in
              (* one coder bank for the image (r5-coded: package R5) *)
              let l, bank, rows = Jscore_compile.Core_barrel.compile_program ~lookup ~board:prog.prog_name prog insts in
              List.iter2
                (fun (ii : Ir.instance) ((ci : Jscompile.Barrel.inst), c) ->
                  match (c : Jscore_compile.Core_barrel.compiled option) with
                  | None -> (match ci.error with Some m when lookup ii <> None -> Printf.printf "  core %s (%s): ERROR %s\n" ii.i_name ii.process.p_name m | _ -> ())
                  | Some c ->
                      (match (c.inst.error, c.take) with None, Some l -> Hashtbl.replace take_lags (prog.prog_name ^ "/" ^ ii.i_name) l | _ -> ());
                      Option.iter (fun _ -> Hashtbl.replace unchecked prog.prog_name (ii.i_name :: Option.value ~default:[] (Hashtbl.find_opt unchecked prog.prog_name))) c.inst.unchecked;
                      let bi = List.nth insts (Option.get (List.find_index (fun (x : Ir.instance) -> x == ii) prog.instances)) in
                      Printf.printf "  core %s (%s): words %d slots %s (old: words %d slots %s)%s%s\n" ii.i_name ii.process.p_name c.inst.a_words
                        (match c.slots with Some k -> string_of_int k | None -> ">8") bi.a_words (match bi.slots_a with Some k -> string_of_int k | None -> ">8")
                        (match c.inst.error with Some m -> " ERROR " ^ m | None -> "") (if c.why = "" then "" else " (check: " ^ c.why ^ ")"))
                prog.instances l;
              if bank <> [] then Printf.printf "  core bank (%s): %d rows of %d\n" prog.prog_name rows (List.length bank);
              flush stdout;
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

let hex b =
  if B.width b <= 62 then Printf.sprintf "%x" (B.to_int b)
  else
    let n = (B.width b + 3) / 4 in
    let s = String.concat "" (List.init n (fun k -> let lo = 4 * (n - 1 - k) in Printf.sprintf "%x" (B.to_int (B.select b (min (B.width b - 1) (lo + 3)) lo)))) in
    let rec strip s = if String.length s > 1 && s.[0] = '0' then strip (String.sub s 1 (String.length s - 1)) else s in
    strip s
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
  if w <= 62 then B.of_int ~width:w (int_of_string ("0x" ^ v))
  else B.uresize (B.concat_msb (List.init (String.length v) (fun k -> B.of_int ~width:4 (int_of_string ("0x" ^ String.make 1 v.[k]))))) w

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

(* an instance's frame FIFO pair driver that [name] is one of *)
let driver t inst name =
  List.find_map (fun (i, (d : Jscore.Host_bytes.driver), b) -> if i = inst && (name = d.pair.bytes || name = d.pair.length) then Some (d, b) else None) t.drivers

let on_host t r op inst name v =
  let now = Rtl.now r in
  match (op, v) with
  | "start", _ -> cwhen_idle t inst (fun () -> (try Cref.start t.c inst name with e -> crefuse t "a start" e); crecord t (Rtl.now r) "start" inst name "-")
  | "stop", _ -> Cref.stop t.c inst; crecord t now "stop" inst "-" "-"
  | "write", Some v ->
      let w () = match elt name with Some (a, i) -> Cref.write_elt t.c inst a i (cbits t inst name v) | None -> Cref.write t.c inst name (cbits t inst name v) in
      cwhen_idle t inst (fun () -> (try w () with e -> crefuse t "a write" e); crecord t (Rtl.now r) "write" inst name v)
  | "push", Some v -> (
      let one name v b = if Cref.push t.c inst name b then crecord t now "push" inst name v else crefuse t "a push" (Failure "full") in
      match (t.c, driver t inst name) with
      | Cref.Old _, Some (_, back) ->
          List.iter (fun (n, b) -> let v = Printf.sprintf "%x" b in one n v (cbits t inst n v)) (Jscore.Host_bytes.back back name (int_of_string ("0x" ^ v)))
      | Cref.Core _, Some _ -> one name v (B.of_int ~width:16 (int_of_string ("0x" ^ v)))
      | _ -> one name v (cbits t inst name v))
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
  let outs = Cref.outputs t.c in
  Trace.sample t.crec n (Array.map (fun (o : out) -> (o.enable && o.value, o.enable)) outs);
  let levels = match t.worlds with Some (_, w) -> world_step w outs levels | None -> levels in
  ignore (Cref.step t.c levels)

(* [~jitter] is the interpreter's (the RTL and the closed-loop reference
   have their own costs) *)
let create ?jitter (prog : Ir.program) =
  let i = R.create ?jitter prog in
  let itrace = Trace.create () in
  let ctrace = Trace.create () in
  (* the image first: its core instances' take lags are the reference's *)
  ignore (image prog);
  let t =
    { i; rtl = None; prog; test = !current_test; note = ""; itrace; irec = Trace.pins itrace; stopped = []; limit_hit = false;
      c = Cref.create prog; ctrace; crec = Trace.pins ctrace; cwait = Queue.create (); cpops = Queue.create (); widths = Hashtbl.create 8; cnote = ""; worlds = None; mirrors = [];
      drivers = List.concat_map (fun (ii : Ir.instance) -> List.map (fun p -> (ii.i_name, Jscore.Host_bytes.driver p, Jscore.Host_bytes.driver p)) (Jscore_boards.Registry.pairs ii)) prog.instances;
      recd = Option.map (fun _ -> { buf = Buffer.create 4096; lv = None; run = 0; twin_of = []; peers = 0 }) recdir; idx = List.length (List.filter (fun c -> c.test = !current_test) !chips) }
  in
  (match if recdir <> None then Error "recording" else image prog with
  | Ok img -> (
      try
        let r = Rtl.create img in
        r.on_cycle <- on_cycle t;
        (* the cycle-0 rule (Rtl.go) is the core's: its first Put is at
           cycle 0; a core reference beside today's image (no E2E_CORE)
           keeps the ready cycle *)
        r.first_item_zero <- (match t.c with Cref.Core _ -> Sys.getenv_opt "E2E_CORE" <> None | Cref.Old _ -> false);
        r.on_host <- on_host t r;
        t.rtl <- Some r
      with e -> t.note <- "RTL not built: " ^ Printexc.to_string e)
  | Error m -> t.note <- m);
  chips := t :: !chips;
  t

let cycle t = R.cycle t.i
let outputs t = R.outputs t.i

(* r5-w8b: [nets] (each a name and the chip's pins on it) closed in the
   chip's worlds (once: a later call keeps the first's) *)
let closed t ~nets =
  (match t.recd with Some r when t.worlds = None -> rec_flush r; List.iter (fun (n, ps) -> Printf.bprintf r.buf "closed %s %s\n" n (String.concat " " (List.map string_of_int ps))) nets | _ -> ());
  if recdir <> None && t.worlds = None then t.worlds <- Some (world_create nets, world_create nets);
  if t.worlds = None then (
    let wr = world_create nets and wc = world_create nets in
    t.worlds <- Some (wr, wc);
    match t.rtl with
    | Some r -> r.inputs <- (fun lv -> world_step wr (Array.map (fun (value, enable) -> { value; enable }) (Rtl.drive r)) lv)
    | None -> ())

(* a model in each world: [make] gives its tick, once a cycle there *)
let peer t make =
  Option.iter (fun r -> rec_flush r; Buffer.add_string r.buf "peer\n") t.recd;
  match t.worlds with
  | None -> invalid_arg "Interp.peer: no closed nets (Interp.closed)"
  | Some (wr, wc) ->
      List.iter
        (fun w ->
          let lvl name = match world_net w name with Some i -> w.wlast.(i) | None -> true in
          let pin name =
            match world_net w name with
            | Some i -> let r = ref None in w.drives <- (i, r) :: w.drives; r
            | None -> invalid_arg ("Interp.peer: " ^ name ^ " is not a closed net")
          in
          w.ticks <- make ~lvl ~pin ~outs:(fun () -> w.wouts) ~now:(fun () -> w.wnow) :: w.ticks)
        [ wr; wc ]

(* [other]'s program in each of [t]'s worlds, [other]'s host calls made
   there too: [nets] its pins on [t]'s closed nets (by name), [others] its
   pins on other nets with their level (the bench's) *)
let twin t other ~nets ~others =
  Option.iter (fun r -> rec_flush r; Printf.bprintf r.buf "twin %d %s\n" other.idx (String.concat " " (List.map (fun (n, ps) -> n ^ "=" ^ String.concat "," (List.map string_of_int ps)) nets)); ignore others) t.recd;
  match t.worlds with
  | None -> invalid_arg "Interp.twin: no closed nets (Interp.closed)"
  | Some (wr, wc) ->
      List.iter
        (fun w ->
          let r = R.create other.prog in
          let tp = List.filter_map (fun (n, ps) -> Option.map (fun i -> (i, ps)) (world_net w n)) nets in
          w.twins <- w.twins @ [ (r, tp, others) ];
          other.mirrors <- r :: other.mirrors)
        [ wr; wc ]

(* a host call on a twin: as far as it goes (its world's time is not the bench's) *)
let mirror t f = List.iter (fun r -> try ignore (f r) with _ -> ()) t.mirrors

(* the RTL, if it is there and running; an exception there ends it *)
let on_rtl t f =
  match t.rtl with
  | None -> ()
  | Some r -> ( try f r with e -> t.note <- "RTL host: " ^ Printexc.to_string e; t.rtl <- None)

let host t op inst name value = Trace.add t.itrace (Host { t = R.cycle t.i; op; inst; name; value })

let step t (levels : bool array) =
  (match t.recd with
  | Some r -> (
      match r.lv with
      | None -> Printf.bprintf r.buf "lv %s\n" (String.concat "" (Array.to_list (Array.map (fun b -> if b then "1" else "0") levels))); r.lv <- Some (Array.copy levels)
      | Some prev ->
          let d = List.filter (fun i -> prev.(i) <> levels.(i)) (List.init (Array.length levels) Fun.id) in
          if d = [] then r.run <- r.run + 1
          else (rec_flush r; Printf.bprintf r.buf "d %s\n" (String.concat " " (List.map string_of_int d)); r.lv <- Some (Array.copy levels)))
  | None -> ());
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
  Option.iter (fun r -> rec_call r "start %s %s" inst name) t.recd;
  R.start t.i inst name;
  mirror t (fun r -> R.start r inst name);
  host t "start" inst name "-";
  on_rtl t (fun r -> Rtl.start r inst name)

let stop t inst =
  Option.iter (fun r -> rec_call r "stop %s" inst) t.recd;
  R.stop t.i inst;
  mirror t (fun r -> R.stop r inst);
  t.stopped <- inst :: t.stopped;
  host t "stop" inst "-" "-";
  on_rtl t (fun r -> Rtl.stop r inst)

(* time-dependent: only the final status is compared (at exit) *)
let status t inst = R.status t.i inst

(* r5-w7c: a value wider than an int goes as its 16-bit words (Core.Host) *)
let words16 v = List.init ((B.width v + 15) / 16) (fun k -> B.to_int (B.select v (min (B.width v - 1) ((16 * k) + 15)) (16 * k)))

let write t inst name v =
  R.write t.i inst name v;
  mirror t (fun r -> R.write r inst name v);
  Hashtbl.replace t.widths (inst, name) (B.width v);
  Option.iter (fun r -> rec_call r "write %s %s %s %d" inst name (hex v) (B.width v)) t.recd;
  host t "write" inst name (hex v);
  on_rtl t (fun r -> if B.width v > 62 then Rtl.write_words r inst name ~shown:(hex v) (words16 v) else Rtl.write r inst name (B.to_int v))

(* lx-data: a read after the reference's transaction ended waits for the
   RTL's to end too (Rtl.wait_done) *)
let after_done t inst r = match R.status t.i inst with Done | Failed _ -> Rtl.wait_done r inst | _ -> ()

let read t inst name =
  Option.iter (fun r -> rec_call r "read %s %s %d" inst name (match R.status t.i inst with Done | Failed _ -> 1 | _ -> 0)) t.recd;
  let v = R.read t.i inst name in
  host t "read" inst name (hex v);
  on_rtl t (fun r -> after_done t inst r; Rtl.read r inst name);
  v

(* lx-data: array elements: each is a host reg [name[i]] of the image
   (barrel_image.ml), written and read as a reg is *)
let write_elt t inst name i v =
  R.write_elt t.i inst name i v;
  mirror t (fun r -> R.write_elt r inst name i v);
  let n = Printf.sprintf "%s[%d]" name i in
  Hashtbl.replace t.widths (inst, n) (B.width v);
  Option.iter (fun r -> rec_call r "write %s %s %s %d" inst n (hex v) (B.width v)) t.recd;
  host t "write" inst n (hex v);
  on_rtl t (fun r -> Rtl.write r inst n (B.to_int v))

let read_elt t inst name i =
  let n = Printf.sprintf "%s[%d]" name i in
  Option.iter (fun r -> rec_call r "read %s %s %d" inst n (match R.status t.i inst with Done | Failed _ -> 1 | _ -> 0)) t.recd;
  let v = R.read_elt t.i inst name i in
  host t "read" inst n (hex v);
  on_rtl t (fun r -> after_done t inst r; Rtl.read r inst n);
  v
(* /lx-data *)

let push t inst name v =
  let ok = R.push t.i inst name v in
  mirror t (fun r -> R.push r inst name v);
  Hashtbl.replace t.widths (inst, name) (B.width v);
  match driver t inst name with
  | Some (d, _) when ok ->
      (* W7f: the host driver's words, pushed as there is room *)
      List.iter (fun (ch, w) -> Option.iter (fun r -> rec_call r "flow %s %s %x" inst ch w) t.recd; host t "push" inst ch (Printf.sprintf "%x" w); on_rtl t (fun r -> Rtl.push_flow r inst ch w)) (Jscore.Host_bytes.push d name (B.to_int v));
      ok
  | _ ->
  if ok then (
    Option.iter (fun r -> rec_call r "push %s %s %s %d" inst name (hex v) (B.width v)) t.recd;
    host t "push" inst name (hex v);
    on_rtl t (fun r -> if B.width v > 62 then Rtl.push_words r inst name ~shown:(hex v) (words16 v) else Rtl.push r inst name (B.to_int v)));
  ok

let pop t inst name =
  let v = R.pop t.i inst name in
  mirror t (fun r -> R.pop r inst name);
  (match v with
  | Some x ->
      Option.iter (fun r -> rec_call r "pop %s %s %d" inst name (B.width x)) t.recd;
      host t "pop" inst name (hex x);
      let until = R.cycle t.i + pop_slack t.prog in
      on_rtl t (fun r -> Rtl.pop r ~until inst name)
  | None -> ());
  v

let level t inst name = R.level t.i inst name
let fifo_flags t inst name = R.fifo_flags t.i inst name
let clear_fifo_flags t inst name = R.clear_fifo_flags t.i inst name; mirror t (fun r -> R.clear_fifo_flags r inst name)
let conflict t x = R.conflict t.i x
let clear_conflict t x = R.clear_conflict t.i x

(* ---------------- At exit: finish, compare, report ---------------- *)

let isa = lazy (try Rtl.isa_probe () with e -> Error ("probe raised " ^ Printexc.to_string e))

let traces_n = ref 0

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
              (* a test's chips each their own files (two of one program: .1, .2) *)
              incr traces_n;
              let f s = Filename.concat dir (Printf.sprintf "%s.%s.%d.%s.trace" t.test t.prog.prog_name !traces_n s) in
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

let rec_write () =
  match recdir with
  | None -> ()
  | Some dir ->
      let by_test = Hashtbl.create 8 in
      List.iter (fun t -> Hashtbl.replace by_test t.test (t :: Option.value ~default:[] (Hashtbl.find_opt by_test t.test))) !chips;
      Hashtbl.iter
        (fun test ts ->
          Out_channel.with_open_text (Filename.concat dir (test ^ ".scn")) (fun oc ->
              Printf.fprintf oc "scenario 1 %s\n" test;
              List.iter
                (fun t ->
                  match t.recd with
                  | None -> ()
                  | Some r ->
                      rec_flush r;
                      Printf.fprintf oc "chip %d %s\n" t.idx t.prog.prog_name;
                      List.iter
                        (fun (ii : Ir.instance) ->
                          Printf.fprintf oc "inst %s %s %s\n" ii.i_name
                            (match Jscore_boards.Registry.legacy_key ii with Some k -> k | None -> "-")
                            (String.concat " " (List.map (fun ((p : Ir.pin), ph) -> Printf.sprintf "%s=%d" p.pin_name (R.index ph)) ii.pins)))
                        t.prog.instances;
                      if t.prog.copies <> [] then Printf.fprintf oc "copies %d\n" (List.length t.prog.copies);
                      output_string oc (Buffer.contents r.buf);
                      List.iter (function Trace.Host { op; inst; name; value; _ } -> Printf.fprintf oc "o %s %s %s %s\n" op inst name value | _ -> ()) (Trace.events t.itrace);
                      List.iter (fun (ii : Ir.instance) -> Printf.fprintf oc "o status %s - %s\n" ii.i_name (show_status (R.status t.i ii.i_name))) t.prog.instances;
                      Printf.fprintf oc "end %d\n" (R.cycle t.i))
                (List.sort (fun a b -> compare a.idx b.idx) ts)))
        by_test

let () =
  at_exit (fun () ->
      rec_write ();
      let out = Option.map (fun f -> open_out_gen [ Open_append; Open_creat ] 0o644 f) (Sys.getenv_opt "E2E_OUT") in
      let isa_line = match Lazy.force isa with Ok m -> "isa ok " ^ m | Error m -> "isa FAIL " ^ m in
      Printf.printf "\n=== e2e (barrel chip RTL vs the interpreter): %d chips\n%s\n" (List.length !chips) isa_line;
      Option.iter (fun oc -> Printf.fprintf oc "%s\n" isa_line) out;
      List.iter
        (fun t ->
          let v, d = result t in
          let d = String.map (fun c -> if c = '\n' then ' ' else c) d in
          let d = match Hashtbl.find_opt unchecked t.prog.prog_name with Some l -> d ^ "; UNCHECKED schedule (core_time failed at every slot count): " ^ String.concat ", " (List.rev l) | None -> d in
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

(* cc: the certifying validator on the core (docs/arch.md section 6 W6,
   docs/studies/certify.md).

     cc CCERT ...        each certificate (corec -cert DIR): PROVED / REFUTED

   What is proved, per instance (one core process, one ISA thread): for
   every behaviour of the outside world (line levels and edges, condition
   entries, the host's words and its pops, at any times), every execution
   of the ISA program, of any length, makes the same commands as an
   execution of the core process the semantics allows (core.ml), in the
   same order with the same values: per port its configuration (the
   timer's phases in cycles, the mode) and items (the bus word: flags,
   bits), its takes of results, its aborts; per channel the words pushed
   and the pops; the condition clears; the end. And timing: every item
   starts inside its Core.Window (from idle at or after now + 3 on the
   pad; queued behind a running item at that item's end unless the item
   before is [last]; At t exactly at t, late exactly when the core is);
   a take before the next deposit when the core's is (no overrun the core
   has not); a Wait's deadline in its window (Within d: at or after now +
   d; At_t r: the core's cycle); a Stamp's cycle at or after now; a
   Config's phases equal to the port's (the chip's 12-bit counts and tick).

   How (the trusted base, each piece one definition shared with the
   interpreter, the compiler or the proofs):
   - the core side is the interpreter's thread, Core_interp.Make (Dsym):
     its statement rules over Smt_comb; Dsym owns the blocking statements
     and the leaves, and Core_interp.Cmd / coder_regs give each
     statement's bus command (the interpreter's own encoding);
   - the ISA side is Bisa_step.Make (Smt_comb) (the per-instruction
     reference the RTL is proved against, make formal-isa), issued by
     the issue rule (hw/pkg/issue_rule.ml, proved of the RTL: task ISSUE)
     with Bisa.issue_facts, on the thread's slot grid (a blocked op goes at
     its first slot at or after the cycle it can);
   - ports: one timeline per port made by the ISA's commands, timed by
     Port_spec's closed forms (Times: start, left, ready, read_j,
     change_j, hunt_from, deposit, valid_from, overrun; phase, bit_time)
     with hw/pkg/pkg.ml's stages / pipe / accept; the core is held to the
     same timeline (its windows are where it may differ);
   - the windows: Core.Window (start_lat, within);
   - the outside world (assumed, adversarial): its answers at each
     instant (pin levels, condition entry levels and rises, a channel's
     data and room, a result's bits, an edge's cycle, a host word) are
     fresh symbols, the same to both sides (the thread's reads in the
     cycles after an event see what the core sees at the event: the
     schedule check's "external events at now, the worst case"); host
     words and run lengths below 2^28 cycles; every event of a run
     between two cuts within 2^29 cycles of the run's first time (so
     the 32-bit times never wrap); a param within its width
     (a range the program requires, Lib.require, is its own branch to
     End, and a mode keeps it where it holds at the cut).

   The proof: cuts are the core's blocking statements where time passes
   (or a statement met twice in one instant); a cut's mode is the state
   abstracted (live registers in their homes, each port's configuration
   and items, times as now plus constants and unit multiples, intervals
   joined and widened); from every mode every path (both sides, forked by
   the solver) to the next cut is checked, and its end must be covered by
   a mode of that cut (induction: no depth bound).

   Condition entries and On (r5 W6c): the image's entries (cert [cond]
   lines) are checked against Cond_spec (of_mode / pair, the sources);
   a world event is frozen per instant (what the core sees at now the
   ISA sees in the cycles after: a level, data, room fresh per now; a
   fired bit set at a rise and held until its clear, the next rise at or
   after now + 1); an armed ON races every blocking op of the ISA (the
   earliest slot wins, ties to the lowest entry), the core's run loop
   the same entries before each statement; a cond Abort is the ISA's
   PCFG clear of that entry. PABORT: the STOP within Core.Window.abort
   of the core's now when an item runs past it. A queued item on a
   Clock_out line with a stretch: Window.paused from the end before
   (core_time's rule: any lateness pauses). Run-time phases are exact
   (<= 4095 or a multiple of 16); a run-time word count outside 1..16,
   or a Get the ISA waits on with nothing due and nothing armed, ends
   the path (the core is stuck there too). A var or result starts as the
   same unknown on both sides within its width; a register that is a
   term over other slots is kept as that term at a cut.

   A run-time Config's idle: the ISA's DRV of the idle level after its
   PCFGs (or none where no segment holds the pin). At_t: Window.at_t (T
   within 2^15 ahead exactly, a T past at once); a SETT's T the cycle
   within 2^15 of the SETT, from a TIME or an earlier T.

   W6c: CALL / RET (Bisa_step's, LR constant at a cut: a mode per call
   site); Put At (Window.at: T the core's cycle, T - W in at_min..at_max,
   the item's first level exactly at T); a port's flags (under, over, mis,
   lost: the Flag event, sticky until Abort; kept only where the image
   waits on it) and arb (lost: the word goes on as a repeating read, the
   queued item dropped, Port_spec's after_loss); Waits on two events (the
   first listed that holds wins); Clock_in reads at the clock's edges (at
   least Registry's min_period apart; a queued word reads the next edge
   after the word before, the obligation); a long Within's chunks
   summarized (one path past them, not one per chunk); an LDX from a
   constant table a named word, a page table's per index.

   r5 W11: a coded line's cells by Port_spec's own rules (Linecoder.Step
   over Smt_comb per cell, rows from the core's code, the coder state
   carried from word to word at a cut, a fresh one from
   Port_spec.coder_fresh; the word's end by Port_spec.word_last; `cc
   -selftest` checks it against Linecoder.encode); a driven word on a
   Clock_in line (a change per other edge plus the a hold, queued behind
   the word before at its cko); Clock_in reads kept or not, repeating
   (the next sample edges); hunting and resync reads (hunt_from, the rsy
   re-timing per read); path conditions sliced to the query's cone (an
   obligation re-checked on the whole path before it refutes;
   CC_SLICE=0 off); widening thresholds from the program's constants
   (immediates, Within deadlines; CC_THR=0 off).

   Not yet (UNSUPPORTED, never PROVED): soft flags (SFLG: no window for
   the flag's cycle), an item queued behind a repeating (or lost) word,
   Waits on three or more events, lanes, a shadow word or an ifol coder
   on a coded line, a coded line on a Clock_in, a Stamp's hunt, a
   schedule corec gives no slot count for. *)
module S = Jsverif.Smt
module SC = Jsverif.Smt_comb
module B = Js_asic.Bisa
module St = Js_asic.Bisa_step.Make (Jsverif.Smt_comb)
module PSp = Js_asic.Port_spec
module K = struct
  include PSp.Make (Jsverif.Smt_comb)
end
module Tp = Js_asic.Tport
module Core = Jscore.Core
module CI = Jscore.Core_interp
module Cmd = CI.Cmd (Jsverif.Smt_comb)
module Ev = Jscore.Core_eval.Make (Jsverif.Smt_comb)
module Pkg = Chip_pkg.Pkg
module Iss = Chip_pkg.Issue_rule

exception Unsup of string
exception Mismatch of string (* the two sides differ structurally on a path *)

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsup s)) fmt
let mismatch fmt = Printf.ksprintf (fun s -> raise (Mismatch s)) fmt
let sp = Printf.sprintf
let trace = match Sys.getenv_opt "CC_TRACE" with Some v -> int_of_string_opt v |> Option.value ~default:1 | None -> 0
(* the core's now after a Push / Pop is the cycle the thread's PUSH / POP
   is in X (Core_time's lnow; a blocked one: the world's room / word time,
   the same on both sides) *)
let accept = Pkg.port_accept

(* ==== linear times: c + sum k_i v_i (v_i 32-bit symbols) ==== *)
module Lin = struct
  type t = { c : int; m : (string * int) list (* sorted by name, no 0 *) }

  let k c = { c; m = [] }
  let v x = { c = 0; m = [ (x, 1) ] }

  let rec merge f a b =
    match (a, b) with
    | [], l -> List.filter_map (fun (x, k) -> let k = f 0 k in if k = 0 then None else Some (x, k)) l
    | l, [] -> List.filter_map (fun (x, k) -> let k = f k 0 in if k = 0 then None else Some (x, k)) l
    | (x, i) :: ra, (y, j) :: rb ->
        if x = y then (let k = f i j in if k = 0 then merge f ra rb else (x, k) :: merge f ra rb)
        else if x < y then (let k = f i 0 in if k = 0 then merge f ra b else (x, k) :: merge f ra b)
        else let k = f 0 j in if k = 0 then merge f a rb else (y, k) :: merge f a rb

  let add a b = { c = a.c + b.c; m = merge ( + ) a.m b.m }
  let sub a b = { c = a.c - b.c; m = merge ( - ) a.m b.m }
  let addk a n = { a with c = a.c + n }
  let scale n a = if n = 0 then k 0 else { c = n * a.c; m = List.map (fun (x, k) -> (x, n * k)) a.m }
  let const a = if a.m = [] then Some a.c else None
  let vars a = List.map fst a.m
  let coef a x = Option.value ~default:0 (List.assoc_opt x a.m)
  let drop a x = { a with m = List.filter (fun (y, _) -> y <> x) a.m }
  let equal a b = a.c = b.c && a.m = b.m

  let show a =
    let t = List.map (fun (x, k) -> if k = 1 then x else sp "%d%s" k x) a.m in
    String.concat " + " (t @ if a.c <> 0 || t = [] then [ string_of_int a.c ] else [])

  let tw = 32
  let tc n = S.of_int ~width:tw (n land 0xFFFFFFFF)

  let mulc n (x : S.t) =
    let neg = n < 0 in
    let n = abs n in
    let rec go acc b sh = if b = 0 then acc else go (if b land 1 = 1 then S.add acc (S.shl x (S.of_int ~width:tw sh)) else acc) (b lsr 1) (sh + 1) in
    let r = go (tc 0) n 0 in
    if neg then S.sub (tc 0) r else r

  let to_smt a = List.fold_left (fun acc (x, k) -> S.add acc (mulc k (S.var x tw))) (tc a.c) a.m
  let subst f a = List.fold_left (fun acc (x, k) -> match f x with Some l -> add acc (scale k l) | None -> add acc { c = 0; m = [ (x, k) ] }) (k a.c) a.m
end

(* the order of times: by their difference (32 bits, signed: times on a
   path are within 2^31 of each other, like the chip's 16-bit modular
   time within 2^15) *)
let neg t = S.extract t 31 31 |> fun b -> S.eq b (S.of_int ~width:1 1)
let tlt a b = neg (Lin.to_smt (Lin.sub a b))
let tle a b = S.bnot (tlt b a)
let teq a b = S.eq (Lin.to_smt (Lin.sub a b)) (Lin.tc 0)
let span = 1 lsl 28 (* the most cycles between an event and the now it is after *)

(* ==== the certificate (compile/core/core_cert.ml) ==== *)
type cert = {
  file : string;
  board : string;
  instance : string;
  process : string;
  ops : B.op array;
  entries : (string * int) list;
  labels : (string * int) list;
  homes : (string * [ `R of int | `P of int ]) list;
  pins : (string * int) list;
  chans : (string * int) list;
  cents : (int * int) list;
  flags : (string * int) list;
  polys : (int * int) list;
  tables : (string * [ `C of int | `P of int ]) list;
  take : int option; (* the image's Window.take lag (cert [take]) *)
  abort : int option; (* the image's Window.abort lag (cert [abort]) *)
  tdata : (int, int) Hashtbl.t; (* the constant region: table_base + offset -> word *)
  stretch : (int * int option) list;
  wins : (int * string) list;
  conds : (int * (string * string * int * int * int * int)) list; (* local entry -> a, b, lut, mode, thr, ts (as the image loads it) *)
  slots : int option;
  invs : (int * string * int * int) list; (* cert [inv]: per ISA pc a slot's range (Core_inv: hints) *)
  dead : (int * int) list; (* cert [dead]: per ISA pc the registers no path reads before writing (bits 0..7) *)
  pmap : int -> int; (* the certificate's pins (ops, pin and boot lines) to the ports cc runs them on *)
}

let read_cert file =
  let ic = open_in file in
  let words = ref [] in
  let c = ref { file; board = ""; instance = ""; process = ""; ops = [||]; entries = []; labels = []; homes = []; pins = []; chans = []; cents = []; flags = []; polys = []; tables = []; take = None; abort = None; tdata = Hashtbl.create 8; stretch = []; wins = []; conds = []; slots = None; invs = []; dead = []; pmap = Fun.id } in
  let i = int_of_string in
  (try
     while true do
       let l = input_line ic in
       match String.split_on_char ' ' l with
       | [ "instance"; b; n; p; _ ] -> c := { !c with board = b; instance = n; process = p }
       | [ "w"; a; h ] -> words := (i a, int_of_string ("0x" ^ h)) :: !words
       | [ "entry"; t; a ] -> c := { !c with entries = !c.entries @ [ (t, i a) ] }
       | [ "block"; l; a ] -> c := { !c with labels = !c.labels @ [ (l, i a) ] }
       | [ "home"; r; h ] -> c := { !c with homes = !c.homes @ [ (r, if h.[0] = 'r' then `R (i (String.sub h 1 1)) else `P (i (String.sub h 1 (String.length h - 1)))) ] }
       | [ "pin"; n; k ] -> c := { !c with pins = !c.pins @ [ (n, i k) ] }
       | [ "chan"; n; k ] -> c := { !c with chans = !c.chans @ [ (n, i k) ] }
       | [ "cent"; k; j ] -> c := { !c with cents = !c.cents @ [ (i k, i j) ] }
       | [ "flag"; n; k ] -> c := { !c with flags = !c.flags @ [ (n, i k) ] }
       | [ "poly"; _; w; q ] -> c := { !c with polys = !c.polys @ [ (i w, i q) ] }
       | [ "take"; n ] -> c := { !c with take = Some (i n) }
       | [ "abort"; n ] -> c := { !c with abort = Some (i n) }
       | "tdata" :: o :: ws -> List.iteri (fun j w -> Hashtbl.replace !c.tdata (Jscompile.Barrel_layout.table_base + i o + j) (i w)) ws
       | [ "table"; n; k; o ] -> c := { !c with tables = !c.tables @ [ (n, if k = "c" then `C (i o) else `P (i o)) ] }
       | [ "stretch"; k; n ] -> c := { !c with stretch = !c.stretch @ [ (i k, if n = "any" then None else Some (i n)) ] }
       | "win" :: a :: kind :: _ -> c := { !c with wins = !c.wins @ [ (i a, kind) ] }
       | [ "cond"; j; a; b; lut; m; thr; ts ] -> c := { !c with conds = !c.conds @ [ (i j, (a, b, i lut, i m, i thr, i ts)) ] }
       | [ "dead"; a; m ] -> c := { !c with dead = (i a, i m) :: !c.dead }
       | [ "inv"; a; n; lo; hi ] -> c := { !c with invs = (i a, n, i lo, i hi) :: !c.invs }
       | [ "slots"; k ] -> c := { !c with slots = (if k = "none" then None else Some (i k)) }
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic;
  let n = List.fold_left (fun m (a, _) -> max m (a + 1)) 0 !words in
  let ops = Array.make n B.Nop in
  List.iter (fun (a, w) -> ops.(a) <- B.decode_a w) !words;
  (* a mux package (C, R5: 6 ports) runs the thread's code on the ports the
     image builder allocates to its pins (Barrel_image.map_op, a bijection);
     Bisa_step treats every port alike, so the pins are taken in their
     order *)
  let pmap =
    if not Pkg.current.mux then Fun.id
    else (
      if List.length !c.pins > Pkg.current.ports then unsup "%d pins, package %s has %d ports" (List.length !c.pins) Pkg.current.name Pkg.current.ports;
      let m = List.mapi (fun i (_, k) -> (k, i)) !c.pins in
      fun k -> match List.assoc_opt k m with Some i -> i | None -> unsup "the code uses pin %d, not one of the process's" k)
  in
  let csrc x = if String.length x > 1 && x.[0] = 'p' then sp "p%d" (pmap (i (String.sub x 1 (String.length x - 1)))) else x in
  { !c with ops = Array.map (Jscompile.Barrel_image.map_op pmap) ops; pins = List.map (fun (n, k) -> (n, pmap k)) !c.pins; pmap;
    conds = List.map (fun (j, (a, b, l, m, t, s)) -> (j, (csrc a, csrc b, l, m, t, s))) !c.conds }

(* ==== paths: forks on terms, explored by re-running with a decision script ==== *)
type path = {
  mutable script : bool list;
  mutable taken : bool list;
  mutable alts : bool list list;
  mutable pc : S.t list; (* conditions: branches, the world's constraints, definitions *)
  mutable obl : (string * S.t) list; (* obligations (each must hold on the path) *)
  cnt : (string, int) Hashtbl.t;
  mutable ns : string;
}

let p = { script = []; taken = []; alts = []; pc = []; obl = []; cnt = Hashtbl.create 64; ns = "" }
let solver = lazy (S.Solver.create ~name:(match Sys.getenv_opt "JS_SMT" with Some s when s <> "" -> s | _ -> "yices") ())
let n_queries = ref 0

let slow = ref 0.
(* the answers by query (terms are hash-consed, and a path's symbols are
   named the same on every run: a run re-asks its prefix's obligations and
   forks); CC_QCACHE=0 off *)
let qcache : (int, S.Solver.answer) Hashtbl.t = Hashtbl.create 4096
let use_qcache = Sys.getenv_opt "CC_QCACHE" <> Some "0"
let n_hits = ref 0
let check q =
  match (if use_qcache then Hashtbl.find_opt qcache q.S.id else None) with
  | Some r -> incr n_hits; r
  | None ->
  incr n_queries;
  let t0 = Unix.gettimeofday () in
  let r = S.Solver.check ~model:false (Lazy.force solver) q in
  if use_qcache then Hashtbl.replace qcache q.S.id r;
  let dt = Unix.gettimeofday () -. t0 in
  slow := !slow +. dt;
  if trace > 1 && dt > 0.3 then Printf.eprintf "  slow query %.2f s (%d terms on the path)\n%!" dt (List.length p.pc);
  if trace > 2 && dt > 3. then Printf.eprintf "  SLOW %s\n%!" (let x = S.show q in String.sub x 0 (min 3000 (String.length x)));
  r

(* the path condition's part a query depends on (its cone: the
   conditions that share a variable with it, transitively). The path's
   other conditions are about other variables; when the path is feasible
   they hold apart, so the answer is the same; when not (an infeasible
   path), a sliced query may say sat where the whole says unsat: a path
   followed that has no run, an obligation's failure then checked on the
   whole condition before it refutes (run_once). Never a proof the whole
   would not give. CC_SLICE=0: the whole *)
let vmemo : (int, string list) Hashtbl.t = Hashtbl.create 4096
let rec vars_of (t : S.t) =
  match Hashtbl.find_opt vmemo t.id with
  | Some v -> v
  | None ->
      let v = match t.node with S.Var x -> [ x ] | S.Const _ -> [] | _ -> List.sort_uniq compare (List.concat_map vars_of (S.children t)) in
      Hashtbl.replace vmemo t.id v;
      v

let slicing = Sys.getenv_opt "CC_SLICE" <> Some "0"

let slice c pc =
  if not slicing then pc
  else
    let want = Hashtbl.create 16 in
    List.iter (fun x -> Hashtbl.replace want x ()) (vars_of c);
    let keep = ref [] and rest = ref pc and changed = ref true in
    while !changed do
      changed := false;
      rest :=
        List.filter
          (fun t ->
            let vs = vars_of t in
            if vs = [] || List.exists (Hashtbl.mem want) vs then (
              keep := t :: !keep;
              List.iter (fun x -> if not (Hashtbl.mem want x) then (Hashtbl.replace want x (); changed := true)) vs;
              false)
            else true)
          !rest
    done;
    !keep

let feasible c = match check (S.ands (c :: slice c p.pc)) with S.Solver.Unsat -> false | _ -> true

let cur_pc = ref 0 (* the ISA op being paired (traces) *)

let choose c =
  match S.to_bool c with
  | Some b -> b
  | None -> (
      match p.script with
      | b :: r ->
          p.script <- r;
          p.taken <- b :: p.taken;
          p.pc <- (if b then c else S.bnot c) :: p.pc;
          b
      | [] ->
          let t = feasible c and f = feasible (S.bnot c) in
          let b = match (t, f) with true, true -> if trace > 2 then Printf.eprintf "  fork [op %d] %s\n%!" !cur_pc (let x = S.show c in String.sub x 0 (min 200 (String.length x))); p.alts <- List.rev (false :: p.taken) :: p.alts; true | true, false -> true | false, true -> false | false, false -> true in
          p.taken <- b :: p.taken;
          p.pc <- (if b then c else S.bnot c) :: p.pc;
          b)

let valid c = not (feasible (S.bnot c))

(* a REFUTED's model (the solver's values of the path's symbols), for
   the witness file (CC_WIT) *)
let wit_model : (string * string) list option ref = ref None

(* a value of v on the path (a model's) *)
let model_val (v : S.t) =
  match S.to_int v with
  | Some k -> Some k
  | None -> (
      incr n_queries;
      let t0 = Unix.gettimeofday () in
      let r = S.Solver.check ~want:[ v ] (Lazy.force solver) (S.ands p.pc) in
      slow := !slow +. (Unix.gettimeofday () -. t0);
      match r with
      | S.Solver.Sat m -> S.to_int (S.eval (fun x -> List.assoc_opt x m) v)
      | _ -> None)

let assume c = match S.to_bool c with Some true -> () | _ -> p.pc <- c :: p.pc
let oblige name c = match S.to_bool c with Some true -> () | _ -> p.obl <- ((if trace > 0 then Printf.sprintf "%s [op %d]" name !cur_pc else name), c) :: p.obl

let fresh_name base =
  let k = Option.value ~default:0 (Hashtbl.find_opt p.cnt base) in
  Hashtbl.replace p.cnt base (k + 1);
  sp "%s%s#%d" p.ns base k

let fresh base w = S.var (fresh_name base) w

(* a fresh cycle at or after [from] (by less than 2^28: the world's
   assumption, events within 4.5 s of each other) *)
(* the world's delays on this path (for a witness's small model) *)
let deltas : S.t list ref = ref []
(* the path's first time: every event of a run between two cuts within
   2^29 cycles (9 s) of it. Without it a chain of events each 2^28 after
   the one before (16 resync reads) wraps the 32-bit times, and the
   orders the obligations read are wrong (a spurious REFUTED) *)
let origin : Lin.t option ref = ref None
let ftime ~(from : Lin.t) base =
  let x = Lin.v (fresh_name base) in
  let d = Lin.to_smt (Lin.sub x from) in
  assume (S.ult d (Lin.tc span));
  (match !origin with None -> origin := Some from | Some o -> assume (S.ult (Lin.to_smt (Lin.sub x o)) (Lin.tc (1 lsl 29))));
  deltas := d :: !deltas;
  x

(* a <= b, decided (forked) *)
let dle a b = match Lin.const (Lin.sub b a) with Some d -> d >= 0 | None -> choose (tle a b)
let later a b = if dle a b then b else a

(* ==== the ISA's cycles (hw/pkg/pkg.ml, barrel.ml's stages), in the
   port's frame (Port_spec's cycles, the core's): an op issued (F) at t
   writes its port command at t + Pkg.port_pipe (Port_spec's [write];
   Bisa_step's time_w, the AT's base) and is in X Pkg.w_stage - x_stage
   before (TIME's value, ADDT's base, the event sources and blocking checks
   it sees). A result is readable by an IN issued Port_spec.readable after
   its deposit. *)
let w_off = Pkg.port_pipe
let x_off = Pkg.port_pipe - (Pkg.w_stage - Pkg.x_stage)
let x_of t = Lin.addk t x_off
let w_of t = Lin.addk t w_off

(* times through Port_spec.Times (absolute, unsigned): the closed forms
   are Port_spec's; a term comes back as a Lin *)
module TS = K.Times (struct
  let signed = true
end)

let rec lin_of (t : S.t) : Lin.t =
  match t.node with
  | S.Var x -> if t.width <> 32 then unsup "a time symbol %s of %d bits" x t.width else Lin.v x
  | Const _ -> (
      match S.to_int t with
      | Some v when t.width = 32 && v >= 1 lsl 31 -> Lin.k (v - (1 lsl 32))
      | Some v -> Lin.k v
      | None -> unsup "a wide time constant")
  | Add (a, b) -> Lin.add (lin_of a) (lin_of b)
  | Sub (a, b) -> Lin.sub (lin_of a) (lin_of b)
  | Concat (z, x) when S.is_zero z -> lin_of x
  | Concat (x, z) when S.is_zero z -> Lin.scale (1 lsl z.width) (lin_of x)
  | Extract (x, _, 0) -> lin_of x
  | Shl (x, c) -> (match S.to_int c with Some k -> Lin.scale (1 lsl k) (lin_of x) | None -> unsup "a time shifted by a variable")
  | Ite (c, a, b) -> if choose c then lin_of a else lin_of b
  | _ -> unsup "a time term %s" (S.show t)

let sm = Lin.to_smt


(* ==== the product state ==== *)

(* a Config as the core made it: the coder, its port registers
   (Core_interp.coder_regs) and the timer's phases (16-bit counts) *)
type ccfg = { coder : Core.coder; cr : CI.cregs; ua : S.t; ub : S.t }

(* a core command the ISA must make (per resource, in order) *)
type ccmd =
  | Ccfg of Lin.t (* a Config (the core's now after it): the ISA's PCFGs on the port may go *)
  | Cabort of { c : Lin.t } (* an Abort of the port at the core's now c *)
  | Cclr of int (* an Abort of a cond: its entry's fired bit cleared *)
  | Citem of { f : int; wd : S.t; c : Lin.t; len : S.t; cfg : ccfg; what : string; at : S.t option (* Put At: the core's t *) }
  | Ctake of { c : Lin.t; n : int; cfg : ccfg }
  | Cpush of { v : S.t }
  | Cpop of { v : S.t }

(* an item on a port's timeline (made by the ISA's write at w) *)
type item = {
  f : int; (* tport f (flags, n - 1) *)
  tx : bool; keep : bool; rep : bool; last : bool; seg : bool;
  s : Lin.t; (* its first E_change *)
  left : Lin.t; (* it left the buffer *)
  pop : Lin.t; (* the head pop the next item leaves the buffer at *)
  fin : Lin.t option; (* the E_change after it (due); None: it repeats until the next is queued *)
}

(* a deposit: its cycle and the result's bits *)
type dep = { d : Lin.t; q : S.t }

type port = {
  pin : Core.pin;
  k : int; (* the chip port *)
  mutable regs : K.state; (* the ISA's writes: the config registers *)
  mutable ph : (S.t * Lin.t * Lin.t) option; (* phase cycles of the registers (a, b, xt) they are of *)
  mutable ccfg : ccfg option;
  mutable last : item option; (* the newest item *)
  mutable deps : dep list; (* deposits made or due, not yet taken *)
  mutable rep_next : Lin.t option; (* a repeating read word: its next repetition hunts its edge from *)
  mutable taken : S.t option; (* the result the last take got *)
  mutable idle_due : int option; (* a run-time Config's idle level (DRV's), not yet driven *)
  mutable at_due : Lin.t option; (* an AT's delay segment written: the next item's E_change (T - 1) *)
  mutable fl : Lin.t list; (* the cycles a sticky flag was set in (since the last Abort): under, over, mis, lost *)
  mutable cst : (S.t * S.t) option; (* a coded line: the coder's state (s, pl) after the newest word (Port_spec's cs, cpl); None: none kept *)
  mutable ck_ok : S.t option; (* Clock_in: the newest word starts before the clock's next edge after the word before it *)
  cq : ccmd Queue.t;
}

type chan = { ch : Core.chan; ix : int; ccq : ccmd Queue.t }

type isa = {
  mutable st : St.st;
  mutable pc : int;
  page : (int, S.t) Hashtbl.t;
  mutable base : Lin.t; (* the issue tracker's times are offsets from it *)
  mutable tr : Iss.Track.t;
  mutable ops : int; (* ops since the last command *)
  mutable tl : Lin.t option; (* T, the thread timer's target, as a time (its 16-bit register is st.tt) *)
  mutable t_rel : bool; (* T was last set by ADDT T+ (a long Within's next chunk) *)
  stamps : (S.t * Lin.t) Queue.t; (* the core's Stamps (value, its now) not yet met by the ISA's TIME *)
  mutable stl : (S.t * Lin.t) list; (* TIME values on this path and their cycles *)
  mutable unclaimed : (S.t * Lin.t) list; (* TIMEs the ISA ran ahead of the core's Stamp (oldest first) *)
}

(* The world's events as both sides see them (the convention of the
   header: what the thread reads behind the core's now is what the core
   sees there; a blocking statement and the ISA's op it waits with see
   the world at the ISA's X): an event of the world (a cond entry's
   level or fired bit, a channel's data / room) holds from a cycle, a
   fresh symbol, the same to both. A fired bit holds until its CLR (the
   core's Abort (Cond c)); a level, data and room are asked afresh at
   each now. *)
type prod = {
  cert : cert;
  pr : Core.process;
  mutable c : Lin.t; (* the core's now *)
  ports : port list;
  chans : chan list;
  isa : isa;
  fired : (int, Lin.t) Hashtbl.t; (* cond entry -> the cycle its fired bit is set from (since its last CLR) *)
  gen : (string, Lin.t) Hashtbl.t; (* a level / data / room source at a now -> the cycle it holds from *)
  frozen : (string, bool) Hashtbl.t; (* a source's level at a now, decided *)
  condq : ccmd Queue.t; (* the core's cond clears, in order *)
  pinv : (string, S.t) Hashtbl.t; (* a pin's level at a now (a fresh bit) *)
  mutable cut : bool; (* an armed On cut the core's blocking statement (the ISA's ON fired) *)
  mutable skip : bool; (* the first cut of a run from a mode is the mode itself *)
  mutable visited : string list; (* the cut points met on this run *)
}

let find_port px (pn : Core.pin) = match List.find_opt (fun pt -> pt.pin.p_id = pn.p_id) px.ports with Some x -> x | None -> unsup "pin %s has no port" pn.p_name
let port_k px k = match List.find_opt (fun pt -> pt.k = k) px.ports with Some x -> x | None -> mismatch "the ISA uses port %d, no pin of the process" k
let find_chan px (c : Core.chan) = match List.find_opt (fun x -> x.ch.c_id = c.c_id) px.chans with Some x -> x | None -> unsup "channel %s not in the certificate" c.c_name
let chan_ix px ix = match List.find_opt (fun x -> x.ix = ix) px.chans with Some x -> x | None -> mismatch "the ISA uses channel %d, not the process's" ix

(* Port_spec's closed forms on times relative to now (signed), back as Lin *)
let rel px (t : Lin.t) = sm (Lin.sub t px.c)
let unrel px (t : S.t) = Lin.add (lin_of t) px.c

(* ==== the ports (Port_spec) ==== *)

let isa_params = PSp.default (* the chip's port: 12-bit timer, tick 8 *)
let core_params = { PSp.default with w = 16; tk = 0 } (* the interpreter's (core.ml's) *)

(* the phases of the ISA's registers, in cycles (fresh 32-bit symbols
   defined by Port_spec.phase) *)
let phases pt =
  let key = S.concat_list [ pt.regs.a; pt.regs.b; pt.regs.xt ] in
  match pt.ph with
  | Some (k, a, b) when k == key || S.to_int (S.eq k key) = Some 1 -> (a, b)
  | _ ->
      let def nm r =
        let v = fresh (sp "ph%s.%s" nm pt.pin.p_name) 32 in
        assume (S.eq v (S.zext (K.phase ~w:isa_params.w ~tick:isa_params.tk ~tsel:pt.regs.xt r) 32));
        (match v.node with S.Var x -> Lin.v x | _ -> assert false)
      in
      let a = def "a" pt.regs.a and b = def "b" pt.regs.b in
      pt.ph <- Some (key, a, b);
      (a, b)

let bt_of pt = let a, b = phases pt in lin_of (K.bit_time ~a:(sm a) ~b:(sm b))

(* the world's clocks (Registry's min_period: a clock pin's shortest
   period, the schedule check's assumption): selected edges at least that
   far apart (2 with none given: a level change between) *)
let min_period : (string * int) list ref = ref []
let ck_of pt = match pt.ccfg with Some { coder = { timing = Clock_in { clock; _ }; _ }; _ } -> Some (max 2 (Option.value ~default:2 (List.assoc_opt clock.p_name !min_period))) | _ -> None
let mode_bit (cr : CI.cregs) k = cr.mode land (1 lsl k) <> 0

(* the cycle from which the port takes the next item; the cycle it is idle
   from (None: a repeating word never ends) *)
let ready px pt = match pt.last with Some i -> Some (unrel px (TS.ready ~left:(rel px i.left))) | None -> None
let idle_from pt = match pt.last with Some { fin = Some f; _ } -> Some (Lin.addk f 1) | Some { fin = None; _ } -> None | None -> None

(* a read word's repetition hunting from [from]: its last read (an edge
   at or after [from] when the port starts on an edge) *)
let repetition ?(hunt = 0) px pt ~(from : Lin.t) ~cells =
  let ccf = match pt.ccfg with Some c -> c | None -> unsup "a read before Config" in
  let cr = ccf.cr in
  if mode_bit cr Tp.m_stamp then unsup "a read on port %s's timing (stamp)" pt.pin.p_name;
  match ck_of pt with
  | Some p ->
      (* a repetition on a clock we read: its reads at the next sample
         edges, each at least the clock's min period after the one before
         (the word before's last read is [from] - 1) *)
      if hunt > 0 then unsup "a hunt on %s's clock (Clock_in)" pt.pin.p_name;
      let e1 = ftime ~from:(later from (Lin.addk from (p - 1))) "ck" in
      let rec reads e j = if j = cells then e else reads (ftime ~from:(Lin.addk e p) "ck") (j + 1) in
      (from, reads e1 1)
  | None ->
  let s = if mode_bit cr Tp.m_es then ftime ~from "edge" else from in
  let a, _ = phases pt in
  let bt = bt_of pt in
  if mode_bit cr Tp.m_rsy then (
    (* rsy (Port_spec: an edge in a bit's change phase is its change, an
       edge in its read phase restarts the read's a): each read at least
       a + 1 after the read before (an edge right after it), a after the
       start; later as the world's edges choose, no bound. A hunt's match
       is one of them at or after its n-th *)
    let next r = ftime ~from:(Lin.add (Lin.addk r 1) a) "rd" in
    let r0 = ftime ~from:(Lin.add s a) "rd" in
    let rec chain r j = if j = 0 then r else chain (next r) (j - 1) in
    let m = if hunt > 0 then chain r0 (hunt - 1) else r0 in
    (s, chain m (if hunt > 0 then cells else cells - 1)))
  else
  if hunt > 0 then (
    (* hs (Port_spec: a read word from idle, or after a segment, hunts:
       its reads are not the word's until the last n match its pattern):
       the match at a read the world chooses, at or after the n-th of the
       grid (any cycle there: a superset of the grid's), the word's cells
       on the grid after it *)
    let np = hunt in
    let m = ftime ~from:(unrel px (TS.read_j ~start:(rel px s) ~a:(sm a) ~bt:(sm bt) (np - 1))) "match" in
    (s, Lin.add m (Lin.scale cells bt)))
  else (
    (s, unrel px (TS.read_j ~start:(rel px s) ~a:(sm a) ~bt:(sm bt) (cells - 1))))

(* a coded line (x15 on): a word's cells from Port_spec's rules, the
   step Linecoder.Step over Smt_comb (the one step; the code's rows as
   the core's port has them, Core_interp.port_params): per cell the row
   of the state, a TX cell takes the head bit (bit gk of the word) or
   not, an RX cell reads the world's level (a fresh bit); a TX word ends
   when its bits are taken and the next row stops (needs a bit, raw, or
   an end row when last), an RX word at the take of its n-th bit. The
   state is fresh (the code's base, the line's idle level before inv) at
   a word from idle or after a segment, else the word before's. The cell
   count is a path per value (as a word's run-time n); its state after
   is the port's [cst]. *)
module LS = Linecoder.Step (Jsverif.Smt_comb)

let coded pt = match pt.ccfg with Some { coder; _ } when not (CI.is_nrz coder.code) -> Some coder.code | _ -> None

let coded_cells ~name (code : Linecoder.t) ~tx ~raw ~last ~n ~(wd : S.t) ~(st0 : S.t * S.t) =
  let sb = Linecoder.sb_of code in
  let rw = Linecoder.row_w ~sb in
  let rows = List.init (1 lsl sb) (fun s -> if s < Linecoder.states code then S.const_bits (Hardcaml.Bits.to_bstr (Linecoder.row_bits code s)) else S.zero rw) in
  let row cs = SC.mux cs rows in
  let b1 x = S.of_int ~width:1 (Bool.to_int x) in
  let din = b1 code.din and dout = b1 code.dout and inv = b1 code.inv and base = S.of_int ~width:sb code.base in
  let hi = try snd (Linecoder.cells_per_bit code) with _ -> 4 in
  let cmax = (n * max 1 hi) + Linecoder.states code + 2 in
  let lb = 4 in
  let nm1 = S.of_int ~width:lb (n - 1) in
  let bits = List.init 16 (fun i -> S.extract wd i i) in
  let ended = ref S.fls in
  let ends = ref [] in
  let rec go j (cs, pl, gk, full) =
    if j < cmax then (
      let d = SC.mux gk bits in
      let c = if tx then S.zero 1 else fresh ("cell." ^ name) 1 in
      let o = LS.step ~sb ~row:(row cs) ~tx:(b1 tx) ~bypass:(b1 raw) ~d ~c ~pl ~din ~dout ~inv ~base in
      let btake = o.take in
      let at_n = S.eq gk nm1 in
      let full_after, lastr = K.word_last ~con:(b1 true) ~txs:(b1 tx) ~raw:(b1 raw) ~last:(b1 last) ~nflags:(LS.flags ~sb (row o.nxt)) ~btake ~at_n ~full in
      let lastr = S.eq lastr (b1 true) in
      let now_end = S.band lastr (S.bnot !ended) in
      ends := (j + 1, now_end, (o.nxt, o.pl_n)) :: !ends;
      ended := S.bor !ended lastr;
      let gk' = K.gk_next ~bit_in:btake ~at_n gk in
      go (j + 1) (o.nxt, o.pl_n, gk', full_after))
  in
  go 0 (fst st0, snd st0, S.zero lb, S.zero 1);
  let rec pick = function
    | [] -> unsup "a coded word on %s with no end within %d cells" name cmax
    | (k, e, st) :: r -> if choose e then (k, st) else pick r
  in
  pick (List.rev !ends)

(* the coder's state a word starts in: fresh, or the word before's *)
let coded_st0 pt (code : Linecoder.t) ~(fresh_line : bool) =
  let sb = Linecoder.sb_of code in
  match (fresh_line, pt.cst) with
  | false, Some st -> st
  | false, None -> unsup "a coded word on %s continuing a word whose coder state is not kept" pt.pin.p_name
  | true, _ ->
      if S.to_int (S.extract pt.regs.mode Tp.m_ifol Tp.m_ifol) <> Some 0 then unsup "a coded word on %s from an idle that follows" pt.pin.p_name;
      let lvl = match pt.last with Some { seg = true; keep; _ } -> S.of_int ~width:1 (Bool.to_int keep) | _ -> S.extract pt.regs.mode Tp.m_idle_lvl Tp.m_idle_lvl in
      K.coder_fresh ~sb ~xcd:pt.regs.xcd ~glvl:lvl

let cells_of pt n = match pt.ccfg with Some { coder; _ } when CI.is_nrz coder.code -> n | _ -> unsup "a coded line (cells a bit) on %s" pt.pin.p_name

(* the deposit the next take gets: made by a repeating word as needed *)
let next_dep px pt ~n =
  match pt.deps with
  | d :: _ -> Some d
  | [] -> (
      match pt.rep_next with
      | None -> None
      | Some from ->
          let cells =
            match coded pt with
            | None -> cells_of pt n
            | Some code ->
                let k, st = coded_cells ~name:pt.pin.p_name code ~tx:false ~raw:false ~last:false ~n ~wd:(S.zero 16) ~st0:(coded_st0 pt code ~fresh_line:false) in
                pt.cst <- Some st;
                k
          in
          let _, lr = repetition px pt ~from ~cells in
          let d = { d = unrel px (TS.deposit ~last_read:(rel px lr)); q = fresh ("q." ^ pt.pin.p_name) 16 } in
          pt.deps <- [ d ];
          pt.rep_next <- Some (unrel px (TS.hunt_from ~last_read:(rel px lr)));
          Some d)

(* the newest item's underrun: at its end, unless the next comes in
   time (Port_spec: idle, not last, not co) *)
let under_from pt =
  let co = match pt.ccfg with Some { coder = { timing = Clock_out _; _ }; _ } -> true | _ -> false in
  match pt.last with Some { fin = Some f; last = false; _ } when not co -> Some f | _ -> None

(* a port's flags matter where the image reads its event (a WAIT's, an
   ON's or an EVT's source; no cond entry has one): else none are kept *)
let flag_obs px pt =
  let e = B.src_port pt.k 2 in
  Array.exists (function B.Wait { src0; src1; _ } -> src0 = e || src1 = e | B.On { src; _ } | B.Evt { src; _ } -> src = e | _ -> false) px.cert.ops

(* the cycles a flag of the port is set in: the ones made, the newest
   item's underrun to come, a deposit over a held result *)
let flag_times pt =
  if pt.rep_next <> None && pt.deps <> [] then unsup "a flag of %s while a repeating word holds a result (its next deposit's over)" pt.pin.p_name;
  pt.fl @ Option.to_list (under_from pt) @ (match pt.deps with _ :: d :: _ -> [ d.d ] | _ -> [])

(* the ISA writes an item in cycle w (the port takes it: w >= ready) *)
let write_item ?(wd = S.zero 16) px pt ~(w : Lin.t) ~f ~(len : S.t) =
  let fl k = f land (1 lsl k) <> 0 in
  pt.ck_ok <- None;
  let n = (f land 15) + 1 in
  let tx = fl Tp.f_tx and keep = fl Tp.f_keep and rep = fl Tp.f_rep and last = fl Tp.f_last and seg = fl Tp.f_seg in
  let prev = pt.last in
  let s =
    match prev with
    | None -> unrel px (TS.start_idle ~write:(rel px w))
    | Some { fin = Some due; _ } -> unrel px (TS.start ~due:(rel px due) ~write:(rel px w))
    | Some { fin = None; _ } -> unsup "an item queued behind a repeating word on %s" pt.pin.p_name
  in
  let left = match prev with Some i -> unrel px (TS.left ~write:(rel px w) ~pop:(rel px i.pop)) | None -> Lin.addk w 1 in
  let it =
    if seg then
      let l = fresh ("len." ^ pt.pin.p_name) 32 in
      assume (S.eq l (S.zext len 32));
      let l = match l.node with S.Var x -> Lin.v x | _ -> assert false in
      pt.cst <- None;
      { f; tx; keep; rep; last; seg; s; left; pop = s; fin = Some (Lin.add s l) }
    else
      (* hs: a read word from idle or after a segment hunts its pattern
         (n cells), then reads its n bits (Port_spec's gstart) *)
      let from_idle () = match prev with None -> true | Some { seg = true; _ } -> true | Some { fin = Some due; _ } -> not (choose (teq s due)) | Some { fin = None; _ } -> false in
      let hunting = keep && (not tx) && (match pt.ccfg with Some { cr; _ } -> mode_bit cr Tp.m_hs | None -> false) && from_idle () in
      let cells =
        match coded pt with
        | None -> cells_of pt n
        | Some code when hunting ->
            (* while hunting the state stays the base, pl follows the line *)
            let sb = Linecoder.sb_of code in
            let base, _ = K.coder_fresh ~sb ~xcd:pt.regs.xcd ~glvl:(S.zero 1) in
            let k, st = coded_cells ~name:pt.pin.p_name code ~tx:false ~raw:(fl Tp.f_raw) ~last ~n ~wd ~st0:(base, fresh ("pl." ^ pt.pin.p_name) 1) in
            pt.cst <- Some st;
            k
        | Some code ->
            if ck_of pt <> None then unsup "a coded word on %s's clock (Clock_in)" pt.pin.p_name;
            (* fresh: from idle (the port idle at its start: none before, or
               it ended before this one starts) or after a segment *)
            let fresh_line = match prev with None -> true | Some { seg = true; _ } -> true | Some { fin = Some due; _ } -> not (choose (teq s due)) | Some { fin = None; _ } -> false in
            let st0 = coded_st0 pt code ~fresh_line in
            let k, st = coded_cells ~name:pt.pin.p_name code ~tx:(tx || fl Tp.f_mon) ~raw:(fl Tp.f_raw) ~last ~n ~wd ~st0 in
            pt.cst <- Some st;
            k
      in
      if coded pt <> None && fl Tp.f_mon && not tx then unsup "a shadow word on a coded line %s" pt.pin.p_name;
      let s, lastr =
        if ck_of pt <> None then (
          (* Clock_in: the word's reads at the clock's selected edges (the
             world's), the first after its start (Port_spec: perd in ph_rw
             at ed); behind a word on the same clock, the clock's next edge
             after that word's last read if this one starts before it *)
          let p = Option.get (ck_of pt) in
          if tx then (
            (* a driven word on a clock we read (Port_spec, ck: a bit's
               change, then its read at the next sample edge (ph_rw); the
               next bit's change at the next other edge, a later when a is
               not 0 (cw_load), at that edge when a = 0; a word behind a
               word starts at that other edge after its last read if it
               is eligible there (start_idle at or before), else the port
               idles there and the word starts from idle). The world's
               edges: a sample edge at least the clock's min period after
               the one before, an other edge strictly between *)
            if rep then unsup "a repeating driven word on %s's clock (Clock_in)" pt.pin.p_name;
            let hz = choose (S.eq (S.extract pt.regs.a (isa_params.w - 1) 0) (S.zero isa_params.w)) in
            let a, _ = phases pt in
            let hold o = if hz then o else Lin.add o a in
            let si = unrel px (TS.start_idle ~write:(rel px w)) in
            let s, last_e =
              match prev with
              | Some { pop; seg = false; fin = Some _; _ } ->
                  let oc = hold (ftime ~from:(Lin.addk pop 1) "cko") in
                  let ok = tle si oc in
                  pt.ck_ok <- Some ok;
                  ((if choose ok then oc else si), Some pop)
              | _ -> (s, None)
            in
            let e0 = ftime ~from:(match last_e with Some e -> later (Lin.addk s 1) (Lin.addk e p) | None -> Lin.addk s 1) "ck" in
            let rec reads e j = if j = cells then e else (let ch = hold (ftime ~from:(Lin.addk e 1) "cko") in reads (ftime ~from:(later (Lin.addk ch 1) (Lin.addk e p)) "ck") (j + 1)) in
            (s, reads e0 1))
          else (
          (* a read word (kept or not, repeating or not): its reads at the
             clock's sample edges *)
          let e1 =
            match prev with
            | Some { pop; seg = false; tx = false; fin = Some _; _ } ->
                let en = ftime ~from:(Lin.addk pop p) "ck" in
                pt.ck_ok <- Some (tlt s en);
                if choose (tlt s en) then en else ftime ~from:(later (Lin.addk s 1) (Lin.addk en p)) "ck"
            | _ -> ftime ~from:(Lin.addk s 1) "ck"
          in
          let rec reads e j = if j = cells then e else reads (ftime ~from:(Lin.addk e p) "ck") (j + 1) in
          (s, reads e1 1)))
        else if keep && not tx then repetition ~hunt:(if hunting then n else 0) px pt ~from:s ~cells
        else
          (* a driven word, or one that neither drives nor reads (clocks
             only), on its own grid (read back too when keep: its bits are
             the result); mon / arb read back on the same grid *)
          let a, _ = phases pt in
          (s, unrel px (TS.read_j ~start:(rel px s) ~a:(sm a) ~bt:(sm (bt_of pt)) (cells - 1)))
      in
      if rep && not (keep && not tx) then unsup "a repeating word that is not a plain read";
      (* mon / arb: the world's levels at the reads (Port_spec.mis / lost):
         a mismatch, or a loss, at a read in [s, lastr] or none (a cycle
         2^29 on: never on the path) *)
      let world_flag () =
        let fm = Lin.v (fresh_name ("mis." ^ pt.pin.p_name)) in
        let d = sm (Lin.sub fm s) in
        assume (S.bor (S.ule d (sm (Lin.sub lastr s))) (S.eq d (Lin.tc (1 lsl 29))));
        (fm, S.ule d (sm (Lin.sub lastr s)))
      in
      if fl Tp.f_mon && tx && flag_obs px pt then pt.fl <- fst (world_flag ()) :: pt.fl;
      (* arb lost (a 1 driven read as 0): the word goes on as a repeating
         read, kept; an item queued behind it is dropped (Port_spec's
         after_loss) *)
      let lost =
        if fl Tp.f_arb && tx then (
          let fm, b = world_flag () in
          if choose b then ((if flag_obs px pt then pt.fl <- fm :: pt.fl); true) else false)
        else false
      in
      let rep = rep || lost in
      let _, b = phases pt in
      let fin = if rep then None else if ck_of pt <> None then Some lastr else Some (unrel px (TS.next_change ~read:(rel px lastr) ~b:(sm b))) in
      if keep then (
        pt.deps <- pt.deps @ [ { d = unrel px (TS.deposit ~last_read:(rel px lastr)); q = fresh ("q." ^ pt.pin.p_name) 16 } ];
        if rep then pt.rep_next <- Some (unrel px (TS.hunt_from ~last_read:(rel px lastr))));
      { f; tx = tx && not lost; keep; rep; last = last && not lost; seg; s; left; pop = lastr; fin }
  in
  (* under: the item before (not last, not on a clock we drive) ended
     with nothing eligible (this one later than its end) *)
  (match (prev, under_from pt) with
   | Some { fin = Some due; _ }, Some _ when flag_obs px pt && not (choose (teq it.s due)) -> pt.fl <- due :: pt.fl
   | _ -> ());
  pt.last <- Some it;
  (it, prev)

(* the core's window for an item it put at c, on the timeline the ISA's
   write made (Core.Window): from idle, on the pad at or after c +
   start_lat (its first E_change at or after c + start_lat - 1);
   queued behind an item that has not ended at c, at that item's end *)
let item_window ?ck_ok ~what ~(c : Lin.t) ~(it : item) ~(prev : item option) ~(coder : Core.coder) () =
  let lo, _ = Core.Window.start ~now:0 in
  oblige (sp "%s: starts at or after now + %d (Window.start)" what lo) (tle (Lin.addk c (lo - 1)) it.s);
  match prev with
  | Some { fin = Some due; last = false; _ } when (match coder.timing with Clock_in _ -> true | _ -> false) -> (
      (* a word on a clock we read, queued behind a word: it reads the
         clock's next edge after that word's last when the core's does *)
      match ck_ok with
      | Some ok -> oblige (sp "%s: reads the clock's next edge (queued)" what) (S.implies (tlt (Lin.addk c accept) due) ok)
      | None -> oblige (sp "%s: continues the item before (queued)" what) (S.implies (tlt (Lin.addk c accept) due) (teq it.s due)))
  | Some { fin = Some due; last = false; _ } -> (
      (* a clock we drive pauses (the schedule check's rule: any item
         behind on a Clock_out line, queued in time by the core or not):
         the item in Window.paused from the later of the end and the
         core's own start; on another line a queued item continues *)
      match coder.timing with
      | Clock_out { stretch = Some m; _ } ->
          let from = later due (Lin.addk c (lo - 1)) in
          let _, hi = Core.Window.paused ~fin:0 ~stretch:(Some m) in
          oblige (sp "%s: a pause within the stretch %d (Window.paused)" what m) (tle it.s (Lin.addk from hi))
      | Clock_out { stretch = None; _ } -> ()
      | _ -> oblige (sp "%s: continues the item before (queued)" what) (S.implies (tlt (Lin.addk c accept) due) (teq it.s due)))
  | _ -> ()

(* the core's configuration against the ISA's registers, at an item:
   the mode (but the net selects: the interpreter's wiring), the
   extended registers, the phases in cycles (Port_spec.phase at the
   core's 16-bit counts and at the chip's 12-bit counts and tick) *)
let nets_mask = lnot ((1 lsl Tp.m_nsel) lor (3 lsl 6))

let cfg_ok pt (cf : ccfg) =
  let r = pt.regs in
  let k w v = S.of_int ~width:w v in
  let ua, ub = phases pt in
  let core_ph v = S.zext (K.phase ~w:16 ~tick:0 v) 32 in
  let ph_same (reg : S.t) (isa_ph : Lin.t) (cv : S.t) =
    let z0 = S.eq (S.extract reg (isa_params.w - 1) 0) (S.zero isa_params.w) and z1 = S.eq cv (S.zero 16) in
    S.band (S.eq z0 z1) (S.bor z1 (S.eq (sm isa_ph) (core_ph cv)))
  in
  let ph = match cf.coder.timing with Clock_in _ -> ph_same | _ -> fun _ isa_ph cv -> S.eq (sm isa_ph) (core_ph cv) in
  S.ands
    [ S.eq (S.band r.mode (k 16 (nets_mask land 0xFFFF))) (k 16 (cf.cr.mode land nets_mask land 0xFFFF));
      (* a lanes word reads the pin and its lanes, never the read net
         (Port_spec's acc_sh): xr is no observable there *)
      (if mode_bit cf.cr Tp.m_lanes then S.tru else S.eq (S.extract r.xr 0 0) (k 1 (cf.cr.xr land 1)));
      S.eq r.xc (k 4 cf.cr.xc);
      S.eq (S.extract r.xu 0 0) (k 1 (cf.cr.xu land 1));
      S.eq r.xcd (k 11 cf.cr.xcd);
      (* the same cycles; on a Clock_in a zero count is special
         (Port_spec: the change at the other edge when a = 0): zero for
         zero there, else the same cycles *)
      ph r.a ua cf.ua;
      ph r.b ub cf.ub ]

(* ==== the ISA side ==== *)

let issue px (op : B.op) = Lin.addk px.isa.base (Iss.Track.issue px.isa.tr (B.issue_facts op))

(* the op issued at t0 goes when it can, at cycle r or after: the
   barrel's rule for a blocked op (Issue_rule.Go: its first slot at or
   after r, the thread's grid) on a fresh cycle *)
module Go = Iss.Go (struct
  type t = Lin.t
  type b = S.t

  let le = tle
  let lt = tlt
  let add = Lin.addk
  let low_zero a b k = S.eq (S.extract (sm (Lin.sub a b)) (k - 1) 0) (S.zero k)
end)

let go_at px (op : B.op) (t0 : Lin.t) (r : Lin.t) =
  if dle r t0 then t0
  else
    let g = px.isa.tr.g in
    let tn = Lin.v (fresh_name "T") in
    List.iter assume (Go.slot ~g ~t0 ~r tn);
    px.isa.base <- tn;
    px.isa.tr <- { Iss.Track.g; base = 0; last = [ (0, B.issue_facts op) ] };
    tn

let low16 t = S.extract (sm t) 15 0
let k0 w = S.zero w

(* the world as Bisa_step's env sees it in X: the op's own blocking is
   decided here (the op goes when it can), so every source reads ready *)
let env_x px ~(x : Lin.t) ~q ~treached ~data ~room : St.env_x =
  let np = St.nports in
  { time = low16 x; treached;
    txr = S.ones np; rxv = S.ones np; busy = S.zero np;
    pflags = List.init np (fun _ -> k0 5);
    q = List.init np (fun _ -> q);
    pin_low = S.zero np; data; room; level = S.zero 8; fired = S.zero 8;
    c_q = k0 16; t_ok = S.tru; t_addr = k0 10; page = k0 6;
    polys = List.init 4 (fun i -> match List.nth_opt px.cert.polys i with Some (w, q) -> S.of_int ~width:32 ((q lsl (32 - w)) land 0xFFFFFFFF) | None -> k0 32) }

let page_word px off = match Hashtbl.find_opt px.isa.page off with Some v -> v | None -> let v = fresh (sp "pg%d" off) 16 in Hashtbl.replace px.isa.page off v; v

(* one op at issue cycle t: Bisa_step's X and W *)
(* the env with one source's level set *)
let set_bit (v : S.t) i (b : S.t) = let w = v.width in S.concat_list (List.init w (fun j -> let k = w - 1 - j in if k = i then b else S.extract v k k))

let with_src (e : St.env_x) src (b : S.t) : St.env_x =
  match B.decode_src src with
  | S_txr p -> { e with txr = set_bit e.txr p b }
  | S_rxv p -> { e with rxv = set_bit e.rxv p b }
  | S_data c -> { e with data = set_bit e.data c b }
  | S_room c -> { e with room = set_bit e.room c b }
  | S_level k -> { e with level = set_bit e.level k b }
  | S_fired k -> { e with fired = set_bit e.fired k b }
  | S_t -> { e with treached = b }
  | S_event p -> { e with pflags = List.mapi (fun i f -> if i = p then S.ite b (S.of_int ~width:5 1) (S.zero 5) else f) e.pflags }
  | S_always | S_never | S_free -> e

let exec px (op : B.op) ~(t : Lin.t) ?(q = k0 16) ?(pop_word = k0 16) ?(treached = S.fls) ?(data = S.ones 8) ?(room = S.ones 8) ?(srcv = []) ?(pins_low = []) () =
  let isa = px.isa in
  let word = S.of_int ~width:32 (B.encode_a op) in
  let e = env_x px ~x:(x_of t) ~q ~treached ~data ~room in
  let e = List.fold_left (fun e (src, v) -> with_src e src v) e srcv in
  let e = List.fold_left (fun (e : St.env_x) (p, v) -> { e with pin_low = set_bit e.pin_low p v }) e pins_low in
  let x = St.exec ~st:isa.st ~word ~addr:(S.of_int ~width:12 isa.pc) ~e in
  if S.to_bool x.blocked <> Some false && not (valid (S.bnot x.blocked)) then unsup "op %d (%s) blocks on what the validator gave it" isa.pc (B.show op);
  (* LDX: a constant table's word (the region the image loads), or a
     page table's (page-relative: one path per index) *)
  let page_ix (a : S.t) =
    let rec pick n = if n > 1024 then unsup "LDX / STX: an index with no value" else match model_val a with Some k when choose (S.eq a (S.of_int ~width:a.width k)) -> k | _ -> pick (n + 1) in
    pick 0
  in
  let rel = Jscompile.Barrel_layout.page_rel in
  let mem_dout =
    match op with
    | B.Ld { off; _ } -> page_word px off
    | B.Pop _ -> pop_word
    | B.Ldx { ra; off; _ } when off >= rel -> page_word px (page_ix (S.extract (S.add (List.nth isa.st.regs ra) (S.of_int ~width:16 (off - rel))) 9 0))
    | B.Ldx _ ->
        let a = x.mem_addr in
        (* named: a chain of lookups (sent's CRC: each index the word
           before) stays one term per lookup, not the tables nested *)
        let m = fresh "ldx" 16 in
        assume (S.eq m (Hashtbl.fold (fun ad w acc -> S.ite (S.eq a (S.of_int ~width:a.width ad)) (S.of_int ~width:16 w) acc) px.cert.tdata (fresh "mem" 16)));
        m
    | _ -> k0 16
  in
  let w = St.finish ~st0:isa.st x { time_w = low16 (w_of t); txr_w = S.ones St.nports; lvl_w = S.zero St.nports; drv_w = S.zero St.nports; busy_w = S.zero St.nports; mem_dout } in
  (match op with
   | B.St { off; _ } -> Hashtbl.replace isa.page off x.mem_din
   | B.Stx { ra; off; _ } when off >= rel -> Hashtbl.replace isa.page (page_ix (S.extract (S.add (List.nth isa.st.regs ra) (S.of_int ~width:16 (off - rel))) 9 0)) x.mem_din
   | B.Stx _ -> unsup "STX outside the page"
   | _ -> ());
  isa.st <- w.st_f;
  let rec pcs (v : S.t) = match S.to_int v with Some a -> a | None -> (match S.ite_parts v with Some (c, a, b) -> if choose c then pcs a else pcs b | None -> unsup "a computed jump at %d" isa.pc) in
  isa.pc <- pcs w.pc_f;
  isa.ops <- isa.ops + 1;
  if isa.ops > 5000 then unsup "the ISA runs 5000 ops with no command";
  (x, w)

(* ==== the world's events (the convention: [prod]) and the ISA's ON ==== *)

let src_of_event px (e : Core.event) =
  let ent (c : Core.cond) = match List.assoc_opt c.k px.cert.cents with Some j -> j | None -> unsup "cond %d has no entry in the certificate" c.k in
  match e with
  | Fired c -> B.src_fired (ent c)
  | Level c -> B.src_level (ent c)
  | Taken p -> B.src_port (find_port px p).k 0
  | Result p -> B.src_port (find_port px p).k 1
  | Flag p -> B.src_port (find_port px p).k 2
  | Data ch -> B.src_chan (find_chan px ch).ix 0
  | Room ch -> B.src_chan (find_chan px ch).ix 1

let at_now px key = sp "%s@%s" key (Lin.show px.c)

(* the cycle from which the ISA's X sees the source high (None: never on
   this timeline): the world's (a fresh cycle at or after now, kept as
   [prod] says), or the port's timeline (Port_spec: txr from the cycle
   the port takes its next item, rxv as an IN reads it) *)
let ev_te px src : Lin.t option =
  let world tbl key base = match Hashtbl.find_opt tbl key with Some t -> Some t | None -> let t = ftime ~from:px.c base in Hashtbl.replace tbl key t; Some t in
  match B.decode_src src with
  | S_fired j -> world px.fired j "fired"
  | S_level _ | S_data _ | S_room _ -> world px.gen (at_now px (string_of_int src)) "ev"
  | S_txr p -> let pt = port_k px p in Some (match ready px pt with Some r -> r | None -> px.c)
  | S_rxv p -> (
      let pt = port_k px p in
      match pt.deps with
      | d :: _ -> Some (Lin.addk (unrel px (TS.readable ~deposit:(rel px d.d))) x_off)
      | [] -> if pt.rep_next <> None then unsup "a result event on a repeating word (port %s)" pt.pin.p_name else None)
  | S_event p -> (
      (* a sticky flag: from the first cycle one is set, read as a result
         is (Port_spec: gfl and gres are registers of one step) *)
      match flag_times (port_k px p) with
      | [] -> None
      | f :: r -> let f = List.fold_left (fun a b -> if dle a b then a else b) f r in Some (Lin.addk (unrel px (TS.readable ~deposit:(rel px f))) x_off))
  | S_t | S_always | S_never | S_free -> unsup "an event source %d" src

let is_world src = match B.decode_src src with S_fired _ | S_level _ | S_data _ | S_room _ -> true | _ -> false

(* a source's level at the core's now: a world source decided once at a
   now (what the thread reads behind it too); a port's from its timeline
   (the core's: rxv from valid_from) *)
let core_level px src =
  if is_world src then (
    let key = at_now px ("lv" ^ string_of_int src) in
    match Hashtbl.find_opt px.frozen key with
    | Some b -> S.of_bool b
    | None ->
        let b = choose (tle (Option.get (ev_te px src)) px.c) in
        Hashtbl.replace px.frozen key b;
        S.of_bool b)
  else
    match B.decode_src src with
    | S_txr p -> (let pt = port_k px p in match ready px pt with Some r -> tle r px.c | None -> S.tru)
    | S_rxv p -> (let pt = port_k px p in match pt.deps with d :: _ -> tle (unrel px (TS.valid_from ~deposit:(rel px d.d))) px.c | [] -> S.fls)
    | S_event p -> List.fold_left (fun a f -> S.bor a (tle (unrel px (TS.valid_from ~deposit:(rel px f))) px.c)) S.fls (flag_times (port_k px p))
    | _ -> unsup "an event source %d" src

(* ... as the ISA's op in X at x reads it *)
let isa_level px src ~(x : Lin.t) = if is_world src then core_level px src else match ev_te px src with Some te -> tle te x | None -> S.fls

(* a pin's synchronised level: the world's at a now (a fresh bit) *)
let pin_val px k =
  let key = at_now px (sp "pin%d" k) in
  match Hashtbl.find_opt px.pinv key with Some v -> v | None -> let v = fresh (sp "pin%d" k) 1 in Hashtbl.replace px.pinv key v; v

(* the ISA's armed ON entries: (k, src, vec) *)
let armed_on px =
  List.concat
    (List.mapi
       (fun k (o : St.on) ->
         match S.to_bool o.armed with
         | Some false -> []
         | Some true -> (match (S.to_int o.src, S.to_int o.vec) with Some s, Some v -> [ (k, s, v) ] | _ -> unsup "an ON entry with a run-time source or vector")
         | None -> unsup "an ON entry armed on some paths")
       px.isa.st.on)

(* ON k fires: the thread jumps to its vector at that issue, the entry disarms *)
let fire px k vec =
  let isa = px.isa in
  isa.st <- { isa.st with on = List.mapi (fun i (o : St.on) -> if i = k then { o with armed = S.fls } else o) isa.st.on };
  isa.pc <- vec;
  isa.ops <- 0

(* at an issue behind the core's now (the world as the core sees it there):
   the lowest armed entry whose source holds fires *)
let fire_frozen px =
  match armed_on px with
  | [] -> false
  | ons -> (
      match List.find_opt (fun (_, src, _) -> S.to_bool (core_level px src) = Some true) ons with
      | Some (k, _, vec) -> ignore (issue px (B.Jmp { target = vec })); fire px k vec; true
      | None -> false)

(* the race of the armed entries with an op blocked from its issue t0 that
   goes at t: an entry fires at its first slot whose X sees its source, if
   that is no later than t (the fire is first at an issue) and the core's
   statement has not ended before its event ([bound]: the core's end, as
   it sees the world); the earliest fires, the lowest entry at one slot.
   true: the op is cut (the ISA jumped, the core's statement is cut off).
   Not cut: the core's now is its statement's end ([advance]) for what
   the ISA runs behind it *)
let race ?(advance = true) px ~(t0 : Lin.t) ~(t : Lin.t) ~(bound : Lin.t) =
  let adv () = if advance then px.c <- later px.c bound in
  match armed_on px with
  | [] -> adv (); false
  | ons -> (
      let g = px.isa.tr.g in
      let win = ref None in
      List.iter
        (fun (k, src, vec) ->
          match ev_te px src with
          | None -> ()
          | Some te ->
              if choose (S.band (tle te (x_of t)) (tle te bound)) then (
                let ts =
                  if dle te (x_of t0) then t0
                  else
                    let tn = Lin.v (fresh_name "Tf") in
                    List.iter assume (Go.slot ~g ~t0 ~r:(Lin.addk te (- x_off)) tn);
                    tn
                in
                match !win with None -> win := Some (k, vec, ts) | Some (_, _, tw) -> if choose (tlt ts tw) then win := Some (k, vec, ts)))
        ons;
      match !win with
      | None -> adv (); false
      | Some (k, vec, ts) ->
          px.isa.base <- ts;
          px.isa.tr <- { Iss.Track.g; base = 0; last = [ (0, B.issue_facts (B.Jmp { target = vec })) ] };
          fire px k vec;
          px.c <- later px.c (x_of ts);
          px.cut <- true;
          true)

(* ==== the lockstep: the ISA runs until it needs a command the core has not made ==== *)

exception Cut of string

let port_of_op (op : B.op) = match op with B.Out { p; _ } | B.In { p; _ } | B.Pstat { p; _ } | B.Pabort { p } | B.At { p } | B.Drv { p; _ } -> Some p | _ -> None

(* the ISA consumes the core's commands; stops at an op that needs one not
   yet made (or WAIT, DONE, FAIL) *)
let rec drain px =
  let isa = px.isa in
  if isa.pc < 0 || isa.pc >= Array.length px.cert.ops then mismatch "the ISA runs off its program (pc %d)" isa.pc;
  let op = px.cert.ops.(isa.pc) in
  cur_pc := isa.pc;
  if trace > 3 then Printf.eprintf "  isa %d %s\n%!" isa.pc (B.show op);
  let go () = drain px in
  if fire_frozen px then go () else
  match op with
  | B.Done | B.Fail _ | B.Wait _ -> ()
  | B.Addt { b; base } ->
      let t = issue px op in
      let rb = match b with B.R r -> Some (List.nth isa.st.regs r) | B.I _ -> None in
      let _ = exec px op ~t () in
      let from = if base = 1 then x_of t else match isa.tl with Some l -> l | None -> unsup "ADDT T+ with no T" in
      let d = match (b, rb) with
        | B.I k, _ -> Lin.k (k land 0xFFFF)
        | _, Some v -> let x = fresh "addt" 32 in assume (S.eq x (S.zext v 32)); (match x.node with S.Var n -> Lin.v n | _ -> assert false)
        | _ -> assert false in
      isa.tl <- Some (Lin.add from d);
      isa.t_rel <- base = 0;
      go ()
  | B.Time _ ->
      (* a TIME: the cycle of the core's Stamp, if it has one pending (a
         cycle at or after its now) *)
      let t = issue px op in
      let x = x_of t in
      let v = low16 x in
      (match Queue.take_opt isa.stamps with
       | Some (sv, c) -> assume (S.eq sv v); oblige "Stamp: a cycle at or after now" (tle c x)
       | None -> isa.unclaimed <- isa.unclaimed @ [ (v, x) ]);
      isa.stl <- (v, x) :: isa.stl;
      let _ = exec px op ~t () in
      go ()
  | B.Sett { ra } ->
      (* T from a register holding a TIME's value plus a constant *)
      let t = issue px op in
      let rv = List.nth isa.st.regs ra in
      let tl =
        List.find_map
          (fun (sv, sl) ->
            match model_val (S.sub rv sv) with
            | Some k when valid (S.eq rv (S.add sv (S.of_int ~width:16 k))) ->
                (* T mod 2^16: the cycle the RTL's signed compare means, the
                   one within 2^15 of the SETT's (a TIME 2^15 or more
                   before it, e.g. a hold in steps, wraps) *)
                let x = x_of t in
                let near l = valid (S.band (tle (Lin.addk x (-0x8000)) l) (tlt l (Lin.addk x 0x8000))) in
                List.find_map (fun k' -> let l = Lin.addk sl k' in if near l then Some l else None) [ k - 65536; k; k + 65536 ]
                |> (function Some l -> Some l | None -> Some (Lin.addk sl (if k >= 32768 then k - 65536 else k)))
            | _ -> None)
          isa.stl
      in
      (* else the newest TIME plus a run-time offset under 2^15 (T ahead) *)
      let tl =
        match (tl, isa.stl) with
        | Some l, _ -> Some l
        | None, (sv0, sl0) :: _ ->
            (* from a TIME or an earlier SETT's T (a hold in steps) *)
            let x = x_of t in
            let base_ok (sv, sl) = valid (S.ult (S.sub rv sv) (S.of_int ~width:16 0x8000)) && valid (S.band (tle (Lin.addk x (-0x8000)) sl) (tle sl x)) in
            let sv, sl = match List.find_opt base_ok isa.stl with Some e -> e | None -> (sv0, sl0) in
            let w = S.sub rv sv in
            if choose (S.ult w (S.of_int ~width:16 0x8000)) then (
              let d = fresh "sett" 32 in
              assume (S.eq d (S.zext w 32));
              Some (Lin.add sl (match d.node with S.Var n -> Lin.v n | _ -> assert false)))
            else unsup "SETT r%d: a T 2^15 or more after its TIME" ra
        | None, [] -> None
      in
      let _ = exec px op ~t () in
      (match tl with Some l -> isa.tl <- Some l; isa.stl <- isa.stl @ [ (rv, l) ] | None -> unsup "SETT r%d: a T the validator cannot follow (no TIME plus a constant)" ra);
      isa.t_rel <- false;
      go ()
  | B.At { p } -> (
      (* Put At (Window.at): the ISA's AT writes the delay segment that
         ends where the item's first level is on the pad at T; the core's
         at its t, exactly (core_interp: Port_spec.at_seg from its now) *)
      let pt = port_k px p in
      while (match Queue.peek_opt pt.cq with Some (Ccfg _) -> true | _ -> false) do ignore (Queue.take pt.cq) done;
      match Queue.peek_opt pt.cq with
      | None -> ()
      | Some (Citem { at = Some tv; c; what; _ }) ->
          let tl = match isa.tl with Some l -> l | None -> mismatch "op %d: AT with no T set" isa.pc in
          let t = issue px op in
          let _, w = exec px op ~t () in
          let wc = w_of t in
          oblige (sp "%s At: T is the core's t" what) (S.eq (low16 tl) (S.extract tv 15 0));
          (* the ISA's AT exact: T - W in Pkg.at_min..at_max (Port_spec.at_seg's guard) *)
          oblige (sp "%s At: T - W in %d..%d (Window.at)" what Pkg.at_min Pkg.at_max) (S.band (tle (Lin.addk wc Pkg.at_min) tl) (tle tl (Lin.addk wc Pkg.at_max)));
          (* ... and the core's cycle for t (its now plus t - now mod 2^16) *)
          oblige (sp "%s At: T is the core's cycle" what) (S.eq (sm (Lin.sub tl c)) (S.zext (S.sub (S.extract tv 15 0) (low16 c)) 32));
          let f = (1 lsl Tp.f_seg) lor (1 lsl Tp.f_raw) in
          ignore (write_item px pt ~w:wc ~f ~len:w.wd);
          pt.at_due <- Some (Lin.addk tl (-1));
          go ()
      | Some _ -> mismatch "op %d: AT where the core puts no item at a time" isa.pc)
  | B.Cin _ | B.Pstat _ ->
      unsup "op %d %s" isa.pc (B.show op)
  (* CALL / RET (core_lower's shared code: one level, LR): Bisa_step's
     rules, the default below; a RET's target is LR's value, a constant
     on the path (a mode keeps it in its key) *)
  | B.Evt { src; _ } ->
      (* an event's level read: the world's as the core sees it at now, a
         port's at the op's X *)
      let t = issue px op in
      let v = isa_level px src ~x:(x_of t) in
      let _ = exec px op ~t ~srcv:[ (src, v) ] () in
      go ()
  | B.Rdp { p; _ } ->
      let t = issue px op in
      let _ = exec px op ~t ~pins_low:[ (p, S.bnot (pin_val px p)) ] () in
      go ()
  | B.Pabort { p } -> (
      if B.is_cond_port p then unsup "a cond PABORT";
      let pt = port_k px p in
      while (match Queue.peek_opt pt.cq with Some (Ccfg _) -> true | _ -> false) do ignore (Queue.take pt.cq) done;
      match Queue.peek_opt pt.cq with
      | Some (Cabort { c }) ->
          ignore (Queue.take pt.cq);
          let t = issue px op in
          let _ = exec px op ~t () in
          let w = w_of t in
          (* the STOP takes effect on the pin when written: within
             Window.abort of the core's now, if an item runs past it *)
          Option.iter (fun l -> oblige (sp "the image's abort lag %d within Pkg.take_lag %d (Window.abort)" l Pkg.take_lag) (S.of_bool (l <= Pkg.take_lag))) px.cert.abort;
          let _, hi = Core.Window.abort ?lag:px.cert.abort ~now:0 () in
          (* an item that drives the pin (tx, a segment); a read's STOP is
             not seen: its results and flags are dropped on both sides *)
          let runs = match pt.last with Some { fin = Some f; tx; seg; _ } when tx || seg -> tlt (Lin.addk c hi) f | Some { fin = None; tx; seg; _ } when tx || seg -> S.tru | _ -> S.fls in
          oblige (sp "abort %s: the STOP within %d cycles of now (Window.abort)" pt.pin.p_name hi) (S.implies runs (tle w (Lin.addk c hi)));
          (* the port drops its items and its result (both sides) *)
          pt.last <- None;
          pt.deps <- [];
          pt.rep_next <- None;
          pt.taken <- None;
          (* the core's Abort clears the flags; the port's STOP does not:
             the PSTAT after it does (Tport: a CLR of the flags read),
             its word a scratch register's (unknown after) *)
          (if flag_obs px pt then
             match px.cert.ops.(isa.pc) with
             | B.Pstat { r; p = p' } as ps when p' = p ->
                 let t = issue px ps in
                 let _ = exec px ps ~t () in
                 isa.st <- { isa.st with regs = List.mapi (fun j v -> if j = r then fresh "pstat" 16 else v) isa.st.regs }
             | _ -> mismatch "op %d: no PSTAT after the PABORT of %s (its flags stay set)" isa.pc pt.pin.p_name);
          pt.fl <- [];
          isa.ops <- 0;
          go ()
      | None -> ()
      | Some _ -> mismatch "op %d: PABORT where the core makes another command on %s" isa.pc pt.pin.p_name)
  | B.Pcfg { p; reg; _ } when B.is_cond_port p -> (
      if reg <> B.ca_clr then unsup "a cond PCFG (aux %d%s)" reg (if reg = B.ca_sflg then ": a soft flag, SFLG" else "");
      match Queue.take_opt px.condq with
      | None -> ()
      | Some (Cclr j) ->
          let t = issue px op in
          let x, _ = exec px op ~t () in
          oblige (sp "abort cond (entry %d): the CLR of its fired bit" j) (S.band x.c_cmd (S.eq x.c_wd (S.of_int ~width:x.c_wd.width (1 lsl j))));
          isa.ops <- 0;
          go ()
      | Some _ -> assert false)
  | B.Pcfg { p; _ } -> (
      let pt = port_k px p in
      match Queue.peek_opt pt.cq with
      | Some (Ccfg cend) ->
          let t0 = issue px op in
          (* PCFG blocks while the port is busy: it goes in X at or after idle *)
          let t = match (pt.last, idle_from pt) with None, _ -> t0 | Some _, Some i -> go_at px op t0 (Lin.addk i (- x_off)) | Some _, None -> unsup "a PCFG while port %d repeats" p in
          if race px ~t0 ~t ~bound:cend then (Queue.clear pt.cq; go ())
          else (
            let x, _ = exec px op ~t () in
            pt.regs <- K.cfg_write isa_params pt.regs ~cfg:x.p_cmd ~f:x.p_f ~wd:x.p_wd;
            go ())
      | _ -> ())
  | B.Drv { p; level } when (port_k px p).idle_due <> None ->
      (* a run-time Config puts the pin at its idle level (core.ml): the
         ISA's DRV of that level, held until the next item *)
      let pt = port_k px p in
      let lvl = Option.get pt.idle_due in
      pt.idle_due <- None;
      if level <> lvl then mismatch "op %d: DRV %d after a Config of %s, its idle is %d" isa.pc level pt.pin.p_name lvl;
      let t = issue px op in
      let x, _ = exec px op ~t () in
      let f = match S.to_int x.p_f with Some f -> f | None -> unsup "a DRV's flags" in
      ignore (write_item px pt ~w:(w_of t) ~f ~len:(k0 16));
      go ()
  | B.Out { p; _ } | B.Drv { p; _ } -> (
      let pt = port_k px p in
      while (match Queue.peek_opt pt.cq with Some (Ccfg _) -> true | _ -> false) do ignore (Queue.take pt.cq) done;
      (* a Config's idle without a DRV: the pin is at the mode's idle bits
         (cfg_ok) unless a segment holds it *)
      (if pt.idle_due <> None then (
         (match pt.last with Some { seg = true; _ } -> mismatch "op %d: an item after a Config of %s, a segment holding the pin (no idle DRV)" isa.pc pt.pin.p_name | _ -> ());
         pt.idle_due <- None));
      match Queue.take_opt pt.cq with
      | None -> ()
      | Some (Citem { at = Some _; what; _ }) when pt.at_due = None -> mismatch "op %d: %s At: OUT with no AT before it" isa.pc what
      | Some (Citem { at = None; what; _ }) when pt.at_due <> None -> mismatch "op %d: %s: an AT before an item the core puts with no time" isa.pc what
      | Some (Citem { f; wd; c; len; cfg; what; at }) ->
          let t0 = issue px op in
          let t = match ready px pt with Some r -> go_at px op t0 (Lin.addk r (- w_off)) | None -> t0 in
          if race px ~t0 ~t ~bound:c then go () else
          let x, _ = exec px op ~t () in
          let w = w_of t in
          (* a segment's raw bit (DRV's) only makes it count cycles at no
             tick (Port_spec: tsel 0); the interpreter's port has no tick *)
          let rawb = S.of_int ~width:Tp.f_width (1 lsl Tp.f_raw) in
          if f land (1 lsl Tp.f_seg) <> 0 then (
            oblige (sp "%s: the item's flags" what) (S.eq (S.bor x.p_f rawb) (S.of_int ~width:Tp.f_width (f lor (1 lsl Tp.f_raw))));
            oblige (sp "%s: the segment's cycles (raw or no tick)" what) (S.bor (S.eq (S.band x.p_f rawb) rawb) (S.eq pt.regs.xt (S.zero 2))))
          else oblige (sp "%s: the item's flags" what) (S.eq x.p_f (S.of_int ~width:Tp.f_width f));
          (* the word: a plain read word's only seeds its accumulator below
             the n bits read (Port_spec's gacc), which a Get does not take
             (Cmd.result and IN align the n bits read): not compared *)
          let plain_read = f land (1 lsl Tp.f_tx) = 0 && f land (1 lsl Tp.f_seg) = 0 && not (mode_bit cfg.cr Tp.m_hs) in
          if not plain_read then oblige (sp "%s: the item's word" what) (S.implies x.p_wd_care (S.eq (S.band x.p_wd x.p_wdmask) (S.band wd x.p_wdmask)));
          oblige (sp "%s: the port's configuration" what) (cfg_ok pt cfg);
          let it, prev = write_item ~wd:x.p_wd px pt ~w ~f ~len in
          (match (at, pt.at_due) with
           | Some _, Some e ->
               pt.at_due <- None;
               oblige (sp "%s At: its first level on the pad exactly at T (Window.at)" what) (teq it.s e)
           | _ -> item_window ?ck_ok:pt.ck_ok ~what ~c ~it ~prev ~coder:cfg.coder ());
          isa.ops <- 0;
          go ()
      | Some _ -> mismatch "op %d: OUT where the core takes a result" isa.pc)
  | B.In { p; _ } -> (
      if p >= 24 then unsup "a cond IN";
      let pt = port_k px p in
      while (match Queue.peek_opt pt.cq with Some (Ccfg _) -> true | _ -> false) do ignore (Queue.take pt.cq) done;
      match Queue.take_opt pt.cq with
      | None -> ()
      | Some (Ctake { c; n; cfg }) ->
          let d = match next_dep px pt ~n with Some d -> d | None -> mismatch "op %d: IN with no result due" isa.pc in
          let t0 = issue px op in
          let t = go_at px op t0 (unrel px (TS.readable ~deposit:(rel px d.d))) in
          if race px ~t0 ~t ~bound:(x_of t) then go () else
          let take = w_of t in
          (* the core's take: in Core.Window.take from the cycle it may (its
             now, the result valid), where the ISA's is *)
          let ctake =
            let s = later c (unrel px (TS.valid_from ~deposit:(rel px d.d))) in
            (* the image's lag (the cert's), within the chip's: past it
               the image is outside Window.take on every package *)
            let lag = px.cert.take in
            Option.iter (fun l -> oblige (sp "the image's take lag %d within Pkg.take_lag %d (Window.take)" l Pkg.take_lag) (S.of_bool (l <= Pkg.take_lag))) lag;
            let _, lag = Core.Window.take ?lag ~now:0 () in
            oblige (sp "port %s: the take within %d cycles of the core's (Window.take)" pt.pin.p_name lag) (tle take (Lin.addk s lag));
            later s take
          in
          pt.deps <- List.tl pt.deps;
          (* the next deposit: lost to it on both sides or neither *)
          let q =
            match next_dep px pt ~n with
            | Some d2 ->
                let ov tk = TS.overrun ~deposit:(rel px d2.d) ~take:(rel px tk) in
                oblige (sp "port %s: no overrun the core has not" pt.pin.p_name) (S.eq (ov ctake) (ov take));
                if choose (ov take) then (
                  if flag_obs px pt then pt.fl <- d2.d :: pt.fl;
                  (* both overrun: they take the same result if they take in
                     the same cycle; the repetition goes on, its next
                     deposit at or after the take *)
                  if (match pt.last with Some { rep = true; _ } -> false | _ -> true) then (
                    (* a later word's result: dropped (Port_spec: the new one
                       is lost), on both sides; and any after it before the take *)
                    let rec drop () =
                      match pt.deps with
                      | d3 :: rest ->
                          let ov tk = TS.overrun ~deposit:(rel px d3.d) ~take:(rel px tk) in
                          oblige (sp "port %s: no overrun the core has not" pt.pin.p_name) (S.eq (ov ctake) (ov take));
                          if choose (ov take) then (pt.deps <- rest; drop ())
                      | [] -> ()
                    in
                    pt.deps <- List.tl pt.deps;
                    drop ();
                    d.q)
                  else (
                  oblige (sp "port %s: an overrun the core has too, in the same cycle" pt.pin.p_name) (teq ctake take);
                  let dn = ftime ~from:take ("dep." ^ pt.pin.p_name) in
                  pt.deps <- [ { d = dn; q = fresh ("q." ^ pt.pin.p_name) 16 } ];
                  pt.rep_next <- Some (unrel px (TS.hunt_from ~last_read:(rel px dn)));
                  fresh ("qo." ^ pt.pin.p_name) 16))
                else d.q
            | None -> d.q
          in
          let _ = exec px op ~t ~q () in
          pt.taken <- Some q;
          ignore cfg;
          px.c <- later px.c ctake;
          isa.ops <- 0;
          go ()
      | Some _ -> mismatch "op %d: IN where the core puts an item" isa.pc)
  | B.Push { ch; _ } -> (
      let cn = chan_ix px ch in
      match Queue.take_opt cn.ccq with
      | None -> ()
      | Some (Cpush { v }) ->
          let t0 = issue px op in
          (* the host's room: any time *)
          let t = go_at px op t0 (ftime ~from:t0 "room") in
          if race px ~t0 ~t ~bound:(x_of t) then go () else
          let x, _ = exec px op ~t () in
          oblige (sp "push %s: the word" cn.ch.c_name) (S.eq x.mem_din v);
          px.c <- later px.c (x_of t);
          isa.ops <- 0;
          go ()
      | Some _ -> mismatch "op %d: PUSH where the core pops" isa.pc)
  | B.Pop { ch; _ } -> (
      let cn = chan_ix px ch in
      match Queue.take_opt cn.ccq with
      | None -> ()
      | Some (Cpop { v }) ->
          let t0 = issue px op in
          let t = go_at px op t0 (ftime ~from:t0 "data") in
          if race px ~t0 ~t ~bound:(x_of t) then go () else
          let _ = exec px op ~t ~pop_word:v () in
          px.c <- later px.c (x_of t);
          isa.ops <- 0;
          go ()
      | Some _ -> mismatch "op %d: POP where the core pushes" isa.pc)
  | _ ->
      let t = issue px op in
      let _ = exec px op ~t () in
      go ()

(* the core's commands the ISA has not made yet (a Config's mark aside) *)
let pending px =
  List.exists (fun pt -> Queue.fold (fun a c -> a || (match c with Ccfg _ -> false | _ -> true)) false pt.cq) px.ports
  || List.exists (fun cn -> not (Queue.is_empty cn.ccq)) px.chans
  || not (Queue.is_empty px.condq)

(* ==== modes: the state at a cut, abstracted ==== *)

(* a slot's abstract value: bit-vectors (unsigned) and times (relative to
   the core's now, signed) *)
type av =
  | Const of int
  | Rng of int option * int option
  | Same of string
  | Term of S.t (* a term over other slots ("@name" variables): an ISA register computed from them before the cut *)
  | Free

(* a term with its variables replaced *)
let subst_term (f : string -> S.t option) (t : S.t) =
  let memo = Hashtbl.create 16 in
  let rec go (t : S.t) =
    match Hashtbl.find_opt memo t.id with
    | Some v -> v
    | None ->
        let v =
          match t.node with
          | Var x -> (match f x with Some v -> v | None -> t)
          | Const _ -> t
          | Not a -> S.bnot (go a)
          | And (a, b) -> S.band (go a) (go b)
          | Or (a, b) -> S.bor (go a) (go b)
          | Xor (a, b) -> S.xor (go a) (go b)
          | Add (a, b) -> S.add (go a) (go b)
          | Sub (a, b) -> S.sub (go a) (go b)
          | Eq (a, b) -> S.eq (go a) (go b)
          | Ult (a, b) -> S.ult (go a) (go b)
          | Concat (a, b) -> S.concat (go a) (go b)
          | Extract (a, h, l) -> S.extract (go a) h l
          | Ite (c, a, b) -> S.ite (go c) (go a) (go b)
          | Shl (a, b) -> S.shl (go a) (go b)
          | Lshr (a, b) -> S.lshr (go a) (go b)
        in
        Hashtbl.replace memo t.id v;
        v
  in
  go t

let term_vars (t : S.t) =
  let seen = Hashtbl.create 16 and vs = ref [] in
  let rec go (t : S.t) =
    if not (Hashtbl.mem seen t.id) then (
      Hashtbl.replace seen t.id ();
      match t.node with
      | Var x -> vs := x :: !vs
      | Const _ -> ()
      | Not a | Extract (a, _, _) -> go a
      | And (a, b) | Or (a, b) | Xor (a, b) | Add (a, b) | Sub (a, b) | Eq (a, b) | Ult (a, b) | Concat (a, b) | Shl (a, b) | Lshr (a, b) -> go a; go b
      | Ite (c, a, b) -> go c; go a; go b)
  in
  go t;
  !vs

(* a time relative to now: exact over the ports' phases, or a range *)
type tv = { lin : Lin.t option; rng : int option * int option }

type mode = {
  key : string;
  cpc : Core.stmt list;
  ccur : string;
  cblocks : Core.block list;
  carmed : (Core.event * Core.label) list; (* the core's armed On *)
  ipc : int;
  g : int;
  gbase : int; (* the grid's offset from the base, mod g *)
  last : (int * Iss.Int.facts) list; (* the tracker, offsets from the base *)
  shape : string; (* the ports' items and deposits, the configs: structure *)
  pitems : (string * ((int * bool) option * int * bool)) list;
  prng : (string * av * av) list; (* per port: its phases' ranges (cycles) *) (* per port: the live item (f, ends), deposits due, a repetition hunting *)
  ccfgs : (string * ccfg option) list;
  pfl : (string * int) list;
  (* per port its flags: -1 set (seen by both), else the number of set cycles kept as times *)
  bv : (string * int * av) list; (* name, width, value *)
  tm : (string * tv) list;
  cfg_ok : (string * bool) list;
  mutable joins : int;
}

let cap = 1 lsl 24
(* signed order on w-bit terms *)
let sflip (v : S.t) = S.add v (S.of_int ~width:v.width (1 lsl (v.width - 1)))
let sle a b = S.ule (sflip a) (sflip b)
let to_signed w x = if x >= 1 lsl (w - 1) then x - (1 lsl w) else x

(* the least / greatest value of v on the path (signed: as signed, None
   beyond +-2^24) *)
let bound ~signed (v : S.t) ~(dir : [ `Min | `Max ]) =
  let w = v.width in
  match model_val v with
  | None -> None
  | Some m ->
      let m = if signed then to_signed w m else m in
      let lo, hi = if signed then (-cap, cap) else (0, (1 lsl w) - 1) in
      let k x = S.of_int ~width:w (x land ((1 lsl w) - 1)) in
      let le a b = if signed then sle a b else S.ule a b in
      let test x = match dir with `Min -> feasible (le v (k x)) | `Max -> feasible (le (k x) v) in
      (* a model beyond the cap on the far side: start at the cap (a bound
         past it is the cap: weaker, sound) *)
      let m = match dir with `Min when m > hi -> if test hi then Some hi else None | `Max when m < lo -> if test lo then Some lo else None | _ -> Some m in
      match m with
      | None -> (match dir with `Min -> Some hi | `Max -> Some lo)
      | Some m ->
      if m < lo || m > hi then None
      else
        (* gallop from the model's value, then halve *)
        let sgn = match dir with `Min -> -1 | `Max -> 1 in
        let lim = match dir with `Min -> lo | `Max -> hi in
        let rec gallop good step =
          let x = good + (sgn * step) in
          let past = match dir with `Min -> x <= lim | `Max -> x >= lim in
          if past then (if test lim then `Lim else `Between (good, lim)) else if test x then gallop x (2 * step) else `Between (good, x)
        in
        match gallop m 1 with
        | `Lim -> if signed then None else Some lim
        | `Between (good, bad) ->
            (* good feasible, bad not: the extreme is between *)
            let rec halve g b = if abs (g - b) <= 1 then g else let mid = (g + b) / 2 in if test mid then halve mid b else halve g mid in
            Some (halve good bad)

let const_of (v : S.t) = match model_val v with Some k when valid (S.eq v (S.of_int ~width:v.width k)) -> Some k | _ -> None

let abs_bv ?(ranged = false) (v : S.t) =
  match const_of v with
  | Some k -> Const k
  | None -> if ranged then (match (bound ~signed:false v ~dir:`Min, bound ~signed:false v ~dir:`Max) with None, None -> Free | lo, hi -> Rng (lo, hi)) else Free

(* a time relative to now: exact when it is over the ports' phases only *)
let abs_time px (phs : (string * string) list) ~(prange : string -> av) (t : Lin.t) =
  let d = Lin.sub t px.c in
  let lin = if List.for_all (fun x -> List.mem_assoc x phs) (Lin.vars d) then Some (Lin.subst (fun x -> Some (Lin.v (List.assoc x phs))) d) else None in
  let v = sm d in
  (* an exact time's range: interval arithmetic over the phases' ranges *)
  let iv (l : Lin.t) =
    List.fold_left
      (fun acc (x, kx) ->
        match (acc, prange x) with
        | Some (lo, hi), Rng (Some a, Some b) -> Some (if kx >= 0 then (lo + (kx * a), hi + (kx * b)) else (lo + (kx * b), hi + (kx * a)))
        | Some (lo, hi), Const a -> Some (lo + (kx * a), hi + (kx * a))
        | _ -> None)
      (Some (l.c, l.c)) l.m
  in
  let rng =
    match (Lin.const d, Option.bind lin iv) with
    | Some k, _ -> (Some k, Some k)
    | None, Some (lo, hi) -> (Some lo, Some hi)
    | None, None -> (bound ~signed:true v ~dir:`Min, bound ~signed:true v ~dir:`Max)
  in
  { lin; rng }

let show_item (i : item) = sp "%x%s" i.f (if i.fin = None then "r" else "")

(* the phases a mode's instance gave their ranges (a path keeps them) *)
let known_ph : (string, av) Hashtbl.t = Hashtbl.create 8

(* the state at a cut: its structure and its terms (abstracted below,
   against the mode it may be covered by) *)
type raw = {
  r_mode : mode; (* the structure; bv / tm / cfg_ok / prng unset *)
  r_bv : (string * S.t * (string * S.t * int) option) list; (* a core register: its home (name, term, width) *)
  r_tm : (string * Lin.t) list; (* relative to now *)
  r_ok : (string * S.t) list;
  r_ph : (string * Lin.t * Lin.t) list;
  r_phs : (string * string) list; (* phase symbol -> its canonical name *)
}

(* a param's home within the host's contract (its width): a fact a mode
   keeps (as the configurations' [cfg_ok]) *)
(* a param's range as the program requires it (Lib.require: an If on
   [R p < K lo] or [R p >= K (hi + 1)] whose branch is [End _], the rest
   of the path within it): the bounds a mode keeps when they hold at the
   cut (as core_time learns them from the branches) *)
let require_bounds (pr : Core.process) (r : Core.reg) =
  let lo = ref None and hi = ref None in
  let rec scan = function
    | Core.If (c, a, b) ->
        (match (c, a, b) with
         | Op (Ltu, R x, K n), [ End _ ], [] when x.r_id = r.r_id -> lo := Some (max n (Option.value ~default:0 !lo))
         | Op (Geu, R x, K n), [ End _ ], [] when x.r_id = r.r_id -> hi := Some (min (n - 1) (Option.value ~default:0xFFFF !hi))
         | _ -> ());
        List.iter scan a;
        List.iter scan b
    | _ -> ()
  in
  List.iter (fun (t : Core.transaction) -> List.iter (fun (b : Core.block) -> List.iter scan b.body) t.blocks) pr.transactions;
  (!lo, !hi)

let param_fact (cert : cert) (pr : Core.process) (r : Core.reg) ~(page : (int, S.t) Hashtbl.t) ~(regs : S.t list) =
  if r.r_kind <> `Param then []
  else
    let hv = match List.assoc_opt r.r_name cert.homes with Some (`P o) -> Hashtbl.find_opt page o | Some (`R k) -> Some (List.nth regs k) | None -> None in
    match hv with
    | None -> []
    | Some v ->
        let k x = S.of_int ~width:16 x in
        let w = if r.r_width < 16 then [ S.ult v (k (1 lsl r.r_width)) ] else [] in
        let rlo, rhi = require_bounds pr r in
        let q = (match rlo with Some l -> [ S.ule (k l) v ] | None -> []) @ match rhi with Some h -> [ S.ule v (k h) ] | None -> [] in
        (if w = [] then [] else [ ("pw." ^ r.r_name, S.ands w) ]) @ if q = [] then [] else [ ("pq." ^ r.r_name, S.ands q) ]

let snapshot px ~(cpc : Core.stmt list) ~ccur ~cblocks ~(regs : (int, S.t) Hashtbl.t) ~armed =
  (* a Config's idle the ISA has not driven: the mode's idle bits, unless
     a segment holds the pin *)
  List.iter
    (fun pt ->
      if pt.idle_due <> None then (
        (match pt.last with Some { seg = true; _ } -> unsup "a cut before the idle DRV of a Config of %s" pt.pin.p_name | _ -> ());
        pt.idle_due <- None))
    px.ports;
  let isa = px.isa in
  if pending px then unsup "a cut with commands of the core the ISA has not made";
  (* the tracker from its newest op *)
  let n = Iss.Track.now isa.tr in
  let base = Lin.addk isa.base n in
  let last = List.map (fun (u, f) -> (u - n, f)) isa.tr.last in
  let gbase = ((isa.tr.base - n) mod isa.tr.g + isa.tr.g) mod isa.tr.g in
  let phs = List.concat_map (fun pt -> match pt.ph with Some (_, a, b) -> (match (Lin.vars a, Lin.vars b) with [ x ], [ y ] -> [ (x, "pa." ^ pt.pin.p_name); (y, "pb." ^ pt.pin.p_name) ] | _ -> []) | None -> []) px.ports in
  let bv = ref [] and tm = ref [] in
  let r_ph = List.filter_map (fun pt -> match pt.ph with Some (_, a, b) -> Some (pt.pin.p_name, a, b) | None -> None) px.ports in
  let addb name (v : S.t) = bv := (name, v, None) :: !bv in
  let addt ?(from = px.c) name t = tm := (name, Lin.sub t from) :: !tm in
  addt "base" base;
  (match isa.tl with Some tl -> addt "T" tl | None -> ());
  List.iteri (fun i r -> addb (sp "r%d" i) r) isa.st.regs;
  addb "fl" (S.concat_list [ isa.st.fl.z; isa.st.fl.c; isa.st.fl.n; isa.st.fl.p ]);
  addb "tt" isa.st.tt;
  addb "lr" isa.st.lr;
  (* the ISA's ON entries; the fired bits the world set since their CLR *)
  List.iteri (fun k (o : St.on) -> addb (sp "on%d.a" k) o.armed; addb (sp "on%d.s" k) o.src; addb (sp "on%d.v" k) o.vec) isa.st.on;
  List.iter (fun j -> addt (sp "f.%d" j) (Hashtbl.find px.fired j)) (List.sort compare (Hashtbl.fold (fun k _ a -> k :: a) px.fired []));
  List.iter (fun off -> addb (sp "pg%d" off) (Hashtbl.find isa.page off)) (List.sort compare (Hashtbl.fold (fun k _ a -> k :: a) isa.page []));
  List.iter
    (fun (r : Core.reg) ->
      let v = Option.value ~default:(k0 16) (Hashtbl.find_opt regs r.r_id) in
      let home = match List.assoc_opt r.r_name px.cert.homes with Some (`R k) -> Some (sp "r%d" k, List.nth isa.st.regs k, r.r_width) | Some (`P o) -> Some (sp "pg%d" o, page_word px o, r.r_width) | None -> None in
      bv := ("c." ^ r.r_name, v, home) :: !bv)
    px.pr.regs;
  let shape = Buffer.create 64 in
  let pitems = ref [] in
  let pfls = ref [] in
  let oks = ref [] in
  List.iter
    (fun pt ->
      let nm = pt.pin.p_name in
      let r = pt.regs in
      List.iter (fun (f, v) -> addb (sp "%s.%s" nm f) v) [ ("mode", r.mode); ("xr", r.xr); ("xc", r.xc); ("xt", r.xt); ("xu", r.xu); ("xcd", r.xcd); ("a", r.a); ("b", r.b) ];
      (match pt.ccfg with
       | Some cf ->
           addb (nm ^ ".cua") cf.ua;
           addb (nm ^ ".cub") cf.ub;
           oks := (nm, cfg_ok pt cf) :: !oks
       | None -> ());
      (* an item that ended before now is idle (its underrun made) *)
      let live = match pt.last with Some { fin = Some f; _ } when valid (tle (Lin.addk f 1) px.c) -> None | l -> l in
      (if live = None && flag_obs px pt then match under_from pt with Some f -> pt.fl <- f :: pt.fl | None -> ());
      (* the flags: set for both sides from here on (the core at now, the
         ISA's X at its base), else their cycles (a later one dropped) *)
      (* a mismatch / loss that may be none (2^29 on): decided here *)
      pt.fl <- List.filter (fun f -> choose (tlt f (Lin.addk px.c span))) pt.fl;
      let fls = List.filter (fun f -> not (List.exists (fun g -> g != f && valid (tlt g f)) pt.fl)) pt.fl in
      let fls = List.fold_left (fun acc f -> if List.exists (fun g -> Lin.equal g f) acc then acc else acc @ [ f ]) [] fls in
      let seen f = valid (S.band (tle (unrel px (TS.valid_from ~deposit:(rel px f))) px.c) (tle (Lin.addk (unrel px (TS.readable ~deposit:(rel px f))) x_off) (x_of base))) in
      let nfl = if List.exists seen fls then -1 else List.length fls in
      if nfl > 0 then List.iteri (fun j f -> addt (sp "%s.fl%d" nm j) f) fls;
      pfls := (nm, nfl) :: !pfls;
      Buffer.add_string shape (sp "F%d;" nfl);
      (match pt.cst with Some (cs, pl) -> addb (nm ^ ".cs") cs; addb (nm ^ ".cpl") pl; Buffer.add_string shape "C;" | None -> ());
      Buffer.add_string shape (sp "%s:%s;" nm (match live with Some i -> show_item i | None -> "-"));
      (match live with
       | Some i ->
           (* the item's times from its pop (exact over the phases) *)
           addt (nm ^ ".pop") i.pop;
           addt ~from:i.pop (nm ^ ".s") i.s;
           addt ~from:i.pop (nm ^ ".left") i.left;
           (match i.fin with Some f -> addt ~from:i.pop (nm ^ ".fin") f | None -> ())
       | None -> ());
      List.iteri (fun j d -> addt (sp "%s.d%d" nm j) d.d; addb (sp "%s.q%d" nm j) d.q) pt.deps;
      Buffer.add_string shape (sp "%d%s;" (List.length pt.deps) (if pt.rep_next <> None then "h" else ""));
      (* a repetition hunts from its deposit before: kept relative to it *)
      (match (pt.rep_next, List.rev pt.deps) with Some h, d :: _ -> addt ~from:d.d (nm ^ ".hunt") h | Some h, [] -> addt (nm ^ ".hunt") h | None, _ -> ());
      pitems := (nm, ((match live with Some i -> Some (i.f, i.fin <> None) | None -> None), List.length pt.deps, pt.rep_next <> None)) :: !pitems)
    px.ports;
  List.iter (fun r -> List.iter (fun f -> oks := f :: !oks) (param_fact px.cert px.pr r ~page:isa.page ~regs:isa.st.regs)) px.pr.regs;
  let bvl = List.rev !bv and tml = List.rev !tm in
  let structure =
    Hashtbl.hash_param 1000 10000
      ( cpc, armed, gbase, last, Buffer.contents shape, List.map (fun (n, _, _) -> n) bvl, List.map fst tml,
        List.map (fun pt -> match pt.ccfg with Some cf -> Some (cf.coder, cf.cr) | None -> None) px.ports,
        List.map (fun (n, _, _) -> n) r_ph, List.map fst !oks )
  in
  let lasts = String.concat "," (List.map (fun (u, (f : Iss.Int.facts)) -> sp "%d:%x:%x:%b%b%b%b" u f.reads f.writes f.late f.port_op f.port_user f.control) last) in
  (* inside a subroutine the return address is structure: one mode per
     call site (a joined LR would make the RET a computed jump) *)
  let lr = match const_of isa.st.lr with Some k -> sp "/lr%d" k | None -> "" in
  let m =
    { key = sp "%s/%d/%d/%d|%d/%s%s" ccur (List.length cpc) isa.pc (Hashtbl.hash cpc) structure lasts lr;
      cpc; ccur; cblocks; carmed = armed; ipc = isa.pc; g = isa.tr.g; gbase; last;
      shape = Buffer.contents shape; pitems = List.rev !pitems; prng = [];
      ccfgs = List.map (fun pt -> (pt.pin.p_name, pt.ccfg)) px.ports;
      pfl = List.rev !pfls;
      bv = []; tm = []; cfg_ok = []; joins = 0 }
  in
  { r_mode = m; r_bv = bvl; r_tm = tml; r_ok = List.rev !oks; r_ph; r_phs = phs }

let canon_lin (r : raw) (d : Lin.t) = if List.for_all (fun x -> List.mem_assoc x r.r_phs) (Lin.vars d) then Some (Lin.subst (fun x -> Some (Lin.v (List.assoc x r.r_phs))) d) else None
let low (v : S.t) w = S.extract v (w - 1) 0

(* the facts of mode m on the raw state's terms: their conjunction valid on
   the path means m covers it *)
let facts_of (r : raw) (m : mode) =
  if List.length r.r_bv <> List.length m.bv || List.length r.r_tm <> List.length m.tm || List.length r.r_ok <> List.length m.cfg_ok || List.length r.r_ph <> List.length m.prng then S.fls else
  let k w x = S.of_int ~width:w (x land ((1 lsl w) - 1)) in
  let in_av ~signed (v : S.t) = function
    | Const x -> S.eq v (k v.width x)
    | Rng (lo, hi) ->
        let le a b = if signed then sle a b else S.ule a b in
        (* a bound past the width's range (a threshold of 2^16 on a 16-bit
           register) holds of every value: dropped, not wrapped *)
        let lo = match lo with Some l when (not signed) && l <= 0 -> None | Some l when signed && l <= - (1 lsl (v.width - 1)) -> None | l -> l in
        let hi = match hi with Some h when (not signed) && h >= (1 lsl v.width) - 1 -> None | Some h when signed && h >= (1 lsl (v.width - 1)) - 1 -> None | h -> h in
        S.band (match lo with Some l -> le (k v.width l) v | None -> S.tru) (match hi with Some h -> le v (k v.width h) | None -> S.tru)
    | Free | Same _ | Term _ -> S.tru
  in
  let homes = List.map (fun (n, v, _) -> (n, v)) r.r_bv in
  let canon = List.concat_map (fun (nm, a, b) -> [ ("pa." ^ nm, a); ("pb." ^ nm, b) ]) r.r_ph in
  S.ands
    (List.map2
       (fun (_, v, home) (_, _, av) ->
         match (av, home) with
         | Same h, Some (h', hv, w) when h = h' -> ignore hv; S.eq (low v w) (low (List.assoc h homes) w)
         | Same _, _ -> S.fls
         | Term t, _ -> S.eq v (subst_term (fun x -> if x.[0] = '@' then List.assoc_opt (String.sub x 1 (String.length x - 1)) homes else None) t)
         | a, _ -> in_av ~signed:false v a)
       r.r_bv m.bv
    @ List.map2
        (fun (_, d) (_, (tv : tv)) ->
          match tv.lin with
          | Some l -> in_av ~signed:true (sm (Lin.sub d (Lin.subst (fun x -> List.assoc_opt x canon) l))) (Rng (fst tv.rng, snd tv.rng))
          | None -> S.tru)
        r.r_tm m.tm
    @ List.map2 (fun (_, c) (_, b) -> if b then c else S.tru) r.r_ok m.cfg_ok
    @ List.concat (List.map2 (fun (_, a, b) (_, ra, rb) -> [ in_av ~signed:false (sm a) ra; in_av ~signed:false (sm b) rb ]) r.r_ph m.prng))

(* the raw state abstracted; [like]: the mode it is joined into (its Free
   slots are not asked) *)
let abstract (r : raw) ~(like : mode option) =
  let lk f = match like with Some m -> Some (f m) | None -> None in
  let lbv i = lk (fun m -> let _, _, a = List.nth m.bv i in a) in
  let prng =
    List.mapi
      (fun i (nm, a, b) ->
        let one (l : Lin.t) prev =
          match (Hashtbl.find_opt known_ph (Lin.show l), prev) with
          | Some av, _ -> av
          | None, Some Free -> Free
          | None, _ -> abs_bv ~ranged:true (sm l)
        in
        let pa, pb = match lk (fun m -> List.nth m.prng i) with Some (_, x, y) -> (Some x, Some y) | None -> (None, None) in
        (nm, one a pa, one b pb))
      r.r_ph
  in
  let prange x = match String.split_on_char '.' x with [ ab; nm ] -> (match List.find_opt (fun (n, _, _) -> n = nm) prng with Some (_, a, b) -> if ab = "pa" then a else b | None -> Free) | _ -> Free in
  (* an ISA register that is a term over other slots' values (each a bare
     symbol there): kept as that term (a frame word computed from the
     params before a cut, used after it) *)
  let raw_of = List.map (fun (n, v, _) -> (n, v)) r.r_bv in
  let as_term n (v : S.t) =
    let is_reg = String.length n = 2 && n.[0] = 'r' in
    if (not is_reg) || S.is_const v then None
    else
      (* the same value as the T register (a deadline kept in a register) *)
      match List.find_opt (fun (n', (v' : S.t)) -> n' = "tt" && v'.width = v.width && valid (S.eq v v')) raw_of with
      | Some (n', v') -> Some (Term (S.var ("@" ^ n') v'.width))
      | None ->
      let vs = term_vars v in
      let slot x = List.find_map (fun (n', (v' : S.t)) -> match v'.node with S.Var y when y = x && n' <> n -> Some (n', v'.width) | _ -> None) raw_of in
      if vs <> [] && List.for_all (fun x -> slot x <> None) vs then
        Some (Term (subst_term (fun x -> match slot x with Some (n', w) -> Some (S.var ("@" ^ n') w) | None -> None) v))
      else None
  in
  let term_holds t (v : S.t) = valid (S.eq v (subst_term (fun x -> if x.[0] = '@' then List.assoc_opt (String.sub x 1 (String.length x - 1)) raw_of else None) t)) in
  let bv =
    List.mapi
      (fun i (n, (v : S.t), home) ->
        let prev = lbv i in
        let av =
          match (home, prev) with
          | Some (hn, hv, w), (None | Some (Same _)) when valid (S.eq (low v w) (low hv w)) -> Same hn
          | _, Some Free -> Free
          | _, Some (Term t) -> if term_holds t v then Term t else Free
          | _ -> (
              match abs_bv ~ranged:(Filename.check_suffix n ".cua" || Filename.check_suffix n ".cub") v with
              | Free -> (match (prev, as_term n v) with None, Some a -> a | _ -> Free)
              | a -> a)
        in
        (n, (if home <> None then 16 else v.width), av))
      r.r_bv
  in
  (* a narrower var's home kept within the var's width (the core's
     value is its low bits): the bound, when it holds. A home kept as a
     term takes the bound instead (a wider set, so sound): a term joins a
     range as Free, which would lose the bound once the term stops holding
     (a count-down homed in a register: r = 255 & (tries - 1) at the first
     cut, Free at the next, and the core's 0 against the ISA's 256) *)
  let bv =
    let bound = Hashtbl.create 4 in
    List.iter2
      (fun (_, _, home) (_, _, av) ->
        match (home, av) with
        | Some (hn, hv, w), Same _ when w < 16 && valid (S.ult hv (S.of_int ~width:hv.width (1 lsl w))) ->
            Hashtbl.replace bound hn (match Hashtbl.find_opt bound hn with Some w' -> max w w' | None -> w)
        | _ -> ())
      r.r_bv bv;
    List.map
      (fun (n, w, av) ->
        match Hashtbl.find_opt bound n with
        | Some b ->
            let top = (1 lsl b) - 1 in
            (n, w, (match av with Free -> Rng (Some 0, Some top) | Rng (l, h) -> Rng ((match l with None -> Some 0 | l -> l), (match h with Some h when h <= top -> Some h | _ -> Some top)) | Term _ -> Rng (Some 0, Some top) | a -> a))
        | None -> (n, w, av))
      bv
  in
  let tm =
    List.mapi
      (fun i (n, d) ->
        let prev = lk (fun m -> snd (List.nth m.tm i)) in
        match prev with
        | Some { lin = None; _ } -> (n, { lin = None; rng = (None, None) })
        | _ ->
            (* the phases' part, exact; the rest: a range *)
            let ph, rest = List.partition (fun (x, _) -> List.mem_assoc x r.r_phs) d.Lin.m in
            let pl = Lin.subst (fun x -> Some (Lin.v (List.assoc x r.r_phs))) { Lin.c = 0; m = ph } in
            let rest = { Lin.c = d.Lin.c; m = rest } in
            let rng = match Lin.const rest with Some k -> (Some k, Some k) | None -> (bound ~signed:true (sm rest) ~dir:`Min, bound ~signed:true (sm rest) ~dir:`Max) in
            if trace > 1 && fst rng = None then Printf.eprintf "  unbounded below: %s = %s\n%!" n (Lin.show rest);
            (n, { lin = Some pl; rng }))
      r.r_tm
  in
  let oks = List.map (fun (n, c) -> (n, valid c)) r.r_ok in
  { r.r_mode with bv; tm; cfg_ok = oks; prng }

(* m covers s *)
let le_av a b (* a within b *) =
  match (a, b) with
  | _, Free -> true
  | Const x, Const y -> x = y
  | Same x, Same y -> x = y
  | Term a, Term b -> a == b
  | Const x, Rng (lo, hi) -> (match lo with Some l -> x >= l | None -> true) && (match hi with Some h -> x <= h | None -> true)
  | Rng (l1, h1), Rng (l2, h2) ->
      (match l2 with None -> true | Some l2 -> (match l1 with Some l1 -> l1 >= l2 | None -> false))
      && (match h2 with None -> true | Some h2 -> (match h1 with Some h1 -> h1 <= h2 | None -> false))
  | _ -> false

let le_rng (l1, h1) (l2, h2) = le_av (Rng (l1, h1)) (Rng (l2, h2))
let le_tv a b = match b.lin with Some lb -> (match a.lin with Some la -> Lin.equal la lb && le_rng a.rng b.rng | None -> false) | None -> true

let same_struct (s : mode) (m : mode) =
  s.key = m.key && s.cpc = m.cpc && s.carmed = m.carmed && s.ipc = m.ipc && s.g = m.g && s.gbase = m.gbase && s.last = m.last && s.shape = m.shape
  && List.length s.bv = List.length m.bv && List.length s.tm = List.length m.tm
  && List.for_all2 (fun (a, _, _) (b, _, _) -> a = b) s.bv m.bv
  && List.for_all2 (fun (a, _) (b, _) -> a = b) s.tm m.tm
  && List.map fst s.ccfgs = List.map fst m.ccfgs
  && List.for_all2 (fun (_, a) (_, b) -> match (a, b) with None, None -> true | Some (a : ccfg), Some b -> a.coder = b.coder && a.cr = b.cr | _ -> false) s.ccfgs m.ccfgs

let covers (m : mode) (s : mode) =
  same_struct s m
  && List.for_all2 (fun (_, _, a) (_, _, b) -> le_av a b) s.bv m.bv
  && List.for_all2 (fun (_, a) (_, b) -> le_tv a b) s.tm m.tm
  && List.for_all2 (fun (_, a) (_, b) -> (not b) || a) s.cfg_ok m.cfg_ok
  && List.length s.prng = List.length m.prng
  && List.for_all2 (fun (_, a, b) (_, c, d) -> le_av a c && le_av b d) s.prng m.prng

let widen = match Sys.getenv_opt "CC_WIDEN" with Some v -> int_of_string v | None -> 3

(* widening to thresholds: a bound that moves goes to the next of
   0, +-1, +-16, +-256, ... +-2^24 past it (then none): a loop's lag
   that grows by a few cycles a join stops at a power of 16 *)
let thr_up y =
  if y > cap then None
  else if y > 0 then (let rec go k = if 1 lsl k >= y then 1 lsl k else go (k + 4) in Some (go 0))
  else if y = 0 then Some 0
  else (let rec go k = if k = 0 || 1 lsl k <= - y then - (1 lsl k) else go (k - 4) in Some (go 24))
let thr_down y = Option.map (fun x -> - x) (thr_up (- y))

(* the program's constants as thresholds too (the image's immediates:
   LDI, ADDT, ALU; the core's Within deadlines), each +-: a deadline or a
   chunk the loop keeps stops at its own value, not at the next power of
   16 (dmx512's 30000-cycle chunks of a Within 60000). CC_THR=0: off *)
let prog_thr : int list ref = ref []
let set_thresholds (cert : cert) (pr : Core.process) =
  if Sys.getenv_opt "CC_THR" <> Some "0" then (
    let ks = ref [] in
    Array.iter (function B.Ldi { imm; _ } | B.Addt { b = I imm; _ } | B.Alu { b = I imm; _ } -> ks := imm :: !ks | _ -> ()) cert.ops;
    let rec scan = function
      | Core.Wait (_, Some (Core.Within d, _)) -> ks := d :: !ks
      | Core.If (_, a, b) -> List.iter scan a; List.iter scan b
      | _ -> ()
    in
    List.iter (fun (t : Core.transaction) -> List.iter (fun (b : Core.block) -> List.iter scan b.body) t.blocks) pr.transactions;
    prog_thr := List.sort_uniq compare (List.concat_map (fun k -> if k > 1 && k <= cap then [ k; - k ] else []) !ks))
let thr_up y = match (thr_up y, List.find_opt (fun k -> k >= y) !prog_thr) with Some a, Some b -> Some (min a b) | a, None -> a | None, b -> b
let thr_down y = match (thr_down y, List.rev !prog_thr |> List.find_opt (fun k -> k <= y)) with Some a, Some b -> Some (max a b) | a, None -> a | None, b -> b
let wide_lo l1 l2 = match (l1, l2) with Some x, Some y -> if y >= x then l1 else thr_down y | _ -> None
let wide_hi h1 h2 = match (h1, h2) with Some x, Some y -> if y <= x then h1 else thr_up y | _ -> None

(* [a] the mode's, [b] the new state's; widened (to thresholds) from the
   [widen]-th join, also when b only grows a *)
let join_av ~wide a b =
  if le_av b a then a
  else if wide then (match (a, b) with Rng (l1, h1), Rng (l2, h2) -> Rng (wide_lo l1 l2, wide_hi h1 h2) | Rng (l1, h1), Const y -> Rng (wide_lo l1 (Some y), wide_hi h1 (Some y)) | Const x, Const y -> Rng (wide_lo (Some x) (Some y), wide_hi (Some x) (Some y)) | Const x, Rng (l2, h2) -> Rng (wide_lo (Some x) l2, wide_hi (Some x) h2) | _ -> Free)
  else if le_av a b then b
  else
    let r = function Const x -> Some (Some x, Some x) | Rng (l, h) -> Some (l, h) | _ -> None in
    match (r a, r b) with
    | Some (l1, h1), Some (l2, h2) -> Rng ((match (l1, l2) with Some x, Some y -> Some (min x y) | _ -> None), match (h1, h2) with Some x, Some y -> Some (max x y) | _ -> None)
    | _ -> Free

let join_tv ~wide a b =
  match (a.lin, b.lin) with
  | Some x, Some y when not (Lin.equal x y) -> { lin = None; rng = (None, None) }
  | None, _ | _, None -> { lin = None; rng = (None, None) }
  | _ ->
  let lin = a.lin in
  let rng =
    if le_rng b.rng a.rng then a.rng
    else if (not wide) && le_rng a.rng b.rng then b.rng
    else
      let (l1, h1), (l2, h2) = (a.rng, b.rng) in
      let l = if wide then wide_lo l1 l2 else match (l1, l2) with Some x, Some y -> Some (min x y) | _ -> None in
      let h = if wide then wide_hi h1 h2 else match (h1, h2) with Some x, Some y -> Some (max x y) | _ -> None in
      (l, h)
  in
  { lin; rng }

(* the certificate's invariants (Core_inv, from the schedule check at
   the image's slots). [dead]: registers no path from the ISA pc reads
   before writing: Free in a new mode (a loop's temporaries do not climb
   one join at a time). [inv]: a slot's range at the pc (a loop counter's
   values, a branch's bounds, T after now): where a join grows a slot
   still inside it, the slot goes to it at once, not to the next
   threshold. Both only widen: every cut is still checked against its
   mode. CC_INV=1: on (off by default: measured, docs/studies/certify.md 2.3) *)
let use_inv = Sys.getenv_opt "CC_INV" = Some "1"
let inv_cert : cert option ref = ref None
let hints_at ipc = match !inv_cert with Some c when use_inv -> List.filter_map (fun (a, n, lo, hi) -> if a = ipc then Some (n, (lo, hi)) else None) c.invs |> List.sort (fun (_, (a, b)) (_, (c, d)) -> compare (b - a) (d - c)) | _ -> []
let hinted (cert : cert) (m : mode) =
  if not use_inv then m
  else
    let dm = Option.value ~default:0 (List.assoc_opt m.ipc cert.dead) in
    (* bits 0..7 the registers, 8 T, 9 the flags *)
    let is_dead n = (String.length n = 2 && n.[0] = 'r' && (match int_of_string_opt (String.sub n 1 1) with Some k -> dm land (1 lsl k) <> 0 | None -> false)) || (n = "tt" && dm land 0x100 <> 0) || (n = "fl" && dm land 0x200 <> 0) in
    if trace > 0 && dm <> 0 then Printf.eprintf "  dead at isa %d: %x\n%!" m.ipc dm;
    (* a slot another slot's term names keeps its value (the term is
       over it), and so does a var's home *)
    let named = List.concat_map (fun (_, _, av) -> match av with Term t -> List.filter_map (fun x -> if x.[0] = '@' then Some (String.sub x 1 (String.length x - 1)) else None) (term_vars t) | Same h -> [ h ] | _ -> []) m.bv in
    let is_dead n = is_dead n && not (List.mem n named) in
    let hs = hints_at m.ipc in
    let bv = List.map (fun (n, w, av) ->
      if is_dead n then (n, w, Free)
      else match (av, List.find_opt (fun (n', r) -> n' = n && le_av av (Rng (Some (fst r), Some (snd r)))) hs) with
        | (Const _ | Rng _), Some (_, (lo, hi)) -> (n, w, if lo <= 0 && hi >= 0xFFFF then Free else if lo = hi then Const lo else Rng (Some lo, Some hi))
        | _ -> (n, w, av)) m.bv in
    let tm = List.map (fun (n, tv) -> if n = "T" && dm land 0x100 <> 0 then (n, { lin = None; rng = (None, None) }) else (n, tv)) m.tm in
    { m with bv; tm }

let join (m : mode) (s : mode) =
  let wide = m.joins >= widen in
  let hs = hints_at m.ipc in
  (* the tightest hint that holds the grown slot *)
  let to_hint n a j = match j with
    | (Const _ | Rng (Some _, Some _)) when not (le_av j a) -> (
        match List.find_opt (fun (n', (lo, hi)) -> n' = n && le_av j (Rng (Some lo, Some hi))) hs with
        | Some (_, (lo, hi)) -> if lo <= 0 && hi >= 0xFFFF then Free else if lo = hi then Const lo else Rng (Some lo, Some hi)
        | None -> j)
    | _ -> j
  in
  let join_av ~wide a b = join_av ~wide a b in
  let prng = if List.length m.prng = List.length s.prng then List.map2 (fun (n, a, b) (_, c, d) -> (n, join_av ~wide a c, join_av ~wide b d)) m.prng s.prng else unsup "phases at one cut and not at another" in
  { m with
    bv = List.map2 (fun (n, w, a) (_, _, b) -> (n, w, let j = join_av ~wide:false a b in let h = to_hint n a j in if h != j then h else join_av ~wide a b)) m.bv s.bv;
    tm = List.map2 (fun (n, a) (_, b) -> (n, match (n, List.assoc_opt "T" hs, join_tv ~wide:false a b) with
      | "T", Some (lo, hi), ({ lin = Some l; rng = (Some x, Some y) } as j) when l.Lin.m = [] && x >= lo && y <= hi && not (le_tv j a) -> { j with rng = (Some lo, Some hi) }
      | _ -> join_tv ~wide a b)) m.tm s.tm;
    cfg_ok = List.map2 (fun (n, a) (_, b) -> (n, a && b)) m.cfg_ok s.cfg_ok;
    prng;
    joins = m.joins + 1 }

let show_av = function Term t -> "~" ^ (let x = S.show t in String.sub x 0 (min 40 (String.length x))) | Const k -> sp "%d" k | Rng (l, h) -> sp "[%s,%s]" (match l with Some x -> string_of_int x | None -> "-") (match h with Some x -> string_of_int x | None -> "+") | Same x -> "=" ^ x | Free -> "*"
let show_tv t = match t.lin with Some l -> (if l.Lin.m = [] then "" else Lin.show l ^ "+") ^ show_av (match t.rng with Some a, Some b when a = b -> Const a | r -> Rng (fst r, snd r)) | None -> "*"

let show_mode m =
  sp "%s isa %d shape %s ok %s ph %s\n    %s\n    %s" m.key m.ipc m.shape
    (String.concat "," (List.map (fun (n, b) -> sp "%s:%b" n b) m.cfg_ok))
    (String.concat "," (List.map (fun (n, a, b) -> sp "%s:%s/%s" n (show_av a) (show_av b)) m.prng))
    (String.concat " " (List.map (fun (n, _, a) -> n ^ "=" ^ show_av a) m.bv))
    (String.concat " " (List.map (fun (n, t) -> n ^ "=" ^ show_tv t) m.tm))

(* ==== the core side: Core_interp's thread over Smt_comb ==== *)

type run_end = Cut_at of raw | Ended | Unsup_at of exn

let cur : prod option ref = ref None
let px () : prod = match !cur with Some x -> x | None -> assert false
let th_ref : (unit -> Core.stmt list * string * Core.block list * (int, S.t) Hashtbl.t * (Core.event * Core.label) list) ref = ref (fun () -> assert false)

exception At_cut of raw
exception Stuck (* both sides block for ever, nothing to end it *)
exception Outside (* the path leaves the semantics (the reference refuses at run time): it ends *)

(* a cut: the core is at a statement that may block, the ISA drained *)
let mode_points : (string, unit) Hashtbl.t = Hashtbl.create 16

(* a cut is made at a point met before on the run (a loop) or that has a
   mode: every loop is cut, a run between cuts is finite *)
let cut_all = Sys.getenv_opt "CC_CUT" = Some "all"
let cut_point ?(always = false) (px : prod) =
  let always = always || cut_all in
  let cpc, ccur, cblocks, regs, armed = !th_ref () in
  let pt = sp "%s/%d/%d/%d" ccur (List.length cpc) px.isa.pc (Hashtbl.hash cpc) in
  if always && not px.skip then Hashtbl.replace mode_points pt ();
  if px.skip then (px.skip <- false; px.visited <- [ pt ])
  else if List.mem pt px.visited || Hashtbl.mem mode_points pt then (
    let t0 = Unix.gettimeofday () and q0 = !n_queries in
    let m = snapshot px ~cpc ~ccur ~cblocks ~regs ~armed in
    if trace > 0 then Printf.eprintf "  snapshot %.1f s %d queries\n%!" (Unix.gettimeofday () -. t0) (!n_queries - q0);
    raise (At_cut m))
  else px.visited <- pt :: px.visited


(* the Wait at the core's head, with the ISA's WAIT (and a long Within's
   chunks): how it ends. Its event: a world source (a cond entry's level
   or fired bit, a channel's data / room: a cycle it holds from, [prod])
   or a port's (txr, rxv: the port's timeline), seen in the WAIT's X;
   its deadline: Within d (the core's anywhere in Window.within: at the
   ISA's X) or At_t r (exactly r's cycle, T from a TIME plus a constant,
   after now). An armed On races it ([race]: `Cut). The core's now after
   it: the ISA's X (the event seen there), or the At_t cycle. *)
(* A long Within (core_lower.wait: Within d past a chunk, k chunks of
   at most [chunk] cycles counted in a register: WAIT src, T -> tl; tl:
   DBNZ r -> again; JMP late; again: ADDT T+ c; JMP top) is not followed
   chunk by chunk (a path per chunk, each as long as the chunks before:
   wiegand's 1.5 M cycles are 50 chunks). From a chunk's WAIT with k >= 2
   chunks left (r = k, T its end), the final chunk's WAIT issues at a
   slot whose X is in (D - c, D - c + G] (D = T + (k - 1) c, the last
   chunk's end; G the code between a chunk's WAIT and the next one at
   these slots (Issue_rule.Track), plus a slot). Before it, the event (or
   an armed ON's) is seen at a slot whose X is in [e, e + G] (in a chunk:
   the first slot after e; between two: the next WAIT's issue), and not
   before the WAIT's own X; the earlier of the event and the ON's wins
   (the ON a tie, as [race]); after it the final chunk is the plain WAIT.
   The registers the loop counts (r, T) are its own: after an event or an
   ON before the final chunk r is in 1..k, T and the flags unknown. A
   superset of the ISA's runs: sound. *)
let chain_summary px (op : B.op) ~srcs =
  let isa = px.isa in
  let ops = px.cert.ops in
  let at i = if i >= 0 && i < Array.length ops then Some ops.(i) else None in
  match op with
  | B.Wait { src0; src1; target = tl_lab } when src1 = B.src_t && src0 <> B.src_none && List.mem src0 srcs && List.length srcs = 1 -> (
      match (at tl_lab, isa.tl) with
      | Some (B.Dbnz { ra; target = again } as dbnz), Some tl -> (
          match (at again, at (again + 1), const_of (List.nth isa.st.regs ra)) with
          | Some (B.Addt { b = I c; base = 0 } as addt), Some (B.Jmp { target } as jmp), Some k when target = isa.pc && k >= 2 ->
              let g = isa.tr.g in
              let tr = { Iss.Track.g; base = 0; last = [ (0, B.issue_facts op) ] } in
              List.iter (fun o -> ignore (Iss.Track.issue tr (B.issue_facts o))) [ dbnz; addt; jmp ];
              let big = Iss.Track.issue tr (B.issue_facts op) + g in
              let d_final = Lin.addk tl ((k - 1) * c) in
              let t0 = issue px op in
              let x0 = x_of t0 in
              (* a slot of the thread's grid whose X is in [lo, lo + big] *)
              let slot_in lo hi =
                let tn = Lin.v (fresh_name "Tc") in
                let rec lg k = if 1 lsl k >= g then k else lg (k + 1) in
                if g > 1 then assume (S.eq (S.extract (sm (Lin.sub tn t0)) (lg 0 - 1) 0) (S.zero (lg 0)));
                assume (tle lo (x_of tn));
                assume (tle (x_of tn) hi);
                tn
              in
              let i_last = slot_in (Lin.addk d_final (1 - c)) (Lin.addk d_final (big - c)) in
              let xl = x_of i_last in
              (* the event's, the ON entries': before the final chunk *)
              let seen te =
                if dle te x0 then Some t0
                else if choose (tle te xl) then Some (slot_in te (Lin.addk te big))
                else None
              in
              let ev = match ev_te px src0 with Some te -> Option.map (fun t -> (`E, t)) (seen te) | None -> None in
              let ons = List.filter_map (fun (k, src, vec) -> match ev_te px src with Some te -> Option.map (fun t -> (`O (k, vec), t)) (seen te) | None -> None) (armed_on px) in
              (* the earliest (an ON at a tie, the lowest entry among them: listed first) *)
              let win =
                List.fold_left
                  (fun acc (w, t) -> match acc with None -> Some (w, t) | Some (_, ta) -> if (match w with `O _ -> choose (tle t ta) | `E -> choose (tlt t ta)) then Some (w, t) else acc)
                  None (ons @ Option.to_list ev)
              in
              let forget () =
                let r = fresh "chunks" 16 in
                assume (S.ule (S.of_int ~width:16 1) r);
                assume (S.ule r (S.of_int ~width:16 k));
                isa.st <- { isa.st with regs = List.mapi (fun j v -> if j = ra then r else v) isa.st.regs; tt = fresh "tt" 16; fl = { z = fresh "fz" 1 |> S.eq (S.of_int ~width:1 1); c = fresh "fc" 1 |> S.eq (S.of_int ~width:1 1); n = fresh "fn" 1 |> S.eq (S.of_int ~width:1 1); p = fresh "fp" 1 |> S.eq (S.of_int ~width:1 1) } };
                isa.tl <- None;
                isa.t_rel <- false
              in
              (match win with
               | Some (`O (k', vec), ts) ->
                   forget ();
                   px.isa.base <- ts;
                   px.isa.tr <- { Iss.Track.g; base = 0; last = [ (0, B.issue_facts (B.Jmp { target = vec })) ] };
                   fire px k' vec;
                   px.c <- later px.c (x_of ts);
                   px.cut <- true;
                   Some `Cut
               | Some (`E, ts) ->
                   forget ();
                   px.isa.base <- ts;
                   px.isa.tr <- { Iss.Track.g; base = 0; last = [ (0, B.issue_facts op) ] };
                   isa.pc <- isa.pc + 1;
                   isa.ops <- 0;
                   px.c <- later px.c (x_of ts);
                   Some (`Ev 0)
               | None ->
                   (* the final chunk: its WAIT issues at i_last, r = 1, T = D *)
                   isa.st <- { isa.st with regs = List.mapi (fun j v -> if j = ra then S.of_int ~width:16 1 else v) isa.st.regs; tt = low16 d_final };
                   isa.tl <- Some d_final;
                   isa.stl <- (low16 d_final, d_final) :: isa.stl;
                   isa.t_rel <- true;
                   px.isa.base <- i_last;
                   px.isa.tr <- { Iss.Track.g; base = 0; last = [ (- g, Iss.Track.plain) ] };
                   Some `Again)
          | _ -> None)
      | _ -> None)
  | _ -> None

let wait_memo : [ `Ev of int | `Dl | `Cut ] option ref = ref None

(* the Wait's events: one or two (the ISA's WAIT has two sources, the
   deadline's T one of them); the first listed that holds at the ISA's X
   wins (Core_interp's rule), an event over the deadline *)
let wait_isa px ~(evs : Core.event list) (dl : (Core.time * Core.label option) option) =
  drain px;
  cut_point px;
  let isa = px.isa in
  let c = px.c in
  let srcs = List.map (src_of_event px) evs in
  let rec go first =
    let op = px.cert.ops.(isa.pc) in
    match chain_summary px op ~srcs with
    | Some (`Again) -> go first
    | Some (`Ev k) -> `Ev k
    | Some `Cut -> `Cut
    | None ->
    let src0, src1 = match op with B.Wait { src0; src1; _ } -> (src0, src1) | _ -> mismatch "op %d %s where the core waits" isa.pc (B.show op) in
    let is_ev sx = List.mem sx srcs in
    let has_t = src0 = B.src_t || src1 = B.src_t in
    if not (List.for_all (fun sx -> sx = B.src_t || sx = B.src_none || is_ev sx) [ src0; src1 ]) then mismatch "op %d %s: other sources than the core's Wait" isa.pc (B.show op);
    if not (List.for_all (fun s -> s = src0 || s = src1) srcs) then mismatch "op %d %s: not every source of the core's Wait" isa.pc (B.show op);
    if (dl <> None) <> has_t then mismatch "op %d %s: the deadline" isa.pc (B.show op);
    let tl = if has_t then (match isa.tl with Some l -> Some l | None -> mismatch "a WAIT on T with no T set") else None in
    let tes = List.map (fun s -> ev_te px s) srcs in
    let t0 = issue px op in
    let r = List.fold_left (fun acc x -> match (acc, x) with Some a, Some b -> Some (if dle a b then a else b) | None, x | x, None -> x) tl tes in
    let r = match r with Some r -> r | None -> unsup "a Wait that never ends (its event not on the timeline, no deadline)" in
    let t = go_at px op t0 (Lin.addk r (- x_off)) in
    let x = x_of t in
    if race ~advance:false px ~t0 ~t ~bound:x then `Cut
    else
    let evbs = List.map (function Some a -> tle a x | None -> S.fls) tes in
    let tb = match tl with Some b -> tle b x | None -> S.fls in
    let srcv = List.combine srcs evbs in
    let _ = exec px op ~t ~treached:tb ~srcv () in
    (* the core's outcome: the first event that holds (an event wins
       over the deadline); the ISA's WAIT takes src0 first (Bisa_step),
       so with T as src0 the deadline wins its cycle there *)
    let won = choose (List.fold_left S.bor S.fls evbs) && (src0 <> B.src_t || choose (S.bnot tb)) in
    let k = if won then (let rec first i = function [] -> assert false | b :: r -> if choose b then i else first (i + 1) r in first 0 evbs) else -1 in
    isa.ops <- 0;
    if won then (px.c <- later px.c x; `Ev k)
    else (
      drain px;
      match px.cert.ops.(isa.pc) with
      | B.Wait _ when isa.t_rel -> go false (* the next chunk *)
      | _ ->
          (match dl with
           | Some (Core.Within d, _) ->
               let lo, _ = Core.Window.within ~now:0 d in
               oblige (sp "Within %d: the deadline at or after now + %d (Window.within)" d lo) (tle (Lin.addk c lo) x);
               px.c <- later px.c x
           | Some (Core.At_t r, _) ->
               let tl = Option.get tl in
               let cr = match !th_ref () with _, _, _, regs, _ -> Option.value ~default:(k0 16) (Hashtbl.find_opt regs r.r_id) in
               oblige "At_t: T is the core's deadline" (S.eq (low16 tl) (S.extract cr 15 0));
               (* Window.at_t: T within [now, now + 2^15) is reached exactly
                  there; a T already past (now - T < 2^15, the ISA's signed
                  compare) at once, now *)
               let span = Core.Window.at_t_span in
               if choose (tle c tl) then (
                 oblige (sp "At_t: T within %d cycles of now (Window.at_t)" span) (tlt tl (Lin.addk c span));
                 px.c <- later px.c tl)
               else if not (valid (tlt c (Lin.addk tl span))) then (if trace > 1 then Printf.eprintf "  At_t past: c %s T %s\n%!" (Lin.show c) (Lin.show tl); unsup "an At_t T that may be %d cycles or more past (the mode's ranges)" span)
           | None -> ());
          ignore first;
          `Dl)
  in
  go true

module Dsym = struct
  module V = SC

  type ctx = unit
  type blocked = unit

  let decide () v = choose v
  let where () = "cc"
  let show = S.show

  (* a pin's level (an expression's Pin p): the world's at now, as the
     ISA's RDP behind it reads it *)
  let pin () (p : Core.pin) = let px = px () in pin_val px (find_port px p).k

  (* an event's level: as the Wait at the head tests it (the Wait's
     outcome, decided with the ISA's WAIT: [wait_isa]), else at now *)
  let event () (e : Core.event) =
    let px = px () in
    let cpc, _, _, _, _ = !th_ref () in
    match cpc with
    | Core.Wait (evs, dl) :: _ when List.mem_assoc e evs -> (
        if List.length evs > 2 then unsup "a Wait on %d events" (List.length evs);
        let w = match !wait_memo with Some w -> w | None -> let w = wait_isa px ~evs:(List.map fst evs) dl in wait_memo := Some w; w in
        let rec ix i = function [] -> -1 | (e', _) :: r -> if e' = e then i else ix (i + 1) r in
        S.of_bool (w = `Ev (ix 0 evs)))
    | _ -> core_level px (src_of_event px e)

  (* an armed On's test before a statement: the event at now *)
  let armed () (e : Core.event) = let px = px () in core_level px (src_of_event px e)

  let cut_or px k = if px.cut then CI.Blocked () else k ()

  let config () _ (p : Core.pin) (c : Core.coder) ~ev =
    let px = px () in
    let pt = find_port px p in
    drain px;
    cut_point px;
    (* blocks while busy: its end (the core's now after it, once the ISA's
       PCFGs went: an armed On races it) *)
    let cend = match (pt.last, idle_from pt) with None, _ -> px.c | Some _, Some i -> later px.c i | Some _, None -> unsup "a Config while %s repeats" p.p_name in
    let cr = CI.coder_regs ~where:p.p_name c in
    (* tport 7's second pair: cc's port timeline has one bit time (the
       switch at a last read is not modelled) *)
    if cr.alt <> None then unsup "a second rate pair on %s (cc times one pair)" p.p_name;
    let ua, ub = match cr.phases with `Rate (a, b) -> (ev a, ev b) | `K (a, b) -> (S.of_int ~width:16 (a land 0xFFFF), S.of_int ~width:16 (b land 0xFFFF)) in
    (* a run-time phase inside the semantics (core.ml: exact up to 4095
       cycles, or a multiple of 16; others are refused, not rounded; b at
       least 1, Core_interp's): outside it the reference has no run *)
    (match cr.phases with
     | `Rate _ ->
         let k x = S.of_int ~width:16 x in
         let exact v = S.bor (S.ule v (k 4095)) (S.eq (S.extract v 3 0) (S.zero 4)) in
         assume (exact ua);
         assume (exact ub);
         assume (S.ule (k 1) ub)
     | `K _ -> ());
    let prev = pt.ccfg in
    pt.ccfg <- Some { coder = c; cr; ua; ub };
    (* a load-time Config (Core.Load: the first of the pin in an entry
       block's prefix) is the image's boot; any other puts the pin at its
       idle level (core.ml) *)
    let is_load =
      let cpc, ccur, cblocks, _, _ = !th_ref () in
      match cblocks with
      | b :: _ when b.Core.name = ccur ->
          let rec within l k = k > 0 && (l == cpc || match l with _ :: r -> within r (k - 1) | [] -> false) in
          within b.body (List.length (Core.Load.prefix b))
          && List.exists (fun ((q : Core.pin), lc) -> q.p_id = p.p_id && lc = c) (Core.Load.configs px.pr)
      | _ -> false
    in
    let prev_idle = pt.idle_due in
    if not is_load then pt.idle_due <- Some (match c.idle with Low -> 0 | High -> 1 | Released -> 2);
    Queue.add (Ccfg cend) pt.cq;
    drain px;
    if px.cut then (pt.ccfg <- prev; pt.idle_due <- prev_idle; CI.Blocked ()) else (px.c <- later px.c cend; CI.Go ())

  let put () _ (p : Core.pin) (item : Core.item) ~at ~ev =
    let px = px () in
    let pt = find_port px p in
    drain px;
    (* a word of a run-time count forks a path per count: a cut there,
       so the paths after it are not multiplied (sent's nibbles) *)
    let rt = match item with Word { n; _ } -> S.to_int (ev n) = None | Seg _ -> false in
    cut_point ~always:rt px;
    let cfg = match pt.ccfg with Some c -> c | None -> unsup "a Put before Config on %s" p.p_name in
    (* blocks until the port takes it: its end (the core's now after it,
       once the ISA's OUT went: an armed On races it) *)
    let cend = match ready px pt with Some r -> later px.c r | None -> px.c in
    (* Put At: the core's delay segment from its now is exact when the
       port is idle and t - now is in Window.at (else its flag late:
       not followed) *)
    (match at with
     | Some tv ->
         (match idle_from pt with Some i when not (choose (tle i px.c)) -> unsup "a Put At on %s while an item runs (the core's late)" p.p_name | None when pt.last <> None -> unsup "a Put At behind a repeating word" | _ -> ());
         let lo, hi = Core.Window.at ~now:0 in
         let d = S.sub (S.extract tv 15 0) (low16 px.c) in
         if not (choose (S.band (S.ule (S.of_int ~width:16 lo) d) (S.ule d (S.of_int ~width:16 hi)))) then unsup "a Put At outside Window.at (the core's late)"
     | None -> ());
    let lanes = cfg.coder.lanes <> [] in
    (match item with Word { drive = false; check = `Mon; _ } -> unsup "a shadow word on %s (cc has no expected-level check)" p.p_name | _ -> ());
    let f, wd, len =
      match item with
      | Word { v; n; _ } ->
          (* a run-time count: one path per value (Word's n is 1..16) *)
          let n =
            let nv = ev n in
            match S.to_int nv with
            | Some n -> n
            | None ->
                (* outside 1..16 the reference refuses (Cmd.item): no run *)
                let rec pick k = if k > 16 then raise Outside else if choose (S.eq nv (S.of_int ~width:nv.width k)) then k else pick (k + 1) in
                pick 1
          in
          let f, wd = Cmd.item ~where:p.p_name ~coder:(Some cfg.coder) ~lanes item ~v:(ev v) ~n ~len:(k0 16) ~follow:false in
          (f, wd, k0 16)
      | Seg { level; len } ->
          (match level with `Follow _ -> unsup "a following segment" | _ -> ());
          let len = ev len in
          let f, wd = Cmd.item ~where:p.p_name ~coder:(Some cfg.coder) ~lanes:false item ~v:(k0 16) ~n:1 ~len ~follow:false in
          (f, wd, len)
    in
    Queue.add (Citem { f; wd; c = cend; len; cfg; what = sp "put %s" p.p_name; at }) pt.cq;
    drain px;
    if px.cut then CI.Blocked () else (px.c <- later px.c cend; CI.Go ())

  let get () _ (p : Core.pin) n =
    let px = px () in
    let pt = find_port px p in
    drain px;
    cut_point px;
    let cfg = match pt.ccfg with Some c -> c | None -> unsup "a Get before Config" in
    (match next_dep px pt ~n with
     | Some _ -> ()
     | None -> (
         (* no result to come (an overrun dropped it, both sides): the core
            blocks for ever, and the ISA's IN with it *)
         match px.cert.ops.(px.isa.pc) with
         | B.In { p = k; _ } when k = pt.k && armed_on px = [] -> raise Stuck
         | _ -> unsup "a Get on %s with no result to come" p.p_name));
    pt.taken <- None;
    Queue.add (Ctake { c = px.c; n; cfg }) pt.cq;
    drain px;
    cut_or px (fun () ->
        let q = match pt.taken with Some q -> q | None -> mismatch "the ISA does not take the result where the core's Get on %s does" p.p_name in
        CI.Go (Cmd.result ~coder:(Some cfg.coder) ~lanes:(cfg.coder.lanes <> []) ~n q))

  (* Abort: a port's (PABORT, Window.abort), a cond's (its entry's CLR:
     the fired bit is the world's again, from now) *)
  let abort () _ a =
    let px = px () in
    drain px;
    (match a with
     | `Port p -> let pt = find_port px p in Queue.add (Cabort { c = px.c }) pt.cq
     | `Cond (c : Core.cond) ->
         let j = match List.assoc_opt c.k px.cert.cents with Some j -> j | None -> unsup "cond %d has no entry in the certificate" c.k in
         (* a new rise is set a cycle after the CLR at the earliest *)
         Hashtbl.replace px.fired j (ftime ~from:(Lin.addk px.c 1) "fired");
         Hashtbl.filter_map_inplace (fun k b -> if String.length k > 2 && String.sub k 0 2 = "lv" && String.starts_with ~prefix:(sp "lv%d@" (B.src_fired j)) k then None else Some b) px.frozen;
         Queue.add (Cclr j) px.condq);
    drain px;
    CI.Go ()

  let push () _ (c : Core.chan) v =
    let px = px () in
    let cn = find_chan px c in
    drain px;
    cut_point px;
    Queue.add (Cpush { v }) cn.ccq;
    drain px;
    cut_or px (fun () -> CI.Go ())

  let pop () _ (c : Core.chan) =
    let px = px () in
    let cn = find_chan px c in
    drain px;
    cut_point px;
    let v = fresh ("host." ^ c.c_name) 16 in
    Queue.add (Cpop { v }) cn.ccq;
    drain px;
    cut_or px (fun () -> CI.Go v)

  (* a Stamp: a fresh cycle, the one the ISA's next TIME reads *)
  let stamp () =
    let px = px () in
    match px.isa.unclaimed with
    | (v, x) :: rest ->
        (* the ISA's TIME ran already (it runs ahead to its next command) *)
        px.isa.unclaimed <- rest;
        oblige "Stamp: a cycle at or after now" (tle px.c x);
        v
    | [] ->
        let v = fresh "stamp" 16 in
        Queue.add (v, px.c) px.isa.stamps;
        v

  let wait () _ ~fired dl =
    let px = px () in
    let w = match !wait_memo with Some w -> w | None -> let cpc, _, _, _, _ = !th_ref () in (match cpc with Core.Wait (_, d) :: _ -> wait_isa px ~evs:[] d | _ -> assert false) in
    wait_memo := None;
    match w with
    | `Cut -> CI.Blocked ()
    | `Ev _ | `Dl ->
        if (w <> `Dl) <> fired then mismatch "the Wait's outcome";
        ignore dl;
        CI.Go (if w <> `Dl then `Event else `Deadline)
end

module T = CI.Make (Dsym)

(* ==== states: the start, a mode's instance ==== *)

let st0 () : St.st =
  { regs = List.init 8 (fun _ -> k0 16); fl = { z = S.fls; c = S.fls; n = S.fls; p = S.fls }; tt = k0 16; lr = k0 12;
    on = List.init 4 (fun _ -> { St.armed = S.fls; src = k0 7; vec = k0 12 }); running = S.tru; done_ = S.fls; failed = S.fls; err = k0 8 }


let mk_ports (cert : cert) (pr : Core.process) =
  List.map
    (fun ((pn : Core.pin), _) ->
      match List.assoc_opt pn.p_name cert.pins with
      | Some k -> { pin = pn; k; regs = K.reset isa_params; ph = None; ccfg = None; last = None; deps = []; rep_next = None; taken = None; idle_due = None; at_due = None; fl = []; cst = None; ck_ok = None; cq = Queue.create () }
      | None -> unsup "pin %s not in the certificate" pn.p_name)
    pr.pins

let mk_chans (cert : cert) (pr : Core.process) =
  List.map (fun (ch : Core.chan) -> match List.assoc_opt ch.c_name cert.chans with Some ix -> { ch; ix; ccq = Queue.create () } | None -> unsup "channel %s not in the certificate" ch.c_name) pr.chans

let slots (cert : cert) = match cert.slots with Some k -> k | None -> unsup "no slot count: the schedule check failed at every k (an unchecked image: never certified)"

(* the start: the host has written the parameters (their homes) and
   starts the transaction at c *)
let start (cert : cert) (pr : Core.process) (tr : Core.transaction) =
  let c = Lin.v (fresh_name "c") in
  let entry = match List.assoc_opt tr.tr_name cert.entries with Some a -> a | None -> unsup "no entry for %s" tr.tr_name in
  let isa = { st = st0 (); pc = entry; page = Hashtbl.create 8; base = c; tr = Iss.Track.start (slots cert); ops = 0; tl = None; t_rel = false; stamps = Queue.create (); stl = []; unclaimed = [] } in
  let px = { cert; pr; c; ports = mk_ports cert pr; chans = mk_chans cert pr; isa; skip = false; visited = []; fired = Hashtbl.create 4; gen = Hashtbl.create 8; frozen = Hashtbl.create 8; condq = Queue.create (); pinv = Hashtbl.create 4; cut = false } in
  let (th : T.thread) = T.thread pr in
  T.begin_ th tr;
  (* a var's (a result's) value from the transaction before, or the load's:
     the same unknown on both sides (its home), within its width *)
  List.iter
    (fun (r : Core.reg) ->
      if r.r_kind = `Var || r.r_kind = `Result then
        match List.assoc_opt r.r_name cert.homes with
        | Some h ->
            let v = fresh ("var." ^ r.r_name) 16 in
            if r.r_width < 16 then assume (S.ult v (S.of_int ~width:16 (1 lsl r.r_width)));
            (match h with
             | `P o -> Hashtbl.replace isa.page o v
             | `R k -> isa.st <- { isa.st with regs = List.mapi (fun j x -> if j = k then v else x) isa.st.regs });
            Hashtbl.replace th.regs r.r_id (T.E.set r v)
        | None -> ())
    pr.regs;
  List.iter
    (fun (r : Core.reg) ->
      if r.r_kind = `Param then (
        let v = fresh ("param." ^ r.r_name) 16 in
        (* the host writes a param within its width (the host's contract,
           Core.Host: a narrower param's page word is not masked by the
           image) *)
        if r.r_width < 16 then assume (S.ult v (S.of_int ~width:16 (1 lsl r.r_width)));
        (match List.assoc_opt r.r_name cert.homes with
         | Some (`P o) -> Hashtbl.replace isa.page o v
         | Some (`R k) -> isa.st <- { isa.st with regs = List.mapi (fun j x -> if j = k then v else x) isa.st.regs }
         | None -> ());
        Hashtbl.replace th.regs r.r_id (T.E.set r v)))
    pr.regs;
  (px, th)

(* a mode's instance: every slot a fresh symbol with its abstract value *)
let instance (cert : cert) (pr : Core.process) (m : mode) =
  let c = Lin.v (fresh_name "c") in
  let bvs = Hashtbl.create 32 in
  let mkbv (n, w, a) =
    let v =
      match a with
      | Const k -> S.of_int ~width:w k
      | Same h -> (match Hashtbl.find_opt bvs h with Some v -> v | None -> unsup "a home %s after its register" h)
      | Term _ -> k0 w (* below, once the others are made *)
      | Rng (lo, hi) ->
          let v = fresh n w in
          (match lo with Some l -> assume (S.ule (S.of_int ~width:w l) v) | None -> ());
          (match hi with Some h -> assume (S.ule v (S.of_int ~width:w h)) | None -> ());
          v
      | Free -> fresh n w
    in
    Hashtbl.replace bvs n v
  in
  List.iter mkbv m.bv;
  (* a term over a slot that is a term too: that one first *)
  let terms = List.filter_map (fun (n, _, a) -> match a with Term t -> Some (n, t) | _ -> None) m.bv in
  let made = Hashtbl.create 4 in
  let rec make depth n t =
    if depth > List.length terms then unsup "terms over each other at a cut";
    if not (Hashtbl.mem made n) then (
      let v =
        subst_term
          (fun x ->
            if x.[0] <> '@' then None
            else
              let y = String.sub x 1 (String.length x - 1) in
              (match List.assoc_opt y terms with Some t' -> make (depth + 1) y t' | None -> ());
              Hashtbl.find_opt bvs y)
          t
      in
      Hashtbl.replace bvs n v;
      Hashtbl.replace made n ())
  in
  List.iter (fun (n, t) -> make 0 n t) terms;
  (* a var whose home is a term slot: that term *)
  List.iter (fun (n, _, a) -> match a with Same h when List.mem_assoc h terms -> Hashtbl.replace bvs n (Hashtbl.find bvs h) | _ -> ()) m.bv;
  let bv n = match Hashtbl.find_opt bvs n with Some v -> v | None -> unsup "no slot %s" n in
  let regs = List.init 8 (fun i -> bv (sp "r%d" i)) in
  let fl = bv "fl" in
  let b i = S.extract fl i i in
  let on = List.init 4 (fun k -> { St.armed = bv (sp "on%d.a" k); src = bv (sp "on%d.s" k); vec = bv (sp "on%d.v" k) }) in
  let st = { (st0 ()) with regs; fl = { z = b 3; c = b 2; n = b 1; p = b 0 }; tt = bv "tt"; lr = bv "lr"; on } in
  let page = Hashtbl.create 8 in
  List.iter (fun (n, _, _) -> if String.length n > 2 && String.sub n 0 2 = "pg" then Hashtbl.replace page (int_of_string (String.sub n 2 (String.length n - 2))) (bv n)) m.bv;
  let ports = mk_ports cert pr in
  let isa = { st; pc = m.ipc; page; base = c; tr = { Iss.Track.g = m.g; base = m.gbase; last = m.last }; ops = 0; tl = None; t_rel = false; stamps = Queue.create (); stl = []; unclaimed = [] } in
  let px = { cert; pr; c; ports; chans = mk_chans cert pr; isa; skip = true; visited = []; fired = Hashtbl.create 4; gen = Hashtbl.create 8; frozen = Hashtbl.create 8; condq = Queue.create (); pinv = Hashtbl.create 4; cut = false } in
  (* times: now plus their offsets *)
  let canon = Hashtbl.create 8 in
  List.iter
    (fun pt ->
      let nm = pt.pin.p_name in
      let g f = bv (sp "%s.%s" nm f) in
      pt.regs <- { pt.regs with mode = g "mode"; xr = g "xr"; xc = g "xc"; xt = g "xt"; xu = g "xu"; xcd = g "xcd"; a = g "a"; b = g "b" };
      (match (Hashtbl.find_opt bvs (nm ^ ".cs"), Hashtbl.find_opt bvs (nm ^ ".cpl")) with Some cs, Some pl -> pt.cst <- Some (cs, pl) | _ -> ());
      let a, b = phases pt in
      (match List.find_opt (fun (n, _, _) -> n = nm) m.prng with
       | Some (_, ra, rb) ->
           let rng v = function
             | Rng (lo, hi) ->
                 (match lo with Some l -> assume (S.ule (S.of_int ~width:32 l) (sm v)) | None -> ());
                 (match hi with Some h -> assume (S.ule (sm v) (S.of_int ~width:32 h)) | None -> ())
             | Const k -> assume (S.eq (sm v) (S.of_int ~width:32 k))
             | _ -> ()
           in
           rng a ra;
           rng b rb;
           Hashtbl.replace known_ph (Lin.show a) ra;
           Hashtbl.replace known_ph (Lin.show b) rb
       | None -> ());
      Hashtbl.replace canon ("pa." ^ nm) a;
      Hashtbl.replace canon ("pb." ^ nm) b;
      (match List.assoc_opt nm m.ccfgs with
       | Some (Some cf) ->
           let cf = { cf with ua = bv (nm ^ ".cua"); ub = bv (nm ^ ".cub") } in
           pt.ccfg <- Some cf;
           if List.assoc_opt nm m.cfg_ok = Some true then assume (cfg_ok pt cf)
       | _ -> ()))
    ports;
  let memo = Hashtbl.create 8 in
  let rec time ?from n = match Hashtbl.find_opt memo n with Some t -> t | None -> let t = time' ?from n in Hashtbl.replace memo n t; t
  and time' ?from n =
    let c = match from with Some f -> time f | None -> c in
    match List.assoc_opt n m.tm with
    | None -> unsup "no time %s" n
    | Some { lin = Some l; rng = Some a, Some b } when a = b -> Lin.add c (Lin.addk (Lin.subst (fun x -> Hashtbl.find_opt canon x) l) a)
    | Some { lin; rng = lo, hi } ->
        let c = match lin with Some l -> Lin.add c (Lin.subst (fun x -> Hashtbl.find_opt canon x) l) | None -> c in
        let d = Lin.v (fresh_name ("d." ^ n)) in
        let dv = sm d in
        let k x = S.of_int ~width:32 (x land 0xFFFFFFFF) in
        (match lo with Some l -> assume (sle (k l) dv) | None -> assume (sle (k (-span)) dv));
        (match hi with Some h -> assume (sle dv (k h)) | None -> assume (sle dv (k span)));
        Lin.add c d
  in
  isa.base <- time "base";
  List.iter (fun (n, _) -> if String.length n > 2 && String.sub n 0 2 = "f." then Hashtbl.replace px.fired (int_of_string (String.sub n 2 (String.length n - 2))) (time n)) m.tm;
  (* T: its time, and the register (its low 16 bits) *)
  if List.mem_assoc "T" m.tm then (
    let tl = time "T" in
    isa.tl <- Some tl;
    assume (S.eq isa.st.tt (low16 tl));
    (* the T register's value is that cycle's (a SETT from it follows it) *)
    isa.stl <- [ (isa.st.tt, tl) ]);
  List.iter
    (fun pt ->
      let nm = pt.pin.p_name in
      match List.assoc_opt nm m.pitems with
      | None -> ()
      | Some (it, nd, hunt) ->
          (match it with
           | Some (f, ends) ->
               let fl k = f land (1 lsl k) <> 0 in
               pt.last <- Some { f; tx = fl Tp.f_tx; keep = fl Tp.f_keep; rep = fl Tp.f_rep; last = fl Tp.f_last; seg = fl Tp.f_seg; s = time ~from:(nm ^ ".pop") (nm ^ ".s"); left = time ~from:(nm ^ ".pop") (nm ^ ".left"); pop = time (nm ^ ".pop"); fin = (if ends then Some (time ~from:(nm ^ ".pop") (nm ^ ".fin")) else None) }
           | None -> ());
          pt.deps <- List.init nd (fun j -> { d = time (sp "%s.d%d" nm j); q = bv (sp "%s.q%d" nm j) });
          (match List.assoc_opt nm m.pfl with
           | Some -1 ->
               (* set, seen by both: a cycle well before now and the base *)
               let f = Lin.v (fresh_name ("fl." ^ nm)) in
               assume (tle f (Lin.addk c (-64)));
               assume (tle f (Lin.addk isa.base (-64)));
               assume (tle (Lin.addk c (- span)) f);
               pt.fl <- [ f ]
           | Some k -> pt.fl <- List.init k (fun j -> time (sp "%s.fl%d" nm j))
           | None -> ());
          if hunt then pt.rep_next <- Some (if nd > 0 then time ~from:(sp "%s.d%d" nm (nd - 1)) (nm ^ ".hunt") else time (nm ^ ".hunt")))
    ports;
  (* the params' homes: their facts at the cut (the host's contract: the
     width, the board's bounds), kept when they held there *)
  List.iter
    (fun (r : Core.reg) ->
      List.iter (fun (nm, c) -> if List.assoc_opt nm m.cfg_ok = Some true then assume c) (param_fact cert pr r ~page ~regs))
    pr.regs;
  let (th : T.thread) = T.thread pr in
  th.blocks <- m.cblocks;
  th.pc <- m.cpc;
  th.cur <- m.ccur;
  th.armed <- m.carmed;
  th.status <- CI.Busy;
  List.iter
    (fun (r : Core.reg) ->
      let v = bv ("c." ^ r.r_name) in
      let v = match List.find_opt (fun (n, _, _) -> n = "c." ^ r.r_name) m.bv with Some (_, _, Same _) -> S.zext (S.extract v (r.r_width - 1) 0) 16 | _ -> v in
      Hashtbl.replace th.regs r.r_id v)
    pr.regs;
  (px, th)

(* ==== the proof ==== *)

type outcome = Proved of int * int | Refuted of string | Unsupported of string

let reset_path script =
  Hashtbl.reset known_ph;
  wait_memo := None;
  p.script <- script;
  p.taken <- [];
  p.alts <- [];
  p.pc <- [];
  p.obl <- [];
  deltas := [];
  origin := None;
  Hashtbl.reset p.cnt

exception Refute of string

(* CC_SKIP=a,b: the obligations whose name holds one of these are not
   checked (a diagnosis: is an image refuted by these alone? a proof
   under it says so, and is not a PROVED) *)
let skips = match Sys.getenv_opt "CC_SKIP" with Some s when s <> "" -> String.split_on_char ',' s | _ -> []
let n_skipped = ref 0
let skipped name =
  let has sub = let n = String.length sub and m = String.length name in let rec go i = i + n <= m && (String.sub name i n = sub || go (i + 1)) in go 0 in
  List.exists has skips && (incr n_skipped; true)

(* one run of the product from [mk] under the path's script *)
let run_once (mk : unit -> prod * T.thread) =
  let (px : prod), (th : T.thread) = mk () in
  cur := Some px;
  th_ref := (fun () -> (th.pc, th.cur, th.blocks, th.regs, th.armed));
  let r =
    try
      (* an armed On that cut a blocking statement: the core's next run
         takes it (the event holds at its now) *)
      let rec loop () = T.run () th; if th.status = CI.Busy then (if px.cut then (px.cut <- false; loop ()) else mismatch "the core blocks with nothing to cut it") in
      loop ();
      (* the core ended: the ISA must too, the same way *)
      drain px;
      let op = px.cert.ops.(px.isa.pc) in
      (match (th.status, op) with
       | CI.Done, B.Done -> ()
       | CI.Failed e, B.Fail { e = e' } when e = e' -> ()
       | _ -> mismatch "the core ends (%s), the ISA is at %d %s" (match th.status with CI.Done -> "done" | CI.Failed e -> sp "fail %d" e | _ -> "?") px.isa.pc (B.show op));
      if pending px then mismatch "the core ends with commands the ISA has not made";
      Ended
    with
    (* a path the sliced queries followed that has no run (its whole
       condition unsat): no finding *)
    | (Mismatch _ | Unsup _ | CI.Unsupported _ | Refute _) when slicing && check (S.ands p.pc) = S.Solver.Unsat -> Ended
    | At_cut m -> Cut_at m
    | Stuck | Outside -> Ended
    | (Unsup _ | CI.Unsupported _) as x -> Unsup_at x
  in
  (* the obligations (also of a path cut short by an unsupported
     construct: its prefix is a real run) *)
  List.iter
    (fun (name, c) ->
      if (not (skipped name)) && feasible (S.bnot c) then (
        match S.Solver.check (Lazy.force solver) (S.ands (S.bnot c :: p.pc)) with
        | S.Solver.Unsat -> () (* the sliced query's sat: the path has no run *)
        | r ->
        (* a small model where there is one (the world's delays each under
           2^k): a witness the replay can run *)
        let r =
          let small k = S.ands (List.map (fun d -> S.ult d (S.of_int ~width:d.S.width (1 lsl k))) !deltas) in
          match List.find_map (fun k -> match S.Solver.check (Lazy.force solver) (S.ands (small k :: S.bnot c :: p.pc)) with S.Solver.Sat _ as r' -> Some r' | _ -> None) [ 8; 12; 16; 20 ] with
          | Some r' -> r'
          | None -> r
        in
        let m = match r with S.Solver.Sat m -> m | _ -> [] in
        wit_model := Some m;
        let vals = String.concat " " (List.filter_map (fun (x, v) -> if String.length x < 40 then Some (sp "%s=%d" x (int_of_string ("0b" ^ v) |> fun k -> if String.length v = 32 then to_signed 32 k else k)) else None) m) in
        raise (Refute (sp "%s\n  where %s" name vals))))
    p.obl;
  match r with Unsup_at x -> raise x | r -> r

(* every path from [mk] (forked by the solver): the cuts they end at *)
let paths mk ~on_cut =
  let todo = ref [ [] ] in
  let n = ref 0 in
  while !todo <> [] do
    let sc = List.hd !todo in
    todo := List.tl !todo;
    reset_path sc;
    incr n;
    let t0 = Unix.gettimeofday () and q0 = !n_queries and s0 = !slow in
    (match run_once mk with Cut_at r -> on_cut r | Ended | Unsup_at _ -> ());
    if trace > 0 then Printf.eprintf " run %d: %.1f s, %d queries (%.1f s solving, %d cached), %d forks\n%!" !n (Unix.gettimeofday () -. t0) (!n_queries - q0) (!slow -. s0) !n_hits (List.length p.taken);
    todo := p.alts @ !todo
  done;
  !n

(* a refutation found without an obligation's model: the path's *)
let path_model () = if !wit_model = None then match S.Solver.check (Lazy.force solver) (S.ands p.pc) with S.Solver.Sat m -> wit_model := Some m | _ -> ()

(* CC_WIT=DIR: a REFUTED's witness, DIR/<board>.<instance>.cwit, for
   the replay on the RTL against the reference (e2e cwit:<key>, gen's
   bench with these values): the finding, then the model's params
   (param <name> <v>), the vars' starting values (var), the host's words
   in order per channel (host <chan> <v>), and every other symbol (sym:
   times, the world's levels and cells: what the replay does not set) *)
let write_wit (cert : cert) why =
  match (Sys.getenv_opt "CC_WIT", !wit_model) with
  | Some dir, Some m ->
      (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
      let f = Filename.concat dir (sp "%s.%s.cwit" cert.board cert.instance) in
      Out_channel.with_open_text f (fun oc ->
          Printf.fprintf oc "key %s\n" cert.process;
          Printf.fprintf oc "refuted %s\n" (String.concat " " (String.split_on_char '\n' why));
          let v b = int_of_string ("0b" ^ b) in
          let split x = match String.index_opt x '#' with Some i -> (String.sub x 0 i, int_of_string (String.sub x (i + 1) (String.length x - i - 1))) | None -> (x, 0) in
          let pre a x = String.length x > String.length a && String.sub x 0 (String.length a) = a in
          let rest x a = String.sub x (String.length a) (String.length x - String.length a) in
          List.sort (fun (a, _) (b, _) -> compare (split a) (split b)) m
          |> List.iter (fun (x, b) ->
                 let n, k = split x in
                 if pre "param." n then Printf.fprintf oc "param %s %d\n" (rest n "param.") (v b)
                 else if pre "var." n then Printf.fprintf oc "var %s %d\n" (rest n "var.") (v b)
                 else if pre "host." n then Printf.fprintf oc "host %s %d %d\n" (rest n "host.") k (v b)
                 else Printf.fprintf oc "sym %s %d\n" x (v b)))
  | _ -> ()

let prove (cert : cert) (pr : Core.process) =
  set_thresholds cert pr;
  inv_cert := Some cert;
  let modes : (string, mode) Hashtbl.t = Hashtbl.create 16 in
  let work = Queue.create () in
  let npaths = ref 0 in
  (* a cut: covered by its mode (one query), or the mode joined with it *)
  let on_cut (r : raw) =
    let key = r.r_mode.key in
    if trace > 1 then Printf.eprintf "  cut %s base %s (from %s)\n%!" (String.sub key 0 (min 30 (String.length key))) (match List.assoc_opt "base" r.r_tm with Some l -> Lin.show l ^ " now " ^ (match !cur with Some px -> Lin.show px.c | None -> "") | None -> "-") (String.concat ">" (List.rev_map (fun x -> String.sub x 0 (min 12 (String.length x))) (List.filteri (fun i _ -> i < 4) (match !cur with Some px -> px.visited | None -> []))));
    match Hashtbl.find_opt modes key with
    | None ->
        let s = hinted cert (abstract r ~like:None) in
        Hashtbl.replace modes key s;
        Hashtbl.replace mode_points (List.hd (String.split_on_char '|' key)) ();
        Queue.add key work;
        if trace > 0 then Printf.eprintf "new mode %s\n%!" (show_mode s)
    | Some m when valid (facts_of r m) -> ()
    | Some m when List.length m.bv <> List.length r.r_bv || List.length m.tm <> List.length r.r_tm || List.length m.prng <> List.length r.r_ph -> unsup "two shapes at one cut %s" key
    | Some m ->
        let s = abstract r ~like:(Some m) in
        if not (same_struct s m) then unsup "two shapes at one cut %s" key;
        let j = join m s in
        Hashtbl.replace modes key j;
        if trace > 0 then Printf.eprintf "join at %s (%d)\n  %s\n%!" key j.joins (show_mode j);
        if j.joins > 40 then unsup "no fixed point at %s" key;
        if not (Queue.fold (fun a k -> a || k = key) false work) then Queue.add key work
  in
  try
    List.iter
      (fun (tr : Core.transaction) ->
        npaths := !npaths + paths (fun () -> start cert pr tr) ~on_cut)
      pr.transactions;
    while not (Queue.is_empty work) do
      let k = Queue.take work in
      let m = Hashtbl.find modes k in
      npaths := !npaths + paths (fun () -> instance cert pr m) ~on_cut
    done;
    if trace > 0 then Hashtbl.iter (fun _ m -> Printf.eprintf "mode %s\n" (show_mode m)) modes;
    Proved (Hashtbl.length modes, !npaths)
  with
  | Refute why -> path_model (); Refuted why
  | Mismatch why -> path_model (); Refuted ("structure: " ^ why)
  | Unsup why -> Unsupported why
  | CI.Unsupported why -> Unsupported why

(* the load-time levels: the certificate's boot lines (a port's idle
   bits: idle_lvl, idle_drv, od) against Core.Load's Configs through
   coder_regs (the interpreter's registers) *)
let check_boot file (cert : cert) (pr : Core.process) =
  let boots = ref [] in
  let ic = open_in file in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | "boot" :: k :: m :: _ -> boots := (cert.pmap (int_of_string k), int_of_string m) :: !boots
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic;
  let mask = (1 lsl Tp.m_idle_lvl) lor (1 lsl Tp.m_idle_drv) lor (1 lsl Tp.m_od) lor (1 lsl Tp.m_ifol) (* tport 7: an idle that follows *) in
  List.iter
    (fun ((pn : Core.pin), (c : Core.coder)) ->
      (* idle_lvl of an undriven idle only seeds the line coder's state: on
         a package without the coder (Port_spec has no use for it) it is no
         observable *)
      let coder = List.exists (fun p -> (Js_asic.Bchip.port_feat p).Tp.coder) (List.init Js_asic.Bchip.ports Fun.id) in
      let obs v = if (not coder) && v land (1 lsl Tp.m_idle_drv) = 0 then v land lnot (1 lsl Tp.m_idle_lvl) else v in
      let want = obs ((CI.coder_regs ~where:pn.p_name c).mode land mask) in
      match List.assoc_opt pn.p_name cert.pins with
      | Some k -> (
          match List.assoc_opt k !boots with
          | Some v when obs v = want -> ()
          | Some v -> raise (Refute (sp "pin %s: load idle bits %d, the core's %d" pn.p_name v want))
          | None -> if want <> 0 then raise (Refute (sp "pin %s: no load idle bits (the core's %d)" pn.p_name want)))
      | None -> ())
    (Core.Load.configs pr)

(* the condition entries the image loads (the certificate's cond lines)
   against the core's conds: the same sources (pins on their ports, an
   entry's its entry, a Flag reg's soft flag), LUT, and fields
   Cond_spec.of_mode (a cascade pair: Cond_spec.pair, L right before
   H); then an entry's level and fired bit are the core's cond, cycle by
   cycle (the world's, the same to both sides) *)
let check_conds (cert : cert) (pr : Core.process) =
  let ent k = match List.assoc_opt k cert.cents with Some j -> j | None -> raise (Refute (sp "cond %d: no entry" k)) in
  List.iter
    (fun (c : Core.cond) ->
      let j = ent c.k in
      let src = function
        | Core.Spin p -> (match List.assoc_opt p.p_name cert.pins with Some k -> sp "p%d" k | None -> raise (Refute (sp "cond %d: pin %s has no port" c.k p.p_name)))
        | Sentry k -> sp "e%d" (ent k)
        | Sflag r -> (match List.assoc_opt r.r_name cert.flags with Some k -> sp "f%d" k | None -> raise (Refute (sp "cond %d: %s has no soft flag" c.k r.r_name)))
      in
      let a = src c.a and b = match c.b with Some b -> src b | None -> "z" in
      let want j (m, thr, ts) =
        match List.assoc_opt j cert.conds with
        | Some (a', b', l', m', thr', ts') when (a', b', l', m', thr', ts') = (a, b, c.lut, m, thr, ts) -> ()
        | Some (a', b', l', m', thr', ts') -> raise (Refute (sp "cond %d: entry %d is %s %s %x %d %d %d, the core's %s %s %x %d %d %d (Cond_spec.of_mode)" c.k j a' b' l' m' thr' ts' a b c.lut m thr ts))
        | None -> raise (Refute (sp "cond %d: entry %d not in the certificate" c.k j))
      in
      match Js_asic.Cond_spec.pair c.mode with
      | Some (bl, tsl, ah, _) -> want (j - 1) (1, bl, tsl); want j (1, ah, 3)
      | None -> let m, thr, ts, _ = Js_asic.Cond_spec.of_mode c.mode in want j (m, thr, ts))
    pr.conds

(* cc -selftest: the coded-word cells (coded_cells, Port_spec's end rule
   over Linecoder.Step) against Linecoder.encode (the coder's frame of
   bits from fresh, its last word) for the library's codes, random words *)
let selftest () =
  let codes = Linecoder.[ nrzi; nrzm; manchester; manchester_ii; biphase_mark; biphase_space; diff_manchester; miller; usb; hdlc_nrz; hdlc_nrzi; can; ws2812; nec; sirc; dcc; joybus; peci; inverted nrz ] in
  Random.init 7;
  let bad = ref 0 and n_ok = ref 0 in
  List.iter
    (fun (code : Linecoder.t) ->
      for _ = 1 to 200 do
        let n = 1 + Random.int 16 and level = Random.bool () in
        let bits = List.init n (fun _ -> Random.bool ()) in
        let w = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl i) else acc), i + 1)) (0, 0) bits |> fst in
        let cells, (st : Linecoder.st) = Linecoder.encode ~level code bits in
        let sb = Linecoder.sb_of code in
        let st0 = K.coder_fresh ~sb ~xcd:(S.of_int ~width:11 (Linecoder.port_word code)) ~glvl:(S.of_int ~width:1 (Bool.to_int (level <> code.inv))) in
        let k, (cs, pl) = coded_cells ~name:"selftest" code ~tx:true ~raw:false ~last:true ~n ~wd:(S.of_int ~width:16 w) ~st0 in
        if k <> List.length cells || S.to_int cs <> Some st.s || S.to_int pl <> Some (Bool.to_int st.pl) then (
          incr bad;
          if !bad <= 10 then Printf.printf "selftest %s: %d bits %x level %b: cc %d cells (s %s), encode %d (s %d)\n" code.name n w level k (S.show cs) (List.length cells) st.s)
        else incr n_ok
      done)
    codes;
  Printf.printf "selftest: %d words agree, %d differ\n" !n_ok !bad;
  exit (if !bad > 0 then 1 else 0)

let () =
  if Array.length Sys.argv = 2 && Sys.argv.(1) = "-selftest" then selftest ();
  let files = List.tl (Array.to_list Sys.argv) in
  if files = [] then (prerr_endline "usage: cc CCERT ..."; exit 2);
  let bad = ref 0 in
  List.iter
    (fun file ->
      let t0 = Unix.gettimeofday () in
      n_queries := 0;
      n_skipped := 0;
      match (try Ok (read_cert file) with Unsup why -> Error why) with
      | Error why -> incr bad; Printf.printf "%-32s UNSUPPORTED %.1f s: %s\n%!" (Filename.basename file) (Unix.gettimeofday () -. t0) why
      | Ok cert ->
      let res =
        (* the instance's core program: its registry name (corec writes it) *)
        let found = Option.map (fun (e : Jscore_boards.Registry.entry) -> (e.make (), e)) (Jscore_boards.Registry.find cert.process) in
        match found with
        | None -> Unsupported ("no core process for " ^ cert.board ^ "." ^ cert.instance)
        | Some (pr, (en : Jscore_boards.Registry.entry)) -> (
            min_period := en.min_period;
            wit_model := None;
            try check_boot file cert pr; check_conds cert pr; prove cert pr with Refute why -> Refuted why)
      in
      let dt = Unix.gettimeofday () -. t0 in
      let name = sp "%s.%s" cert.board cert.instance in
      (match res with
       | Proved (m, n) when !n_skipped > 0 -> incr bad; Printf.printf "%-32s PROVED-SKIPPING %s (%d obligations not checked: not a proof; %d modes, %d paths) %.1f s\n%!" name (String.concat "," skips) !n_skipped m n dt
       | Proved (m, n) -> Printf.printf "%-32s PROVED (functional + timing, unbounded: %d modes, %d paths, %d queries) %.1f s\n%!" name m n !n_queries dt
       | Refuted why -> incr bad; write_wit cert why; Printf.printf "%-32s REFUTED %.1f s: %s\n%!" name dt why
       | Unsupported why -> incr bad; Printf.printf "%-32s UNSUPPORTED %.1f s: %s\n%!" name dt why))
    files;
  exit (if !bad > 0 then 1 else 0)

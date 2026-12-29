(* The frame layer's kit (layer 3a, docs/verification.md): run a DSL
   program's transaction under Irsem (the IR semantics TV also uses) with
   every input symbolic -- the adversary owns every bit the line gives us,
   every host word, every decision (a wait's timeout, a stream word there or
   not, a cut by ~on at any timed point) -- and prove of every path, with
   an SMT solver, that a monitor written from the protocol's standard
   accepts it.

   A monitor sees a path as tokens: the slots of each line (what we drive,
   what we read), our pin drives, waits, host words popped and pushed, and
   how the path ended. It returns a list of (claim, 1-bit term): each claim
   must hold on every path, i.e. pc => term is valid. Monitors use only
   this module and Smt: no compiler, no DSL code. *)
open Protodsl.Ir
module S = Jsverif.Smt
module E = Jsverif.Irsem
module R = Jsverif.Report

type tok =
  | Bit of { line : string; oe : S.t; tx : S.t; rx : S.t }
  | Drv of string * level (* pin name *)
  | Waited of string * bool
  | Popped of string * S.t (* channel name, the word (its width) *)
  | Pushed of string * S.t
  | Avail of string * bool
  | Hunted of string
  | Sampled of string * S.t (* a pin or condition read for a test (pin name) *)
  | Cut (* a ~on fired *)

type ending = Done | Failed of string | Again of string (* back at a machine state: the path's message is complete *) | Other of string

type path = { variant : int; pc : S.t list; toks : tok list; ending : ending; vars : (string * S.t) list; env : S.t list (* the subject's bounds, assumed *) }

type subject = {
  board : string;
  inst : string;
  tx : string; (* transaction *)
  bound : string; (* what the run's bound means *)
  fuel : int;
  cuts : bool; (* explore ~on firings *)
  stop_after : int; (* end a path at a state entry once it has this many host words *)
  stop_states : int list; (* also end a path at an entry to one of these states (the innermost machine's, by index) *)
  stop_at : (string * int) list; (* also end a path at a state entry where this var holds this value (a constant) *)
  restrict : (string * (S.t -> S.t)) list;
      (* the bound on values: var name -> a condition on its value; a fork's
         side where one is false at that point is not explored (an SMT
         check per fork: use it only to cut a run-time count or width) *)
  init : (string * (S.t -> S.t)) list;
  start : (string * int) list; (* vars with a known value when the transaction starts *) (* the bound on a var's value when the transaction starts *)
  env : (tok list -> S.t list) option;
      (* the bound on the environment: conditions on the tokens so far (a
         bus model: what the other nodes send). Prunes forks, and is
         assumed of every path *)
  inputs : (int -> string -> int -> S.t option) option;
      (* fixed inputs, by variant: an input's value by its name ("rx[..]#k",
         "host[..]#k") and width; the subject runs once per variant *)
  bus : (int -> int -> S.t -> S.t -> S.t option) option;
      (* a bus, by variant: a line slot's rx from its index on the line and
         what we drive (oe, tx); one line per subject *)
  variants : int;
  prune : bool; (* drop infeasible fork sides (implied by [restrict], [init] or [env]) *)
}

let subject ?(stop_states = []) ?(stop_at = []) ?(restrict = []) ?(init = []) ?(start = []) ?env ?inputs ?bus ?(variants = 1) ?(prune = false) ?(cuts = false) ~board ~inst ~tx ~bound ~fuel ~stop_after () =
  { board; inst; tx; bound; fuel; cuts; stop_after; stop_states; stop_at; restrict; init; start; env; inputs; bus; variants; prune = prune || restrict <> [] || init <> [] || env <> None }

let boards : (string * Protodsl.Proto.program) list ref = ref []

(* names of the program's pins, channels and errors, from the IR *)
type names = { pin : int -> string; chan : int -> channel; error : int -> string; line_name : string -> string }

let names_of (ir : program) (inst : instance) =
  let pins = Hashtbl.create 8 and chans = Hashtbl.create 8 and lines = Hashtbl.create 4 in
  Jscompile.Target.process_nodes inst.process (fun n ->
      let pin (p : pin) = Hashtbl.replace pins p.pin_id p.pin_name in
      (match n with
      | Drive (p, _) -> pin p
      | Send (l, _) | Receive (l, _, _) ->
          let nm = function Some (p : pin) -> p.pin_name | None -> "-" in
          Hashtbl.replace lines (E.Names.line_key l) (nm l.tx ^ "/" ^ nm l.rx)
      | Pop (c, _) | Push (c, _) -> Hashtbl.replace chans c.chan_id c
      | Stream { ch; into; _ } -> Hashtbl.replace chans ch.chan_id ch; Option.iter (fun (c : channel) -> Hashtbl.replace chans c.chan_id c) into
      | _ -> ()));
  ignore ir;
  { pin = (fun id -> Option.value ~default:(Printf.sprintf "pin%d" id) (Hashtbl.find_opt pins id));
    chan = (fun id -> Hashtbl.find chans id);
    error = string_of_int (* the error type's constructor index *);
    line_name = (fun k -> Option.value ~default:k (Hashtbl.find_opt lines k)) }

let tokens nm (evs : E.ev list) =
  List.concat_map
    (function
      | E.Slot { line; oe; tx; rx } -> [ Bit { line = nm.line_name line; oe; tx; rx } ]
      | E.Drive (p, l) -> [ Drv (nm.pin p, l) ]
      | E.Wait (k, f) -> [ Waited (k, f) ]
      | E.Pop (c, es) ->
          let ch = nm.chan c in
          [ Popped (ch.chan_name, S.extract (S.concat_list (List.rev es)) (ch.chan_width - 1) 0) ]
      | E.Push (c, es) ->
          let ch = nm.chan c in
          [ Pushed (ch.chan_name, S.extract (S.concat_list (List.rev es)) (ch.chan_width - 1) 0) ]
      | E.Avail (c, b) -> [ Avail ((nm.chan c).chan_name, b) ]
      | E.Hunt l -> [ Hunted (nm.line_name l) ]
      | E.Fired _ -> [ Cut ]
      | E.Sample (k, v) ->
          let k = if String.starts_with ~prefix:"pin" k then (match int_of_string_opt (String.sub k 3 (String.length k - 3)) with Some id -> nm.pin id | None -> k) else k in
          [ Sampled (k, v) ]
      | E.Hold | E.Seg _ -> [])
    evs

let show_tok = function
  | Bit { line; oe; tx; rx } -> Printf.sprintf "bit %s oe=%s tx=%s rx=%s" line (S.show oe) (S.show tx) (S.show rx)
  | Drv (p, l) -> Printf.sprintf "drive %s %s" p (match l with Low -> "low" | High -> "high" | Released -> "released")
  | Waited (k, f) -> Printf.sprintf "wait %s %s" k (if f then "fired" else "timeout")
  | Popped (c, v) -> Printf.sprintf "pop %s %s" c (S.show v)
  | Pushed (c, v) -> Printf.sprintf "push %s %s" c (S.show v)
  | Avail (c, b) -> Printf.sprintf "avail %s %b" c b
  | Hunted l -> "hunt " ^ l
  | Cut -> "cut (~on)"
  | Sampled (k, v) -> Printf.sprintf "sample %s %s" k (S.show v)

let show_ending = function Done -> "done" | Failed e -> "fail " ^ e | Again s -> "again at " ^ s | Other s -> s

(* the params of the last subject run: name -> its input symbol *)
let last_params : (string * S.t) list ref = ref []
let param n = match List.assoc_opt n !last_params with Some v -> v | None -> failwith ("frames: no param " ^ n)
let var (p : path) n = match List.assoc_opt n p.vars with Some v -> v | None -> failwith ("frames: no var " ^ n)

(* the solver, shared *)
let solver = lazy (S.Solver.create ())

let debug = Sys.getenv_opt "JS_FRAMES_DEBUG" <> None
let nfeas = ref 0

(* the paths of a subject's transaction *)
let paths (s : subject) : path list * string list (* not covered *) =
  let params = ref [] in
  let prog = match List.assoc_opt s.board !boards with Some p -> p | None -> failwith ("frames: no board " ^ s.board) in
  let ir = Protodsl.Proto.ir prog in
  let inst = match List.find_opt (fun (i : instance) -> i.i_name = s.inst) ir.instances with Some i -> i | None -> failwith ("frames: no instance " ^ s.inst) in
  let nm = names_of ir inst in
  let t = match List.find_opt (fun (t : transaction) -> t.t_name = s.tx) inst.process.transactions with Some t -> t | None -> failwith ("frames: no transaction " ^ s.tx) in
  (* messages so far: host words taken or found missing, words pushed *)
  let host_words st = List.length (List.filter (function E.Pop _ | E.Avail (_, false) -> true | _ -> false) st.E.evs) in
  let pushes st = List.length (List.filter (function E.Push _ -> true | _ -> false) st.E.evs) in
  let o =
    { E.default_oracle with
      cuts = s.cuts;
      (* a path ends at a state entry once it has its messages, or after a
         cut: the state it enters is then entered with every var it reads
         written first (checked by the monitors' tokens), so it is the
         start again -- the induction step the bound leaves *)
      on_state = (fun st _ -> st.E.evs <> [] && (host_words st + pushes st >= s.stop_after || List.exists (function E.Fired _ -> true | _ -> false) st.E.evs)) }
  in
  (* params: symbolic, named after the IR *)
  (* var and result names (params are inputs: param#id) *)
  let var_ids =
    let tbl = Hashtbl.create 8 in
    let rec ex (x : expr) =
      (match x.e with Reg ((Var | Result), n, id) -> Hashtbl.replace tbl n id | Reg (Param, n, id) -> params := (n, S.var (E.Names.param id) x.width) :: !params | _ -> ());
      List.iter ex (Jscompile.Target.sub_exprs x)
    in
    Jscompile.Target.process_nodes inst.process (fun n -> List.iter ex (Jscompile.Target.node_exprs n));
    Hashtbl.fold (fun n id acc -> (n, id) :: acc) tbl []
  in
  last_params := List.sort_uniq compare !params;
  let in_states k = match k with E.Steps body :: E.Mach { states; _ } :: _ -> List.exists (fun (i, b) -> b == body && List.mem i s.stop_states) states | _ -> false in
  let at_value st =
    List.exists
      (fun (n, v) -> match Option.bind (List.assoc_opt n var_ids) (fun id -> E.IM.find_opt id st.E.vars) with Some x -> S.to_int x = Some v | None -> false)
      s.stop_at
  in
  let o = { o with on_state = (fun st k -> o.on_state st k || (st.E.evs <> [] && (in_states k || at_value st))) } in
  let restr st =
    List.map
      (fun (n, f) ->
        match List.assoc_opt n var_ids with
        | Some id -> (match E.IM.find_opt id st.E.vars with Some v -> f v | None -> S.tru)
        | None -> (match List.assoc_opt n !params with Some v -> f v | None -> failwith ("frames: restrict: no var or param " ^ n)))
      s.restrict
  in
  let sv = Lazy.force solver in
  let st0 =
    let ids = List.filter_map (fun (n, v) -> Option.map (fun id -> (id, v)) (List.assoc_opt n var_ids)) s.start in
    if List.length ids <> List.length s.start then failwith "frames: start: no such var";
    let st = E.init ~fuel:s.fuel inst.process in
    { st with E.vars = List.fold_left (fun m (id, v) -> E.IM.add id (S.of_int ~width:(E.IM.find id st.E.widths) v) m) st.E.vars ids }
  in
  let init_c =
    List.map
      (fun (n, f) -> match Option.bind (List.assoc_opt n var_ids) (fun id -> E.IM.find_opt id st0.E.vars) with Some v -> f v | None -> failwith ("frames: init: no var " ^ n))
      s.init
  in
  let env_c evs = match s.env with None -> [] | Some f -> f (tokens nm evs) in
  (* restrictions of params hold of the whole path *)
  let init_c = init_c @ List.filter_map (fun (n, f) -> if List.mem_assoc n var_ids then None else Option.map f (List.assoc_opt n !last_params)) s.restrict in
  let memo = Hashtbl.create 64 in
  (* a side whose condition (or its negation) is already on the path needs no solver *)
  let feasible st = function
    | c :: rest when List.memq c rest -> true
    | c :: rest when List.exists (fun d -> d == S.bnot c || S.bnot d == c) rest -> false
    | pc -> (
        incr nfeas;
        if debug && !nfeas mod 50 = 0 then Printf.eprintf "[frames] %d fork checks, %d events, pc %d\n%!" !nfeas (List.length st.E.evs) (List.length pc);
        let q = pc @ restr st @ init_c @ env_c (List.rev st.E.evs) in
        let key = List.sort_uniq compare (List.map (fun (t : S.t) -> t.id) q) in
        match Hashtbl.find_opt memo key with
        | Some r -> r
        | None ->
            let r = match S.Solver.check sv (S.ands q) with S.Solver.Unsat -> false | _ -> true in
            Hashtbl.replace memo key r;
            r)
  in
  if s.prune then E.feasible := feasible;
  let st = st0 in
  let ps =
    Fun.protect
      ~finally:(fun () -> E.feasible := (fun _ _ -> true); E.input_value := (fun _ _ -> None); E.bus := fun _ _ _ _ -> None)
      (fun () ->
        List.concat_map
          (fun v ->
            (match s.inputs with Some f -> E.input_value := f v | None -> ());
            (match s.bus with Some f -> E.bus := (fun _ k oe tx -> f v k oe tx) | None -> ());
            List.map (fun p -> (v, p)) (E.run_transaction o st t))
          (List.init s.variants Fun.id))
  in
  let not_covered = ref [] in
  let out =
    List.filter_map
      (fun (variant, (p : E.path)) ->
        let ending =
          match p.p_fin with
          | E.Done -> Some Done
          | E.Failed e -> Some (Failed (nm.error e))
          | E.At_state (E.Steps body :: E.Mach { states; _ } :: _) -> (
              (* the state's index (its constructor's), as a string *)
              match List.find_opt (fun (_, b) -> b == body) states with Some (i, _) -> Some (Again (string_of_int i)) | None -> Some (Again "state"))
          | E.At_state _ -> Some (Again "state")
          | E.Bound m -> not_covered := ("bound: " ^ m) :: !not_covered; None
          | E.Unsup m -> not_covered := ("unsupported: " ^ m) :: !not_covered; None
          | E.At_loop _ -> not_covered := "a loop cut" :: !not_covered; None
        in
        Option.map (fun ending -> { variant; pc = p.p_pc; toks = tokens nm p.p_evs; env = init_c @ env_c p.p_evs; ending; vars = List.filter_map (fun (n, id) -> Option.map (fun v -> (n, v)) (E.IM.find_opt id p.p_vars)) var_ids }) ending)
      ps
  in
  (out, List.sort_uniq compare !not_covered)


(* every claim of the monitor on every path: pc => claim valid *)
let check ?(assume = fun (_ : path) -> []) (s : subject) ~(claim : string) (monitor : path -> (string * S.t) list) : R.t =
  let (r, dt) =
    R.time (fun () ->
        let ps, nc = paths s in
        let sv = Lazy.force solver in
        let bad = ref [] and nq = ref 0 in
        let failed = Hashtbl.create 4 in
        List.iter
          (fun (p : path) ->
              List.iter
                (fun (what, c) ->
                  if (not (Hashtbl.mem failed what)) && S.to_bool c <> Some true then (
                    incr nq;
                    match S.Solver.check sv (S.ands (p.pc @ p.env @ assume p @ [ S.bnot c ])) with
                    | S.Solver.Unsat -> ()
                    | S.Solver.Sat m ->
                        let env = S.env_of m in
                        let show_tok' = function
                          | Bit { line; oe; tx; rx } -> Printf.sprintf "bit %s oe=%s tx=%s rx=%s" line (S.show (S.eval env oe)) (S.show (S.eval env tx)) (S.show (S.eval env rx))
                          | Popped (c, v) -> Printf.sprintf "pop %s %s" c (S.show (S.eval env v))
                          | Pushed (c, v) -> Printf.sprintf "push %s %s" c (S.show (S.eval env v))
                          | t -> show_tok t
                        in
                        Hashtbl.replace failed what ();
                        bad :=
                          !bad
                          @ [ Printf.sprintf "%s fails on a path ending %s%s:\n   %s" what (show_ending p.ending)
                                (match !last_params with [] -> "" | ps -> " (" ^ String.concat ", " (List.map (fun (n, v) -> n ^ "=" ^ S.show (S.eval env v)) ps) ^ ")")
                                (String.concat "; " (List.map show_tok' p.toks)) ]
                    | S.Solver.Unknown x -> Hashtbl.replace failed what (); bad := !bad @ [ "solver: " ^ x ]))
                (monitor p))
          ps;
        (List.length ps, !nq, nc, !bad))
  in
  let n, nq, nc, bad = r in
  let status = if bad <> [] then R.Refuted (String.concat "\n" bad) else if nc <> [] then R.Unknown (String.concat "; " nc) else R.Proved in
  { R.layer = "spec"; subject = s.board ^ "/" ^ s.inst ^ "." ^ s.tx; claim; bound = Printf.sprintf "%s; %d paths, %d SMT" s.bound n nq; status; time = dt }

(* a dump of the paths, for writing monitors *)
let dump (s : subject) =
  let ps, nc = paths s in
  List.iteri
    (fun i (p : path) ->
      Printf.printf "path %d (%s; variant %d) pc: %s\n  %s\n" i (show_ending p.ending) p.variant (String.concat " & " (List.map S.show p.pc)) (String.concat "\n  " (List.map show_tok p.toks)))
    ps;
  List.iter (Printf.printf "not covered: %s\n") nc

(* ---------------- Helpers for monitors ---------------- *)

(* an input name's stream ("rx", "host") and index *)
let input_index name =
  match (String.index_opt name '[', String.rindex_opt name '#') with
  | Some i, Some j -> Some (String.sub name 0 i, int_of_string (String.sub name (j + 1) (String.length name - j - 1)))
  | _ -> None

type bit = { oe : S.t; tx : S.t; rx : S.t }
let bits_of l toks = List.filter_map (function Bit { line; oe; tx; rx } when line = l -> Some { oe; tx; rx } | _ -> None) toks
let pops ch toks = List.filter_map (function Popped (c, v) when c = ch -> Some v | _ -> None) toks
let pushes ch toks = List.filter_map (function Pushed (c, v) when c = ch -> Some v | _ -> None) toks

(* the first n of a list, and the rest *)
let rec take n l = if n = 0 then ([], l) else match l with [] -> ([], []) | x :: r -> let a, b = take (n - 1) r in (x :: a, b)
let rec chunk n l = if l = [] then [] else let a, b = take n l in a :: chunk n b

(* a value from wire bits, msb first or lsb first *)
let value ~lsb (bs : S.t list) = S.concat_list (if lsb then List.rev bs else bs)
let all l = S.ands l
let claim_count what a b = (what, S.of_bool (a = b))

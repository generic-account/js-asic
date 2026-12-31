(* The frame layer's tokens and claim checker (layer 3a,
   docs/verification.md): what a monitor sees of a path, whichever
   semantics produced it. The monitors (frames.ml) use only this module
   and Smt: the one definition of each standard. Two producers: the old
   DSL's (Frame_kit, under Irsem: goes with the old DSL at W10c) and the
   core's (Core_frames: Core_interp.Make over an untimed symbolic domain).

   A monitor sees a path as tokens: the slots of each line (what we drive,
   what we read), our pin drives, waits, host words popped and pushed, and
   how the path ended. It returns a list of (claim, 1-bit term): each claim
   must hold on every path, i.e. pc => term is valid. *)
module S = Jsverif.Smt
module R = Jsverif.Report

type level = Low | High | Released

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

(* every claim of the monitor on every path: pc => claim valid *)
let check_paths ?(assume = fun (_ : path) -> []) ~(subject : string) ~(bound : string) (paths : unit -> path list * string list) ~(claim : string) (monitor : path -> (string * S.t) list) : R.t =
  let (r, dt) =
    R.time (fun () ->
        let ps, nc = paths () in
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
  { R.layer = "spec"; subject; claim; bound = Printf.sprintf "%s; %d paths, %d SMT" bound n nq; status; time = dt }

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

(* The interpreter's symbolic domain (docs/studies/certify.md): values and
   times are SMT terms, a branch on a term forks the path (explored by
   re-running the segment with a decision script, each new branch
   pruned when the solver finds its side infeasible), and the outside
   world is inputs: the wire at a cycle, the cycle of the other side's
   edge, a host word and its cycle, a run's length. Names are per
   segment ([ns]) and per input in order, so a re-run of a prefix makes
   the same names. *)
module S = Jsverif.Smt
module SC = Jsverif.Smt_comb
module Ir = Protodsl.Ir

exception Unsup = Protointerp.Interp.Unsupported

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsup s)) fmt
let sp = Printf.sprintf
let tw = 32
let range t = S.ult t (S.of_int ~width:tw (1 lsl 28))

(* ---- the path ---- *)

type path = {
  mutable ns : string;
  mutable script : bool list; (* decisions to replay *)
  mutable taken : bool list; (* this run's decisions, last first *)
  mutable alts : bool list list; (* prefixes still to explore *)
  mutable pc : S.t list; (* branch conditions taken *)
  mutable assume : S.t list; (* the inputs' constraints *)
  mutable obs : (S.t, S.t, S.t, level) Protointerp.Interp.obs list; (* last first *)
  mutable count : (string, int) Hashtbl.t;
  mutable words : (int * int, S.t * S.t) Hashtbl.t;
  mutable solver : S.Solver.s option;
  mutable base : S.t; (* the cut's constraints *)
  mutable world : S.t list; (* the outside world's (host words' times), on every path *)
  mutable delays : string list; (* the run lengths' names, in order *)
}

and level = { en : S.t; hi : S.t }

let p =
  { ns = ""; script = []; taken = []; alts = []; pc = []; assume = []; obs = []; count = Hashtbl.create 8; words = Hashtbl.create 8; solver = None; base = S.tru; world = []; delays = [] }

let fresh_name base =
  let k = Option.value ~default:0 (Hashtbl.find_opt p.count base) in
  Hashtbl.replace p.count base (k + 1);
  sp "%s%s#%d" p.ns base k

let feasible c =
  match p.solver with
  | None -> true
  | Some s -> ( match S.Solver.check s (S.ands ((c :: p.base :: p.pc) @ p.assume @ p.world)) with S.Solver.Unsat -> false | _ -> true)

let choose c =
  match p.script with
  | b :: r ->
      p.script <- r;
      p.taken <- b :: p.taken;
      p.pc <- (if b then c else S.bnot c) :: p.pc;
      b
  | [] ->
      if Sys.getenv_opt "CV_TRACE" = Some "2" then Printf.eprintf "    decide %s\n%!" (let x = S.show c in String.sub x 0 (min 300 (String.length x)));
      let t = feasible c and f = feasible (S.bnot c) in
      if Sys.getenv_opt "CV_TRACE" = Some "2" then Printf.eprintf "    -> %b %b\n%!" t f;
      let b =
        match (t, f) with
        | true, true ->
            p.alts <- List.rev (false :: p.taken) :: p.alts;
            true
        | true, false -> true
        | false, true -> false
        | false, false -> true (* the path is infeasible already: any *)
      in
      p.taken <- b :: p.taken;
      p.pc <- (if b then c else S.bnot c) :: p.pc;
      b

(* ---- the domain ---- *)

let symbolic = true

module V = SC

type bit = S.t

let of_bool = S.of_bool
let bnot = S.bnot
let band = S.band
let bor = S.bor
let bxor = S.xor
let decide c = match S.to_bool c with Some b -> b | None -> choose c
let bit_of_v (v : S.t) = if v.width = 1 then v else S.bnot (S.eq v (S.zero v.width))
let v_of_bit b = b
let int_of_v v = match S.to_int v with Some n -> n | None -> unsup "a run-time count or index (%s)" (S.show v)

type time = S.t

let tc n = S.of_int ~width:tw n
let int_of_time t = match S.to_int t with Some n -> n | None -> unsup "a cycle number of a symbolic time"
let tadd = S.add
let tsub = S.sub

let tmul t k =
  if k = 0 then tc 0
  else
    let rec go acc n = if n = 1 then acc else go (S.add acc t) (n - 1) in
    go t k

let tdiv t k =
  match S.to_int t with
  | Some n -> tc (n / k)
  | None ->
      let rec lg n = if n = 1 then 0 else if n land 1 = 0 then 1 + lg (n lsr 1) else unsup "a time divided by %d" k in
      let s = lg k in
      if s = 0 then t else S.zext (S.extract t (tw - 1) s) tw

(* signed, as the concrete domain's ints (a fresh grid's scan is the
   cycle before its start: -1 at cycle 0) *)
let bias t = S.add t (S.of_int ~width:tw (1 lsl (tw - 1)))
let tlt a b = S.ult (bias a) (bias b)
let tle a b = S.ule (bias a) (bias b)
let teq = S.eq
let tmax a b = S.ite (tlt a b) b a
let tmin a b = S.ite (tlt a b) a b
let time_of_v (v : S.t) = if v.width <= 24 then S.zext v tw else unsup "a run-time length of %d bits" v.width
let v_of_time w t = if w <= tw then S.extract t (w - 1) 0 else S.zext t w


let lv = function Ir.High -> { en = S.tru; hi = S.tru } | Low -> { en = S.tru; hi = S.fls } | Released -> { en = S.fls; hi = S.fls }
let lv_bit b = { en = S.tru; hi = b }
let lv_is l = function Ir.High -> S.band l.en l.hi | Low -> S.band l.en (S.bnot l.hi) | Released -> S.bnot l.en
let lv_flip l = { l with hi = S.band l.en (S.bnot l.hi) }
let lv_od l = { en = S.band l.en (S.bnot l.hi); hi = S.fls }
let lv_ir l = if decide (S.bnot l.en) then Ir.Released else if decide l.hi then Ir.High else Ir.Low
let log o = p.obs <- o :: p.obs
let pin_key (q : Ir.pin) = sp "pin%d" q.pin_id
let read q _ = S.var (fresh_name ("rd." ^ pin_key q)) 1

let edge q _ ~from =
  let t = S.var (fresh_name ("edge." ^ pin_key q)) tw in
  p.assume <- range t :: S.ule from t :: p.assume;
  t

(* names shared with the ISA side (cv's POP): host[c]#k, hpush[c]#k *)
let host_word (ch : Ir.channel) k =
  match Hashtbl.find_opt p.words (ch.chan_id, k) with
  | Some w -> w
  | None ->
      if ch.chan_width > 16 then unsup "a host word over 16 bits";
      let v = S.extract (S.var (sp "%shost[%d]#%d" p.ns ch.chan_id k) 16) (ch.chan_width - 1) 0 in
      let t = S.var (sp "%shpush[%d]#%d" p.ns ch.chan_id k) tw in
      (* a FIFO: the words come in order *)
      (match Hashtbl.find_opt p.words (ch.chan_id, k - 1) with Some (_, t') -> p.world <- S.ule t' t :: p.world | None -> ());
      p.world <- range t :: p.world;
      Hashtbl.replace p.words (ch.chan_id, k) (v, t);
      (v, t)

let delay () =
  let n = fresh_name "delay" in
  p.delays <- p.delays @ [ n ];
  let t = S.var n tw in
  p.assume <- S.ult t (S.of_int ~width:tw (1 lsl 30)) :: p.assume;
  t

(* ---- the exploration ---- *)

let reset ns script =
  p.ns <- ns;
  p.script <- script;
  p.taken <- [];
  p.pc <- [];
  p.assume <- [];
  p.obs <- [];
  p.delays <- [];
  Hashtbl.reset p.count;
  Hashtbl.reset p.words

(* every path of [run] (re-run per decision prefix), each with [f]'s
   result taken at its end *)
let explore ?(max_paths = 2000) ?(base = S.tru) solver ns (run : unit -> 'a) =
  p.solver <- Some solver;
  p.base <- base;
  p.world <- [];
  p.alts <- [];
  let out = ref [] and n = ref 0 in
  let rec go script =
    incr n;
    if !n > max_paths then unsup "more than %d IR paths" max_paths;
    reset ns script;
    let r = run () in
    if Sys.getenv_opt "CV_TRACE" = Some "1" then Printf.eprintf "  IR path %d: %d decisions, %d events\n%!" !n (List.length p.taken) (List.length p.obs);
    out := (r, List.rev p.obs, p.pc, p.assume, p.delays) :: !out;
    match p.alts with
    | a :: rest ->
        p.alts <- rest;
        go a
    | [] -> ()
  in
  go [];
  p.solver <- None;
  (List.rev !out, S.ands (List.sort_uniq compare p.world))

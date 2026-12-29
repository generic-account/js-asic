(* The fuzzer's own program form: a small, fixed-declaration subset of the
   DSL (dsl/src/proto.mli), as plain data so that it can be generated,
   printed as DSL text and shrunk. [Build] turns it into Proto values (the
   checker runs there); [Show] prints it as a DSL file. *)

type ex =
  | R of string (* a var, param or result *)
  | K of int * int (* width, value *)
  | Op2 of string * ex * ex (* "&:" "|:" "^:" "+:" "-:" *)
  | Cmp of string * ex * ex (* "==:" "<>:" "<:" ">:" "<=:" ">=:" : 1 bit *)
  | Not of ex
  | Sel of ex * int * int (* hi, lo *)
  | Cat of ex list (* MSB first *)
  | Mux2 of ex * ex * ex (* 1-bit selector, then (1), else (0): Hardcaml's mux2 s a b = s ? a : b *)
  | Mux of ex * ex list
  | Sh of string * ex * int (* "sll" / "srl" by a constant *)
  | Lsh of string * ex * ex (* log_shift *)
  | Ures of ex * int
  | Is of string * bool (* pin, high *)
  | Rises of string
  | Falls of string
  | Has_data of string
  | Stable of ex * int (* a watched condition held this many cycles *)

type lvl = Lo | Hi | Rel

type item =
  | Field of string * int option (* var or param; a constant ~bits *)
  | Reserved of ex
  | Expect of ex * step list
  | Ibranch of ex * item list * item list
  | Crc of { cw : int; poly : int; init : int; ok : string option; over : item list }
  | Chars of { parity : [ `Even | `Odd ] option; stop : int; cok : string option; celse : step list option; cover : item list }
  | Stuffed of { after : int; selse : step list option; sover : item list }
  | Skip of int
  | Stream of string * int (* channel, words *)
  | Monitored of item list * step list (* read back; else_ *)

and step =
  | Assign of string list * ex (* one destination, or a concatenation (MSB first) *)
  | Push of string * ex
  | Pop of string * string (* channel, var *)
  | Hold of int
  | Drive of string * lvl
  | Branch of ex * step list * step list
  | Wait of ex * (int * step list) option (* condition; timeout and its steps *)
  | Send of string * item list
  | Receive of string * item list
  | Hunt of string * ex * item list (* receive ~hunt:pattern *)
  | Fail of int
  | Goto of int
  | Machine of { start : int; states : (int * step list) list; on : (ex * int) list }

type pin_kind = Pin_in | Pin_out | Pin_od
type reg_kind = Var | Param | Result

(* [clk]: a clock pin: (pin, false) we clock it (clocked, sample on the
   rise, [period] / 2 each phase), (pin, true) the other side does
   (clocked_by, min_period [period]); None: a period line *)
type line = { lname : string; tx : string option; rx : string option; period : int; lsb : bool; coding : [ `Nrz | `Nrzi | `Manchester ]; clk : (string * bool) option }

(* One process, one transaction each (t0), placed once. *)
type proc = { pname : string; body : step list }

type host = { writes : (string * int) list; pushes : (string * int list) list }

type prog = { procs : proc list; lines : line list; host : host }

(* ---------------- The fixed declarations ---------------- *)

(* pins: name, kind, physical pin (Ir index: ui 0..7, uo 8..15, uio 16..23) *)
let pins = [ ("o0", Pin_out, 8); ("o1", Pin_out, 9); ("o2", Pin_out, 10); ("i0", Pin_in, 0); ("i1", Pin_in, 1); ("i2", Pin_in, 2); ("io", Pin_od, 16) ]

let regs =
  [ ("a", Var, 8); ("b", Var, 8); ("c", Var, 16); ("d", Var, 4); ("f", Var, 1); ("g", Var, 1); ("n", Var, 3);
    ("p", Param, 8); ("q", Param, 16); ("r", Result, 16);
    (* the receiver's (pair mode) *)
    ("ra", Var, 8); ("rb", Var, 8); ("rc", Var, 16); ("rd", Var, 4); ("rf", Var, 1); ("rg", Var, 1); ("rn", Var, 3);
    ("rk", Var, 1); ("rh", Var, 1); ("rr", Result, 16) ]

(* channels: name, to_host, width *)
let chans = [ ("out", true, 16); ("inq", false, 8); ("rout", true, 16); ("rin", true, 8) ]

let reg_width n = match List.find_opt (fun (m, _, _) -> m = n) regs with Some (_, _, w) -> w | None -> invalid_arg ("reg " ^ n)
let reg_kind n = match List.find_opt (fun (m, _, _) -> m = n) regs with Some (_, k, _) -> k | None -> invalid_arg ("reg " ^ n)

let rec width = function
  | R n -> reg_width n
  | K (w, _) -> w
  | Op2 (_, a, _) -> width a
  | Cmp _ | Is _ | Rises _ | Falls _ | Has_data _ | Stable _ -> 1
  | Not a -> width a
  | Sel (_, hi, lo) -> hi - lo + 1
  | Cat l -> List.fold_left (fun s x -> s + width x) 0 l
  | Mux2 (_, a, _) -> width a
  | Mux (_, l) -> width (List.hd l)
  | Sh (_, a, _) | Lsh (_, a, _) -> width a
  | Ures (_, w) -> w

let rec item_bits = function
  | Field (x, Some k) -> Some (min k (reg_width x))
  | Field (x, None) -> Some (reg_width x)
  | Reserved e | Expect (e, _) -> Some (width e)
  | Ibranch _ -> None
  | Crc { cw; over; _ } -> Option.map (( + ) cw) (items_bits over)
  | Chars _ -> None
  | Stuffed { sover; _ } -> items_bits sover
  | Skip k -> Some k
  | Stream (c, k) -> Some (k * List.assoc c (List.map (fun (n, _, w) -> (n, w)) chans))
  | Monitored (l, _) -> items_bits l

and items_bits l = List.fold_left (fun acc i -> match (acc, item_bits i) with Some a, Some b -> Some (a + b) | _ -> None) (Some 0) l

(* the pins a process uses *)
let rec ex_pins = function
  | Is (p, _) | Rises p | Falls p -> [ p ]
  | R _ | K _ | Has_data _ -> []
  | Op2 (_, a, b) | Cmp (_, a, b) | Lsh (_, a, b) -> ex_pins a @ ex_pins b
  | Not a | Sel (a, _, _) | Sh (_, a, _) | Ures (a, _) | Stable (a, _) -> ex_pins a
  | Cat l -> List.concat_map ex_pins l
  | Mux2 (s, a, b) -> ex_pins s @ ex_pins a @ ex_pins b
  | Mux (s, l) -> ex_pins s @ List.concat_map ex_pins l

let rec step_pins lines s =
  let line l = let l = List.find (fun x -> x.lname = l) lines in Option.to_list l.tx @ Option.to_list l.rx @ Option.to_list (Option.map fst l.clk) in
  match s with
  | Assign (_, e) | Push (_, e) -> ex_pins e
  | Pop _ | Hold _ | Fail _ | Goto _ -> []
  | Drive (p, _) -> [ p ]
  | Branch (c, a, b) -> ex_pins c @ steps_pins lines a @ steps_pins lines b
  | Wait (c, t) -> ex_pins c @ (match t with Some (_, l) -> steps_pins lines l | None -> [])
  | Send (l, items) | Receive (l, items) | Hunt (l, _, items) -> line l @ items_pins lines items
  | Machine { states; on; _ } -> List.concat_map (fun (_, l) -> steps_pins lines l) states @ List.concat_map (fun (c, _) -> ex_pins c) on

and steps_pins lines l = List.concat_map (step_pins lines) l

and items_pins lines l =
  List.concat_map
    (function
      | Expect (_, l) -> steps_pins lines l
      | Ibranch (c, a, b) -> ex_pins c @ items_pins lines a @ items_pins lines b
      | Crc { over; _ } -> items_pins lines over
      | Chars { cover; celse; _ } -> items_pins lines cover @ (match celse with Some l -> steps_pins lines l | None -> [])
      | Stuffed { sover; selse; _ } -> items_pins lines sover @ (match selse with Some l -> steps_pins lines l | None -> [])
      | Monitored (o, e) -> items_pins lines o @ steps_pins lines e
      | _ -> [])
    l

let proc_pins lines p = List.sort_uniq compare (steps_pins lines p.body)

let rec count_steps l =
  List.fold_left
    (fun n s ->
      n + 1
      +
      match s with
      | Branch (_, a, b) -> count_steps a + count_steps b
      | Wait (_, Some (_, l)) -> count_steps l
      | Machine { states; _ } -> List.fold_left (fun m (_, l) -> m + count_steps l) 0 states
      | Send (_, it) | Receive (_, it) | Hunt (_, _, it) -> List.length it
      | _ -> 0)
    0 l

(* ---------------- Unreachable machine states ---------------- *)

(* The DSL builds only the states a machine reaches (Proto.machine), so a
   pin or FIFO used only in another is not used: drop those states. *)
let rec gotos l =
  List.concat_map
    (function
      | Goto k -> [ k ]
      | Branch (_, a, b) -> gotos a @ gotos b
      | Wait (_, Some (_, l)) -> gotos l
      | Send (_, it) | Receive (_, it) | Hunt (_, _, it) -> item_gotos it
      | _ -> [])
    l

and item_gotos l =
  List.concat_map
    (function
      | Expect (_, l) -> gotos l
      | Ibranch (_, a, b) -> item_gotos a @ item_gotos b
      | Crc { over; _ } -> item_gotos over
      | Chars { cover; celse; _ } -> item_gotos cover @ (match celse with Some l -> gotos l | None -> [])
      | Stuffed { sover; selse; _ } -> item_gotos sover @ (match selse with Some l -> gotos l | None -> [])
      | Monitored (o, e) -> item_gotos o @ gotos e
      | _ -> [])
    l

let rec prune l = List.map prune_step l

and prune_step = function
  | Branch (c, a, b) -> Branch (c, prune a, prune b)
  | Wait (c, Some (t, l)) -> Wait (c, Some (t, prune l))
  | Machine { start; states; on } ->
      let rec reach seen = function
        | [] -> seen
        | k :: rest ->
            if List.mem k seen || not (List.mem_assoc k states) then reach seen rest
            else reach (k :: seen) (gotos (List.assoc k states) @ rest)
      in
      let r = reach [] (start :: List.map snd on) in
      Machine { start; on; states = List.filter_map (fun (k, b) -> if List.mem k r then Some (k, prune b) else None) states }
  | s -> s

let prune_prog p = { p with procs = List.map (fun pc -> { pc with body = prune pc.body }) p.procs }

(* One process instance on its engine: the engine's parameters, its local
   pins, channels, registers and flags (allocation), and the tables the
   words refer to, filled as the lowering meets what they hold (line slots,
   contexts, CRC configurations, slots, stables, copies, own registers). *)
open Protodsl
open Ir
module I = Js_asic.Isa

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt
let chunks w = (w + 15) / 16

(* ---------------- Walking the IR ---------------- *)

let rec time_exprs = function Cycles _ -> [] | Cycles_of (x, b) -> x :: Option.fold ~none:[] ~some:time_exprs b

let sub_exprs x =
  match x.e with
  | Op (_, l) | Concat l -> l
  | Mux (s, l) | Shift (s, l) -> s :: l
  | Select (a, _, _) -> [ a ]
  | Stable (c, t) -> c :: time_exprs t
  | Has_data (_, w) | Has_room (_, w) -> [ w ]
  | Index (_, i) -> [ i ]
  | _ -> []

let rec iter_expr f x =
  f x;
  List.iter (iter_expr f) (sub_exprs x)

let timing_times = function
  | Period { bit; sample; resync } -> bit :: (Option.to_list sample @ Option.to_list resync)
  | Clocked { t_low; t_high; t_hold; _ } -> [ t_low; t_high; t_hold ]
  | Clocked_by { t_hold; min_period; _ } -> [ t_hold; min_period ]
  | Pulses { zero; one; read } -> Option.to_list read @ List.map snd (zero @ one)
  | Symbols { zero; one; others; read; _ } -> Option.to_list read @ List.map snd (zero @ one @ List.concat others)

(* The lists of nodes directly inside a node (proto.ml's [arms]). *)
let arms = function
  | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
  | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
  | Stream { else_ = Some l; _ } -> [ l ]
  | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
  | Monitored { over; else_ } -> [ over; else_ ]
  | Arbitration { over; _ } -> [ over ]
  | Branch (_, a, b) -> [ a; b ]
  | Send (_, f) | Receive (_, None, f) -> [ f ]
  | Machine { states; _ } -> List.map snd states
  (* IR version 2 *)
  | Raw { else_ = Some l; _ } | Sym { else_ = Some l; _ } | Acc_check { else_ = Some l; _ } -> [ l ]
  | Coded { over; else_ } -> [ over; else_ ]
  | Feed { over; _ } -> [ over ]
  | Timed { step; else_; _ } -> [ [ step ]; else_ ]
  | Repeat { body; _ } -> [ body ]
  | _ -> []

let node_exprs = function
  | Field { x; bits; into; _ } -> (x :: Option.to_list bits) @ Option.to_list into
  | Expect (c, _) | Reserved c | Skip c -> [ c ]
  | Stream { words; until; count; _ } -> Option.to_list words @ Option.to_list until @ Option.to_list count
  | Crc { ok; _ } | Chars { ok; _ } -> Option.to_list ok
  | Stuffed { value; _ } -> Option.to_list value
  | Arbitration { won; _ } -> [ won ]
  | Branch (c, _, _) -> [ c ]
  | Send (l, _) -> List.concat_map time_exprs (timing_times l.timing)
  | Receive (l, h, _) ->
      List.concat_map time_exprs (timing_times l.timing)
      @ Option.fold ~none:[] ~some:(fun h -> h.pattern :: Option.to_list h.within) h
  | Assign (d, x) -> [ d; x ]
  | Hold t -> time_exprs t
  | Wait (c, t, el, _) -> (c :: Option.fold ~none:[] ~some:time_exprs t) @ Option.to_list el
  | Machine { on; _ } -> List.map fst on
  | Pop (_, x) | Push (_, x) -> [ x ]
  | Drive _ | Fail _ | Goto _ | By_receiver _ | Monitored _ -> []
  (* IR version 2 *)
  | Park c -> [ c ]
  | Sym { into; _ } -> Option.to_list into
  | Acc_check { acc; ok; _ } -> acc.reg :: Option.to_list ok
  | Feed { acc; _ } -> [ acc.reg ]
  | Timed { on_edge; _ } -> Option.to_list on_edge
  | Peek (_, d, i) -> [ d; i ]
  | Store (_, i, v) -> [ i; v ]
  | Repeat { count; index; _ } -> count :: Option.to_list index
  | Raw _ | Coded _ | Commit _ -> []

let rec iter_node f n =
  f n;
  List.iter (List.iter (iter_node f)) (arms n)

let process_nodes (p : process) f = List.iter (fun (t : transaction) -> List.iter (iter_node f) t.body) p.transactions

(* ---------------- Lines (proto.ml same_line) ---------------- *)

let members (p : pin) = match p.kind with Lanes pins -> pins | _ -> [ p ]

let same_line (a : line) (b : line) =
  let wires = Option.map (fun p -> List.map (fun (q : pin) -> q.pin_id) (members p)) in
  wires a.tx = wires b.tx && wires a.rx = wires b.rx && a.timing = b.timing && a.idle = b.idle && a.bit_order = b.bit_order && a.inverted = b.inverted (* lx-alpha *)
  && a.coding = b.coding

let lanes_of (l : line) = List.fold_left (fun m p -> max m (List.length (members p))) 1 (List.filter_map Fun.id [ l.tx; l.rx ])

(* ---------------- The environment of one instance ---------------- *)

type place = Rf of int (* the value's first RF word *) | Fl of int (* a flag *)

type reg_info = { kind : reg; name : string; id : int; rwidth : int; place : place }

(* A run-time length's register words, as the bit unit and the timers read them. *)
type own = { expr : expr; at : int (* first RF word *) }

type env = {
  p : I.params;
  cls_name : string;
  inst : instance;
  pins : pin array; (* local pin i *)
  pin_ix : (int, int) Hashtbl.t;
  phys : (int * phys) list; (* local pin -> physical pin *)
  regs : (int, reg_info) Hashtbl.t; (* by reg id *)
  reg_list : reg_info list; (* allocation order *)
  owns : own list; (* run-time lengths and ~within that are expressions, with their registers *)
  temps : int * int; (* RF temp words (an even pair) *)
  ftemps : int * int; (* flag temps *)
  rf_used : int;
  flags_used : int;
  (* tables, filled as met *)
  mutable chans : channel list; (* index order *)
  mutable lines : line list;
  mutable crcs : (int * int * int * int) list; (* width, poly, init, xor_out (width > 1) *)
  mutable slots : (expr * I.source list * int) list; (* condition, inputs, LUT16 *)
  mutable stables : (expr * I.cond * time) list; (* the stable, its input, its length *)
  mutable copies : expr list; (* run-time lengths copied: each one CP word per 16 bits, in order *)
  mutable thresholds : (int * expr) list; (* channel index, ~words other than 1 *)
}

let reg_of env id = match Hashtbl.find_opt env.regs id with Some r -> r | None -> unsupported "register id %d not allocated" id
let local_pin env (p : pin) = match Hashtbl.find_opt env.pin_ix p.pin_id with Some i -> i | None -> unsupported "pin %s is not placed" p.pin_name

let index_of what eq l x =
  let rec go i = function [] -> None | y :: r -> if eq x y then Some i else go (i + 1) r in
  ignore what;
  go 0 l

(* Add [x] to a table (at its end) unless an equal one is there; its index. *)
let intern get set eq x =
  match index_of "" eq (get ()) x with
  | Some i -> i
  | None ->
      set (get () @ [ x ]);
      List.length (get ()) - 1

let chan env (c : channel) =
  intern (fun () -> env.chans) (fun l -> env.chans <- l) (fun (a : channel) (b : channel) -> a.chan_id = b.chan_id) c

let line_slot env l = intern (fun () -> env.lines) (fun x -> env.lines <- x) same_line l

let crc_config env k = intern (fun () -> env.crcs) (fun x -> env.crcs <- x) ( = ) k

(* ---------------- Allocation ---------------- *)

let is_bare x = match x.e with Reg _ -> true | _ -> false

let const_value x = match x.e with Const b when String.length b < 62 -> Some (int_of_string ("0b" ^ b)) | _ -> None

(* What the checker gives own register words (proto.ml uses_of: [copied]
   and ~within): run-time line lengths, stable lengths and thresholds that
   are expressions, a ~within that is an expression or a constant past
   Chip.within_constant. *)
let own_exprs (p : process) =
  let l = ref [] in
  let add x = if not (List.mem x !l) then l := !l @ [ x ] in
  let length x = if not (is_bare x) then add x in
  process_nodes p (fun n ->
      (match n with
      | Send (ln, _) | Receive (ln, _, _) ->
          List.iter (function Cycles_of (x, _) -> length x | Cycles _ -> ()) (match ln.timing with Period { bit; _ } -> [ bit ] | Clocked { t_low; t_high; _ } -> [ t_low; t_high ] | _ -> [])
      | _ -> ());
      (match n with
      | Receive (_, Some { within = Some w; _ }, _) -> (
          match const_value w with Some k -> if k > Chip.within_constant then add w | None -> if not (is_bare w) then add w)
      | _ -> ());
      List.iter
        (iter_expr (fun x ->
             match x.e with
             | Stable (_, Cycles_of (y, _)) -> length y
             | (Has_data (_, w) | Has_room (_, w)) when not (match w.e with Const _ -> true | _ -> false) -> length w
             | _ -> ()))
        (node_exprs n));
  !l

(* Local pins: the placed ones, each lanes group consecutive in lane order
   (isa.ml LN: TX / RX first of LN+1). *)
let local_pins (inst : instance) =
  let placed = List.map fst inst.pins in
  let groups = ref [] in
  process_nodes inst.process (function
    | Send (l, _) | Receive (l, _, _) ->
        List.iter
          (function Some ({ kind = Lanes ms; _ } : pin) -> groups := List.map (fun (q : pin) -> q.pin_id) ms :: !groups | _ -> ())
          [ l.tx; l.rx ]
    | _ -> ());
  let next = Hashtbl.create 8 and prev = Hashtbl.create 8 in
  List.iter
    (fun g ->
      let rec go = function
        | a :: (b :: _ as r) ->
            Hashtbl.replace next a b;
            Hashtbl.replace prev b a;
            go r
        | _ -> ()
      in
      go g)
    !groups;
  let order = ref [] in
  let add id = if not (List.mem id !order) then order := !order @ [ id ] in
  List.iter
    (fun (p : pin) ->
      if (not (Hashtbl.mem prev p.pin_id)) && Hashtbl.mem next p.pin_id then
        let rec chain id =
          add id;
          match Hashtbl.find_opt next id with Some n -> chain n | None -> ()
        in
        chain p.pin_id)
    placed;
  List.iter (fun (p : pin) -> add p.pin_id) placed;
  List.map (fun id -> List.find (fun (p : pin) -> p.pin_id = id) placed) !order

let create (prog : program) (inst : instance) =
  let cls_name = List.assoc inst.i_name prog.placed in
  let cls = match List.find_opt (fun (c : I.cls) -> c.name = cls_name) I.classes with Some c -> c | None -> unsupported "engine class %s: none in isa.ml" cls_name in
  let p = I.of_class cls in
  let pins = Array.of_list (local_pins inst) in
  if Array.length pins > p.pins then unsupported "%d local pins; the engine has %d" (Array.length pins) p.pins;
  let pin_ix = Hashtbl.create 8 in
  Array.iteri (fun i (q : pin) -> Hashtbl.replace pin_ix q.pin_id i) pins;
  let phys = Array.to_list (Array.mapi (fun i (q : pin) -> (i, List.assq q inst.pins)) pins) in
  (* the registers, in order of first use *)
  let seen = Hashtbl.create 32 and order = ref [] in
  process_nodes inst.process (fun n ->
      List.iter
        (iter_expr (fun x ->
             match x.e with
             | Reg (k, name, id) when not (Hashtbl.mem seen id) ->
                 Hashtbl.replace seen id ();
                 order := (k, name, id, x.width) :: !order
             | _ -> ()))
        (node_exprs n));
  let order = List.rev !order in
  let flags1, words = List.partition (fun (_, _, _, w) -> w = 1) order in
  let owns_e = own_exprs inst.process in
  (* RF: values of two words first, at even words; then the rest; then
     own registers; the temps an even pair *)
  let next = ref 0 in
  let taken = Hashtbl.create 32 in
  let free_at i n = List.for_all (fun k -> not (Hashtbl.mem taken k)) (List.init n (fun j -> i + j)) in
  let place_words n ~even =
    let rec find i = if free_at i n && ((not even) || i land 1 = 0) then i else find (i + 1) in
    let i = find 0 in
    List.iter (fun k -> Hashtbl.replace taken k ()) (List.init n (fun j -> i + j));
    next := max !next (i + n);
    i
  in
  let temps = place_words 2 ~even:true in
  let regs = Hashtbl.create 32 in
  let infos = ref [] in
  let pairs, others = List.partition (fun (_, _, _, w) -> chunks w = 2) words in
  List.iter
    (fun (kind, name, id, width) ->
      let at = place_words (chunks width) ~even:(chunks width = 2) in
      let r = { kind; name; id; rwidth = width; place = Rf at } in
      Hashtbl.replace regs id r;
      infos := r :: !infos)
    (pairs @ others);
  let owns = List.map (fun x -> { expr = x; at = place_words (chunks x.width) ~even:(chunks x.width = 2) }) owns_e in
  List.iteri
    (fun i (kind, name, id, width) ->
      let r = { kind; name; id; rwidth = width; place = Fl i } in
      Hashtbl.replace regs id r;
      infos := r :: !infos)
    flags1;
  let nf = List.length flags1 in
  let env =
    {
      p;
      cls_name;
      inst;
      pins;
      pin_ix;
      phys;
      regs;
      reg_list = List.rev !infos;
      owns;
      temps = (temps, temps + 1);
      ftemps = (nf, nf + 1);
      rf_used = !next;
      flags_used = nf + 2;
      chans = [];
      lines = [];
      crcs = [];
      slots = [];
      stables = [];
      copies = [];
      thresholds = [];
    }
  in
  if env.rf_used > p.rf_words then unsupported "%d RF words; the engine has %d" env.rf_used p.rf_words;
  if env.flags_used > p.flags then unsupported "%d flags; the engine has %d" env.flags_used p.flags;
  (* channels in order of first use *)
  process_nodes inst.process (fun n ->
      (match n with
      | Pop (c, _) | Push (c, _) -> ignore (chan env c)
      | Stream { ch; into; _ } ->
          ignore (chan env ch);
          Option.iter (fun c -> ignore (chan env c)) into
      | _ -> ());
      List.iter (iter_expr (fun x -> match x.e with Has_data (c, _) | Has_room (c, _) -> ignore (chan env c) | _ -> ())) (node_exprs n));
  if List.length env.chans > p.channels then unsupported "%d channels; the engine has %d" (List.length env.chans) p.channels;
  env

(* The RF words of a multi-bit register, low first. *)
let words_of env id =
  match (reg_of env id).place with
  | Rf at -> List.init (chunks (reg_of env id).rwidth) (fun k -> I.R (at + k))
  | Fl _ -> unsupported "register %s is a flag" (reg_of env id).name

let flag_of env id = match (reg_of env id).place with Fl f -> f | Rf _ -> unsupported "register %s is not a flag" (reg_of env id).name

let own_of env x = List.find_opt (fun o -> o.expr = x) env.owns

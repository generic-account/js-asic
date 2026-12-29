(* IR walks shared by the barrel back end (barrel_lower.ml) and verif:
   sub-expressions, node arms and expressions, lines, small constants. *)
open Protodsl
open Ir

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

(* A constant's value, if it fits an int. *)
let const_value x = match x.e with Const b when String.length b < 62 -> Some (int_of_string ("0b" ^ b)) | _ -> None

(* How the e2e comparators compare each pin of a program (Trace.rule):
   - a clock the chip drives (an old line's [Clocked] timing; a core
     line's [Clock_out]): [Clock], its intervals by Core.Window.interval
     (they may only stretch, within the line's [stretch]; an old line has
     no bound: None); its data pins [Data], at its sample edges (the
     owner's pause rule, docs/arch.md section 4);
   - every other pin [Edges], with the harness's slack from the line's
     bit time ([tolerances]: the synchroniser's and the run's phase; a gap
     between frames, longer than [gap], is a target's run length).
   Moved here from dsl/src/trace.ml (r5 W8): the comparator has no rule of
   its own, the harness derives them from the program. *)
open Protodsl

let rec time_cycles (x : Ir.time) = match x with Ir.Cycles n -> Some n | Cycles_of (_, Some lo) -> time_cycles lo | Cycles_of (_, None) -> None

let phys = function Ir.Ui i -> i | Uo i -> 8 + i | Uio i -> 16 + i

(* each line of each instance: [f inst pin_of line] (pin_of: a pin's
   chip index, a lanes pin's lanes too) *)
let iter_lines (prog : Ir.program) f =
  List.iter
    (fun (inst : Ir.instance) ->
      let tbl = Hashtbl.create 8 in
      List.iter
        (fun ((p : Ir.pin), ph) ->
          let i = phys ph in
          Hashtbl.replace tbl p.pin_id i;
          match p.kind with Lanes l -> List.iteri (fun k (q : Ir.pin) -> Hashtbl.replace tbl q.pin_id (i + k + 1)) l | _ -> ())
        inst.pins;
      let pin_of (p : Ir.pin) = Hashtbl.find_opt tbl p.pin_id in
      let line = f inst pin_of in
      let rec node (n : Ir.node) =
        match n with
        | Send (l, items) | Receive (l, _, items) -> line l; List.iter node items
        | Expect (_, l) -> List.iter node l
        | Crc { over; _ } | By_receiver over | Arbitration { over; _ } -> List.iter node over
        | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> List.iter node over; Option.iter (List.iter node) else_
        | Monitored { over; else_ } -> List.iter node over; List.iter node else_
        | Branch (_, a, b) -> List.iter node a; List.iter node b
        | Wait (_, _, _, l) -> List.iter node l
        | Machine { states; _ } -> List.iter (fun (_, l) -> List.iter node l) states
        | Stream { else_; _ } -> Option.iter (List.iter node) else_
        | Timed { step; else_; _ } -> node step; List.iter node else_ (* lx-timing *)
        | _ -> ()
      in
      List.iter (fun (t : Ir.transaction) -> List.iter node t.body) inst.process.transactions)
    prog.instances

let pins_of = function None -> [] | Some (p : Ir.pin) -> ( match p.kind with Lanes l -> p :: l | _ -> [ p ])

(* each pin's longest bit time over the lines on it (None: none known) *)
let bit_times (prog : Ir.program) =
  let tbl = Hashtbl.create 16 in
  let add pin c = match c with Some c -> Hashtbl.replace tbl pin (max c (Option.value ~default:0 (Hashtbl.find_opt tbl pin))) | None -> () in
  iter_lines prog (fun _ pin_of (l : Ir.line) ->
      let bit =
        match l.timing with
        | Period { bit; _ } -> time_cycles bit
        | Clocked { t_low; t_high; _ } -> ( match (time_cycles t_low, time_cycles t_high) with Some a, Some b -> Some (a + b) | _ -> None)
        | Clocked_by { min_period; _ } -> time_cycles min_period
        | Pulses { zero; one; _ } | Symbols { zero; one; _ } ->
            let sum l = List.fold_left (fun acc (_, t) -> match (acc, time_cycles t) with Some a, Some b -> Some (a + b) | _ -> None) (Some 0) l in
            ( match (sum zero, sum one) with Some a, Some b -> Some (max a b) | _ -> None)
      in
      let clk = match l.timing with Clocked { clock; _ } | Clocked_by { clock; _ } -> [ clock ] | _ -> [] in
      List.iter (fun p -> Option.iter (fun i -> add i bit) (pin_of p)) (pins_of l.tx @ pins_of l.rx @ clk));
  tbl

(* the pins a core process aborts a port on ([Abort (`Port p)]), by name *)
let core_aborted (pr : Jscore.Core.process) =
  let open Jscore.Core in
  let acc = ref [] in
  let rec stmt = function
    | Abort (`Port p) -> if not (List.mem p.p_name !acc) then acc := p.p_name :: !acc
    | If (_, a, b) -> List.iter stmt a; List.iter stmt b
    | _ -> ()
  in
  List.iter (fun t -> List.iter (fun b -> List.iter stmt b.body) t.blocks) pr.transactions;
  !acc

(* the harness's slack per pin: edge = max 2 (bit / 8), gap = 3 bits,
   start = max 64 gap; on a pin a core process (the reference: [lookup])
   aborts, edge at least Core.Window.abort_slack (an Abort's edge lands in
   Window.abort); [take inst]: cycles more of edge on each pin of a core
   instance (the reference at CORE_TAKE=late takes each Get at the end of
   its Core.Window.take, up to the image's lag after the chip may: every
   change after it as late, and an interval after it as long) *)
let tolerances ?(lookup = fun _ -> None) ?(take = fun _ -> 0) (prog : Ir.program) =
  let bt = bit_times prog in
  let aborted = Hashtbl.create 8 and slack = Hashtbl.create 8 in
  List.iter
    (fun (inst : Ir.instance) ->
      match lookup inst with
      | None -> ()
      | Some pr ->
          List.iter (fun n -> List.iter (fun ((p : Ir.pin), ph) -> if p.pin_name = n then Hashtbl.replace aborted (phys ph) ()) inst.pins) (core_aborted pr);
          let k = take inst in
          if k > 0 then List.iter (fun (_, ph) -> let ph = phys ph in Hashtbl.replace slack ph (max k (Option.value ~default:0 (Hashtbl.find_opt slack ph)))) inst.pins)
    prog.instances;
  let ab pin (t : Trace.tol) =
    let t = if Hashtbl.mem aborted pin then { t with edge = max t.edge Jscore.Core.Window.abort_slack } else t in
    match Hashtbl.find_opt slack pin with Some k -> { t with edge = t.edge + k } | None -> t
  in
  fun pin ->
    ab pin
      (match Hashtbl.find_opt bt pin with
      | Some b when b > 0 -> { Trace.edge = max 2 (b / 8); gap = 3 * b; start = max 64 (3 * b) }
      | _ -> Trace.default_tol)

(* ---- the clocks the chip drives ---- *)

type clock = { clock : int; data : int list; sample : [ `Rise | `Fall | `Both ]; stretch : int option }

let of_edge = function Ir.Rise -> `Rise | Fall -> `Fall | Both -> `Both

(* a core process's Clock_out lines: (clock pin, data pins, sample, stretch) by name *)
let core_clock_outs (pr : Jscore.Core.process) =
  let open Jscore.Core in
  let acc = ref [] in
  let rec stmt = function
    | Config (p, { timing = Clock_out { clock; cpol; cpha; stretch; _ }; lanes; _ }) ->
        acc := (clock.p_name, List.map (fun (q : pin) -> q.p_name) (p :: lanes), (if cpol = cpha then `Rise else `Fall), stretch) :: !acc
    | If (_, a, b) -> List.iter stmt a; List.iter stmt b
    | _ -> ()
  in
  List.iter (fun t -> List.iter (fun b -> List.iter stmt b.body) t.blocks) pr.transactions;
  !acc

(* [lookup]: the core version of an instance, if the reference runs it *)
let clocks ?(lookup = fun _ -> None) (prog : Ir.program) =
  let acc = ref [] in
  let add c = if not (List.exists (fun c' -> c'.clock = c.clock) !acc) then acc := c :: !acc in
  List.iter
    (fun (inst : Ir.instance) ->
      match lookup inst with
      | None -> ()
      | Some pr ->
          let by_name n = List.find_map (fun ((p : Ir.pin), ph) -> if p.pin_name = n then Some (phys ph) else None) inst.pins in
          List.iter
            (fun (ck, data, sample, stretch) ->
              match by_name ck with
              | Some clock -> add { clock; data = List.filter_map by_name data; sample; stretch }
              | None -> ())
            (core_clock_outs pr))
    prog.instances;
  iter_lines prog (fun inst pin_of (l : Ir.line) ->
      if lookup inst = None then
        match l.timing with
        | Clocked { clock; sample; _ } -> (
            match pin_of clock with
            | Some ck -> add { clock = ck; data = List.filter_map pin_of (pins_of l.tx @ pins_of l.rx); sample = of_edge sample; stretch = None }
            | None -> ())
        | _ -> ());
  List.rev !acc

(* the rule of each pin *)
let rules ?lookup ~(tol : int -> Trace.tol) prog =
  let cs = clocks ?lookup prog in
  fun p ->
    match List.find_opt (fun c -> c.clock = p) cs with
    | Some c -> Trace.Clock { tol = tol p; stretch = c.stretch }
    | None -> (
        match List.find_opt (fun c -> List.mem p c.data && not (List.exists (fun c' -> c'.clock = p) cs)) cs with
        | Some c -> Trace.Data { clock = c.clock; sample = c.sample }
        | None -> Trace.Edges (tol p))

let interval : Trace.interval = Jscore.Core.Window.interval

(* ---- a core board (W10a) ----
   The same rules from the core programs alone: a pin's bit is its
   line's as the reference configured it ([bits]: Core_interp.bits, the
   longest a + b of a Rate or Clock_out Config on the pin) or, for a
   Clock_in clock pin, the registry's shortest period ([min_period]:
   registry name -> (pin, cycles)). *)
let board_tolerances ?(take = fun _ -> 0) ?(abort = fun _ -> Jscore.Core.Window.abort_slack) ~bits ~min_period (b : Jscore.Board.t) =
  let bt = Hashtbl.create 16 in
  let add pin c = Hashtbl.replace bt pin (max c (Option.value ~default:0 (Hashtbl.find_opt bt pin))) in
  List.iter (fun (pin, c) -> add pin c) bits;
  List.iter (fun (i : Jscore.Board.inst) -> List.iter (fun (n, c) -> Option.iter (fun x -> add x c) (List.assoc_opt n i.at)) (min_period i.key)) b.insts;
  let aborted = Hashtbl.create 8 and slack = Hashtbl.create 8 in
  List.iter
    (fun (i : Jscore.Board.inst) ->
      List.iter (fun n -> Option.iter (fun x -> Hashtbl.replace aborted x (max (abort i.name) (Option.value ~default:0 (Hashtbl.find_opt aborted x)))) (List.assoc_opt n i.at)) (core_aborted i.pr);
      let k = take i.name in
      if k > 0 then List.iter (fun (_, x) -> Hashtbl.replace slack x (max k (Option.value ~default:0 (Hashtbl.find_opt slack x)))) i.at)
    b.insts;
  fun pin ->
    let t = match Hashtbl.find_opt bt pin with Some b when b > 0 -> { Trace.edge = max 2 (b / 8); gap = 3 * b; start = max 64 (3 * b) } | _ -> Trace.default_tol in
    let t = match Hashtbl.find_opt aborted pin with Some a -> { t with edge = max t.edge (snd (Jscore.Core.Window.abort ~lag:a ~now:0 ())) } | None -> t in
    match Hashtbl.find_opt slack pin with Some k -> { t with edge = t.edge + k } | None -> t

let board_clocks (b : Jscore.Board.t) =
  let acc = ref [] in
  List.iter
    (fun (i : Jscore.Board.inst) ->
      let at n = List.assoc_opt n i.at in
      List.iter
        (fun (ck, data, sample, stretch) ->
          match at ck with
          | Some clock -> if not (List.exists (fun c -> c.clock = clock) !acc) then acc := { clock; data = List.filter_map at data; sample; stretch } :: !acc
          | None -> ())
        (core_clock_outs i.pr))
    b.insts;
  List.rev !acc

let board_rules ~(tol : int -> Trace.tol) b =
  let cs = board_clocks b in
  fun p ->
    match List.find_opt (fun c -> c.clock = p) cs with
    | Some c -> Trace.Clock { tol = tol p; stretch = c.stretch }
    | None -> (
        match List.find_opt (fun c -> List.mem p c.data && not (List.exists (fun c' -> c'.clock = p) cs)) cs with
        | Some c -> Trace.Data { clock = c.clock; sample = c.sample }
        | None -> Trace.Edges (tol p))

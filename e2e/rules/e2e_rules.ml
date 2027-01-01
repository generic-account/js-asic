(* How the e2e comparators compare each pin of a core board (Trace.rule):
   - a clock the chip drives (a core line's [Clock_out]): [Clock], its
     intervals by Core.Window.interval (they may only stretch, within the
     line's [stretch]); its data pins [Data], at its sample edges (the
     owner's pause rule, docs/arch.md section 4);
   - every other pin [Edges], with the harness's slack from the line's
     bit time ([board_tolerances]: the synchroniser's and the run's phase;
     a gap between frames, longer than [gap], is a target's run length).
   The comparator has no rule of its own: the harness derives them from
   the board's core programs. *)
module Trace = Jstrace.Trace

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

(* ---- the clocks the chip drives ---- *)

type clock = { clock : int; data : int list; sample : [ `Rise | `Fall | `Both ]; stretch : int option }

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

(* compile/core: the schedule check, from the study (docs/studies/dsl-core-src/ctime.ml). *)
(* The schedule check of lowered core code: the fewest slots at which the
   real machine meets every slack the core's zero-time semantics leaves
   (core.ml, "Target"). It explores the program's paths (both ways at
   every branch and two-source WAIT), op by op with the issue rule
   (Protodsl.Barrel_model.issue, the RTL's; op facts from
   compile/barrel_time.ml's [facts]) against each port's timeline (the
   tport contract: pipe 4, an item accepted 2 cycles before its start,
   a result readable [sync] after its last read), keeping two clocks:
   - [lnow], the logical time: the cycle the last blocking op's event
     happened (the semantics' now);
   - [t], the cycle the thread issues its newest op.
   Obligations, each from the semantics:
   - a Put whose predecessor has not ended at lnow continues its grid:
     it must be accepted 2 cycles before that end (else a miss; on a
     clock we drive with [pause], a pause);
   - a Get takes the result deposited at or after lnow: it must issue
     before the next deposit (overrun);
   - an external event (a pin, a cond entry, a channel) is taken to
     come at lnow, the worst case.
   States are memoised at every pc, times relative to t (capped), so
   loops end when they repeat. *)
module B = Js_asic.Bisa
module R = Protodsl.Barrel_model
module L = Core_lower

let pipe = R.pipe
let accept = R.accept
let sync = R.sync
let inf = max_int / 4

type it = { start : int; fin : int; n : int; read : bool; rep : bool; last : bool; mutable dep : int (* next deposit; inf: none *) }
type port = { ti : L.pinfo option; items : it list }

type st = {
  pc : int;
  t : int;
  iss : R.issue;
  lnow : int;
  ports : (int * port) list;
  tT : int option;
  at : (int * int option) list; (* port -> the T its next item starts at *)
  trail : int list; (* the last jump targets, for reports *)
}

let copy_iss (s : R.issue) = { R.g = s.g; base = s.base; last = s.last }

let facts = Jscompile.Barrel_time.facts

exception Miss of string

let get_port s p = match List.assoc_opt p s.ports with Some x -> x | None -> { ti = None; items = [] }
let set_port s p x = { s with ports = (p, x) :: List.remove_assoc p s.ports }
let pt (x : port) = match x.ti with Some ti -> ti | None -> { L.p = 0; p_top = 40; sample = 20; ours_clock = false; pause = false; free = false }

let cap v = if v >= inf then inf else max (-100000) (min 100000 v)

let key s =
  let rel v = if v >= inf then inf else cap (v - s.t) in
  let ports =
    List.sort compare
      (List.map
         (fun (p, x) ->
           (p, (match x.ti with Some ti -> ti.p_top | None -> 0),
            List.map (fun i -> ((if i.rep then rel i.start else max (-1) (rel i.start)), rel i.fin, i.n, i.read, i.rep, i.last, rel i.dep)) x.items))
         s.ports)
  in
  (s.pc, rel s.lnow, ports, Option.map (fun v -> max (-1) (rel v)) s.tT, List.sort compare (List.map (fun (p, v) -> (p, Option.map rel v)) s.at),
   (s.iss.base - s.t) mod (max 1 s.iss.g), List.map (fun (u, f) -> (u - s.t, f)) s.iss.last)

(* drop items that ended and hold no result *)
let prune s =
  let lo = min s.lnow s.t in
  (* a repeating word's start matters only modulo its repetition: move it up to the present one *)
  let norm x i =
    let np = i.n * (pt x).p_top in
    if i.rep && i.fin >= inf && np > 0 && i.start < lo - np then { i with start = i.start + ((lo - i.start) / np - 1) * np } else i
  in
  (* an item that ended before the thread's present cycle t holds nothing
     for later Puts when it is [last] (a Put after it starts afresh) or an
     item follows it: drop it too, else a loop whose only waits are
     external (lnow stays put) keeps every item it ever put *)
  let keep l =
    let n = List.length l in
    List.filteri
      (fun k i -> (i.read && i.dep < inf) || (i.fin > lo && not (i.fin <= s.t && (i.last || k < n - 1)))) l
  in
  { s with ports = List.map (fun (p, x) -> (p, { x with items = List.map (norm x) (keep x.items) })) s.ports }

(* the end of an item's present repetition after time v *)
let rep_end (x : port) i v = let np = i.n * (pt x).p_top in if v < i.start then i.start + np else i.start + ((v - i.start) / np + 1) * np

type result = { ok : bool; why : string; pauses : int; states : int }

let run (pg : L.program) k ~roots =
  let seen = Hashtbl.create 4096 in
  let pauses = ref 0 and states = ref 0 and handlers = ref [] and armed = Hashtbl.create 16 in
  let n = Array.length pg.ops in
  let rec go s =
    if s.pc < 0 || s.pc >= n then ()
    else
      let s = prune s in
      let kk = key s in
      if Hashtbl.mem seen kk then ()
      else (
        Hashtbl.add seen kk ();
        incr states;
        if !states > (match Sys.getenv_opt "CT_BUDGET" with Some v -> int_of_string v | None -> 50_000) then (
          if Sys.getenv_opt "CT_DEBUG" <> None then (
            let h = Hashtbl.create 64 in
            Hashtbl.iter (fun (pc, _, _, _, _, _, _) () -> Hashtbl.replace h pc (1 + try Hashtbl.find h pc with Not_found -> 0)) seen;
            let l = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun k v a -> (k, v) :: a) h []) in
            List.iteri (fun i (pc, n) -> if i < 8 then Printf.eprintf "pc %d: %d states\n" pc n) l;
            let pcs = List.filter (fun (k, _) -> k = fst (List.hd l)) [] in ignore pcs;
            Hashtbl.iter (fun ((pc, ln, ports, _, _, _, _) as _k) () -> if pc = fst (List.hd l) && Random.int 20000 = 0 then Printf.eprintf "  lnow %d ports %d items %s\n" ln (List.length ports) (String.concat ";" (List.map (fun (p, _, its) -> Printf.sprintf "p%d:%s" p (String.concat "," (List.map (fun (a, b, _, _, _, _, d) -> Printf.sprintf "(%d,%d,%d)" a b d) its))) ports))) seen);
          raise (Miss "state budget"));
        try step s with Miss m when not (String.contains m '<') -> raise (Miss (m ^ " via <" ^ String.concat " " (List.map string_of_int s.trail))))
  and issue s op =
    let iss = copy_iss s.iss in
    let t = R.issue iss (facts op) in
    { s with t; iss }
  and wait_until s v = if v > s.t then (let iss = copy_iss s.iss in R.issue_wait iss v; { s with t = v; iss }) else s
  and next s = go { s with pc = s.pc + 1 }
  and at_pc s pc = go { s with pc; trail = (if List.length s.trail > 12 then List.filteri (fun i _ -> i < 12) (pc :: s.trail) else pc :: s.trail) }
  and step s0 =
    let op = pg.ops.(s0.pc) and m = pg.meta.(s0.pc) in
    let s = issue s0 op in
    match op with
    | B.Out { p; _ } -> next (put s p m)
    | B.Drv { p; _ } -> next (put s p m)
    | B.At { p } -> next { s with at = (p, s.tT) :: List.remove_assoc p s.at }
    | B.In { p; _ } -> next (get s p)
    | B.Pabort { p } when p < 24 -> next (set_port s p { (get_port s p) with items = [] })
    | B.Pcfg { p; _ } when p < 24 -> (
        let x = get_port s p in
        let fin = List.fold_left (fun a i -> max a i.fin) min_int x.items in
        if fin >= inf then raise (Miss (Printf.sprintf "pc %d: a Config while port %d repeats" s.pc p));
        let s = if fin > min_int then wait_until { s with lnow = max s.lnow fin } (fin - pipe) else s in
        match m with L.Mcfg (_, ti) -> next (set_port s p { x with ti = Some ti }) | _ -> next s)
    | B.Addt { b = I d; base = 1 } -> next { s with tT = Some (s.t + d) }
    | B.Addt _ | B.Sett _ -> next { s with tT = None }
    | B.Wait { src0; src1; target } ->
        let when_ src =
          match B.decode_src src with
          | S_never | S_free -> None
          | S_t -> Some (match s.tT with Some v -> v | None -> s.lnow + 100000)
          | S_txr p -> Some (match List.filter (fun i -> i.start > s.t) (get_port s p).items with i :: _ -> i.start | [] -> s.lnow)
          | S_rxv p -> Some (match List.filter (fun i -> i.read && i.dep < inf) (get_port s p).items with i :: _ -> max s.lnow i.dep | [] -> s.lnow + 100000)
          | _ -> Some s.lnow (* outside: at once, the worst case *)
        in
        (* T is used by this WAIT only (the lowering sets it again before
           each deadline, or moves it on with ADDT T+): forgotten after it,
           else a loop through a WAIT without a deadline keeps an old T and
           its states never repeat *)
        let resume ev pc = match ev with None -> () | Some e -> at_pc (wait_until { s with lnow = max s.lnow e; tT = None } (max e (s.t))) pc in
        resume (when_ src0) (s.pc + 1);
        if src1 <> B.src_none then resume (when_ src1) target
    (* a channel op may block: it ends no earlier than it issues *)
    | B.Pop _ | B.Push _ -> next { s with lnow = max s.lnow s.t }
    | B.Cin _ -> next s
    | B.B { cc = Always; target } | B.Jmp { target } -> at_pc s target
    | B.B { target; _ } | B.Bi { target; _ } | B.Dbnz { target; _ } -> next s; at_pc s target
    | B.On { target; _ } ->
        (* the handler runs from an arbitrary cycle with the ports as configured here, idle (handlers Abort first) *)
        (* one root per handler (its first arming's port timings) *)
        if not (Hashtbl.mem armed target) then (
          Hashtbl.replace armed target ();
          handlers := { s with pc = target; ports = List.map (fun (p, x) -> (p, { x with items = [] })) s.ports; at = [] } :: !handlers);
        next s
    | B.Done | B.Fail _ | B.Ret -> ()
    | B.Call _ -> raise (Miss "CALL not used by the lowering")
    | _ -> next s
  and put s p m = if (pt (get_port s p)).free then s else put_t s p m
  and put_t s p m =
    let x = get_port s p in
    let ti = pt x in
    let w = s.t + pipe in
    (* the port holds one running and one queued item: wait for the queued one to start *)
    let s, w =
      match List.filter (fun i -> i.start > w && i.fin > w) x.items with
      | [] -> (s, w)
      | q ->
          let st = List.fold_left (fun a i -> max a i.start) 0 q in
          let s = wait_until { s with lnow = max s.lnow st } (st + 1 - pipe) in
          (s, s.t + pipe)
    in
    let dur, n, read, rep, last =
      match m with
      | L.Mword { n; read; rep; last } -> ((if rep then inf else n * ti.p_top), n, read, rep, last)
      | L.Mseg 0 -> (1, 0, false, false, true)
      | L.Mseg c -> (c, 0, false, false, false)
      | _ -> (ti.p_top, 1, false, false, false)
    in
    (* the semantics: the item before, if it has not ended at lnow, is continued *)
    let live = List.filter (fun i -> i.fin > s.lnow) x.items in
    let prev = match List.rev live with i :: _ -> Some i | [] -> None in
    let start =
      match prev with
      | Some i when not i.last || i.rep ->
          let e = if i.rep then rep_end x i (max s.lnow (w + accept)) else i.fin in
          if w > e - accept then (
            if ti.ours_clock && ti.pause then (incr pauses; w + accept)
            else raise (Miss (Printf.sprintf "pc %d: port %d's item is %d cycles late" s.pc p (w - (e - accept)))))
          else e
      | Some i -> max i.fin (w + accept)
      | None -> (
          match List.assoc_opt p s.at with
          | Some (Some tt) -> if tt - w < 5 then raise (Miss (Printf.sprintf "pc %d: AT on port %d %d cycles too late" s.pc p (5 - (tt - w)))) else tt
          | _ -> max (w + accept) (List.fold_left (fun a i -> max a i.fin) 0 x.items))
    in
    let items = List.map (fun i -> if i.rep && i.fin >= inf then { i with fin = start } else i) x.items in
    let dep = if read then start + ((n - 1) * ti.p_top) + ti.sample else inf in
    let it = { start; fin = (if dur >= inf then inf else start + dur); n; read; rep; last; dep } in
    let s = { s with at = List.remove_assoc p s.at } in
    set_port s p { x with items = items @ [ it ] }
  and get s p = if (pt (get_port s p)).free then { s with lnow = max s.lnow s.t } else get_t s p
  and get_t s p =
    let x = get_port s p in
    let ti = pt x in
    match List.filter (fun i -> i.read && i.dep < inf) x.items with
    | [] -> raise (Miss (Printf.sprintf "pc %d: a Get on port %d with no read item" s.pc p))
    | i :: rest ->
        let dep = i.dep in
        let s = wait_until { s with lnow = max s.lnow dep } (dep + sync) in
        let d2 =
          if i.rep && i.fin >= inf then dep + (i.n * ti.p_top)
          else match rest with j :: _ -> j.dep | [] -> inf
        in
        if d2 < inf && s.t + pipe > d2 + 1 then raise (Miss (Printf.sprintf "pc %d: port %d overruns by %d cycles" s.pc p (s.t + pipe - d2 - 1)));
        let items =
          List.map (fun j -> if j == i then { j with dep = (if j.rep && j.fin >= inf then dep + (j.n * ti.p_top) else inf) } else j) x.items
        in
        set_port s p { x with items }
  in
  try
    List.iter
      (fun pc -> go { pc; t = 0; iss = R.issue_start k; lnow = 0; ports = []; tT = None; at = []; trail = [] })
      roots;
    while !handlers <> [] do
      let h = !handlers in
      handlers := [];
      List.iter (fun s -> go { s with t = 0; lnow = 0; iss = R.issue_start k; tT = None }) h
    done;
    { ok = true; why = ""; pauses = !pauses; states = !states }
  with Miss why -> { ok = false; why; pauses = !pauses; states = !states }

(* the ON handlers and the transactions' entries *)
let roots (pg : L.program) = List.sort_uniq compare (List.map snd pg.entries)

let slots pg =
  let rs = roots pg in
  let rec first k =
    if k > 8 then (None, run pg 8 ~roots:rs)
    else
      let r = run pg k ~roots:rs in
      if Sys.getenv_opt "CT_WHY" <> None then Printf.eprintf "  k=%d: %s\n" k (if r.ok then "ok" else r.why);
      if r.ok then (Some k, r) else first (k + 1)
  in
  first (match Sys.getenv_opt "CT_K" with Some v -> int_of_string v | None -> 1)

(* Layer 3a on the core (docs/verification.md "The chain on the core"):
   the frame monitors (frames.ml, the one definition of each standard)
   checked over core programs. Every path of the core process's
   transaction, with every input symbolic, is a Frame_tok.path; each
   monitor's claims must hold on every one (Frame_tok.check_paths, the
   same checker the old DSL's runner uses).

   The core side is the interpreter's own thread, Core_interp.Make (Dfr):
   its statement rules (zero-time statements, If / Goto / fall through,
   On's preemption, End) over Smt_comb, with a domain Dfr that owns the
   world and the ports, untimed:
   - the adversary owns every bit a read word reads, every host word and
     whether one is there, every event (a condition entry's rise or level,
     a port's result or room, a channel's data or room), every pin read,
     and which of a Wait's events or its deadline comes first; an armed
     On may fire at any instant (an instant: between two blocking
     statements; one value per event and pin an instant);
   - a port is its items in order: a Word's bits in wire order are
     Core_interp.Cmd.item's (the bus word the interpreter and the
     validator make, Bisa_sem's out_word), a Get's value is
     Cmd.result's of the read bits placed as the port's q places them
     (the first bit at q[16 - n], Bisa_sem's align); a repeating read
     word gives a new instance per Get until an item is queued behind it;
     Abort drops the port's queued reads; a Seg is a drive of the pin.
   Timing is not here: when a bit happens is Port_spec's (3b, the line
   lemmas on Port_spec) and Core.Window's (cc proves the ISA inside it).
   So a line whose slots come from two ports (SPI's MISO and MOSI, each
   clocked by SCK) is the two ports' bit streams zipped in order: that
   they stay in step is a timing fact (both start at the same edge),
   assumed here and listed in the chain's assumptions.

   The bound: a path ends at a block entry once it has [stop_after] host
   words (popped, found missing or pushed), or after a cut (an On fired),
   or at a block of [stop_blocks]; [fuel] statements that touch the
   world, else the path is not covered (UNKNOWN). *)
open Frame_tok
module S = Jsverif.Smt
module SC = Jsverif.Smt_comb
module Core = Jscore.Core
module CI = Jscore.Core_interp
module Cmd = CI.Cmd (SC)

type subject = {
  name : string; (* the old frames subject's name: its monitor *)
  make : unit -> Core.process;
  tx : string;
  bound : string;
  fuel : int;
  cuts : bool; (* armed Ons fire at any instant *)
  stop_after : int;
  stop_blocks : string list;
  stop_at : (string * int) list; (* also end a path at a block entry where this var holds this value *)
  cut_stops : bool; (* a cut ends the path at the next block entry *)
  lines : (string * string) list; (* pin -> the monitor's line name *)
  zip : (string * string * string) list; (* a line of two ports: line, tx pin (oe, tx), rx pin (rx) *)
  chans : (string * int) list; (* channel -> the width the standard gives its words *)
  states : (string * string) list; (* block -> the monitor's state name (Again) *)
  restrict : (string * (S.t -> S.t)) list; (* a param's or var's start value: assumed *)
  start : (string * int) list; (* vars known at the start *)
  widths : (string * int) list; (* a param as the monitor reads it: its width *)
  lanes_line : string; (* a lanes line's slots (4 a cell) *)
  pop_restrict : (string * (S.t -> S.t)) list; (* the bound on a channel's words (as the monitor reads them): assumed *)
}

let subject ?(cuts = false) ?(stop_blocks = []) ?(stop_at = []) ?(cut_stops = true) ?(zip = []) ?(chans = []) ?(states = []) ?(restrict = []) ?(start = []) ?(widths = []) ?(lanes_line = "-/lanes") ?(pop_restrict = []) ~name ~make ~tx ~bound ~fuel ~stop_after ~lines () =
  { name; make; tx; bound; fuel; cuts; stop_after; stop_blocks; stop_at; cut_stops; lines; zip; chans; states; restrict; start; widths; lanes_line; pop_restrict }

exception Stop of ending
exception Drop of string (* not a run of the world (a Get with nothing to take, a Wait with nothing to end it) *)
exception Bound of string

(* a read word queued on a port *)
type rd = { rid : int; n : int; rep : bool; drive : bool; wd : S.t; mutable taken : int }

type ctx = {
  sb : subject;
  mutable toks : tok list; (* reversed *)
  mutable pc : S.t list;
  mutable script : bool list;
  mutable taken : bool list;
  mutable alts : bool list list;
  coders : (int, Core.coder) Hashtbl.t;
  queues : (int, rd list) Hashtbl.t;
  outst : (int, int list) Hashtbl.t; (* per port: the items put not known to be done (a Put may block when 2 are) *)
  mutable nid : int;
  entries : (string, int) Hashtbl.t; (* block entries so far *)
  cnt : (string, int) Hashtbl.t;
  memo : (string * int, S.t) Hashtbl.t; (* (event / pin, instant) -> its value *)
  mutable instant : int;
  mutable pend : (S.t * [ `Data of string | `Armed | `Ev of string ]) list;
  mutable fired : string option; (* the event a Wait's check found high *)
  mutable checked : string list; (* the events checked since the last hook *)
  mutable steps : int;
  mutable msgs : int;
  mutable cut : bool;
  mutable fits : S.t list; (* pushed words within their channel's width *)
  zipped : (string, (S.t * S.t) list * S.t list) Hashtbl.t; (* line -> its tx slots (oe, tx), rx reads *)
}

let solver = Frame_tok.solver
let nq = ref 0

let feasible cx c =
  incr nq;
  match S.Solver.check (Lazy.force solver) (S.ands (c :: cx.pc)) with S.Solver.Unsat -> false | _ -> true

let fresh cx base w =
  let k = Option.value ~default:0 (Hashtbl.find_opt cx.cnt base) in
  Hashtbl.replace cx.cnt base (k + 1);
  S.var (Printf.sprintf "%s#%d" base k) w

let emit cx t = cx.toks <- t :: cx.toks
let line_of cx (p : Core.pin) = Option.value ~default:p.p_name (List.assoc_opt p.p_name cx.sb.lines)
let chan_w cx (c : Core.chan) = Option.value ~default:16 (List.assoc_opt c.c_name cx.sb.chans)

(* a condition entry's name, in Irsem's words where it has them (falls(p),
   rises(p), is(p,v), stable(..)): the monitors' wait keys *)
let rec cond_name (pr : Core.process) (c : Core.cond) =
  let src = function
    | Core.Spin p -> p.p_name
    | Sentry k -> (match List.find_opt (fun (e : Core.cond) -> e.k = k) pr.conds with Some e -> cond_name pr e | None -> Printf.sprintf "c%d" k)
    | Sflag r -> r.r_name
  in
  let lut a a' b b' = c.lut land (1 lsl (Bool.to_int a lor (Bool.to_int a' lsl 1) lor (Bool.to_int b lsl 2) lor (Bool.to_int b' lsl 3))) <> 0 in
  let bs = [ false; true ] in
  let all4 = List.concat_map (fun a -> List.concat_map (fun a' -> List.concat_map (fun b -> List.map (fun b' -> (a, a', b, b')) bs) bs) bs) bs in
  (* one source's function, by its name (Irsem's words) *)
  let fns = [ ((fun x x' -> x && not x'), "rises(%s)"); ((fun x x' -> (not x) && x'), "falls(%s)"); ((fun x _ -> x), "is(%s,1)"); ((fun x _ -> not x), "is(%s,0)") ] in
  let named s = function Core.Sentry _ as e when s = "is(%s,1)" -> src e | e -> Printf.sprintf (Scanf.format_from_string s "%s") (src e) in
  let base =
    let only_a f = List.for_all (fun (a, a', b, b') -> lut a a' b b' = f a a') all4 in
    let both f g = List.for_all (fun (a, a', b, b') -> lut a a' b b' = (f a a' && g b b')) all4 in
    match (List.find_opt (fun (f, _) -> only_a f) fns, c.b) with
    | Some (_, nm), None -> named nm c.a
    | _, Some b -> (
        match List.find_map (fun (f, nf) -> List.find_map (fun (g, ng) -> if both f g then Some (nf, ng) else None) fns) fns with
        | Some (nf, ng) -> Printf.sprintf "&:(%s,%s)" (named nf c.a) (named ng b)
        | None -> Printf.sprintf "lut%04x(%s,%s)" c.lut (src c.a) (src b))
    | _ -> Printf.sprintf "lut%04x(%s)" c.lut (src c.a)
  in
  match c.mode with Plain -> base | Held t -> Printf.sprintf "stable(%s,%d)" base (t + 1) | Count -> Printf.sprintf "count(%s)" base | Count_to n -> Printf.sprintf "count(%s,%d)" base n

let ev_name pr (e : Core.event) =
  match e with
  | Fired c -> cond_name pr c
  | Level c -> cond_name pr c
  | Taken p -> "taken " ^ p.p_name
  | Result p -> "result " ^ p.p_name
  | Flag p -> "flag " ^ p.p_name
  | Data c -> "data " ^ c.c_name
  | Room c -> "room " ^ c.c_name

(* the thread being run (the hooks look at its block for the bound) *)
let cur_th : (unit -> Core.stmt list * string * Core.block list) ref = ref (fun () -> ([], "", []))
let vars_of : (unit -> (string * S.t) list) ref = ref (fun () -> [])

(* the block entry marker: a Stamp of a register no process has *)
let mark : Core.reg = { r_name = "~entry"; r_id = -1; r_width = 16; r_kind = `Var }
let marked (pr : Core.process) =
  { pr with transactions = List.map (fun (t : Core.transaction) -> { t with blocks = List.map (fun (b : Core.block) -> { b with body = Core.Stamp mark :: b.body }) t.blocks }) pr.transactions }

module Dfr = struct
  module V = SC

  type nonrec ctx = ctx
  type blocked = unit

  let where _ = "frames"
  let show = S.show
  let pr_of = ref (fun () -> (assert false : Core.process))

  let decide cx (v : S.t) =
    let b =
      match S.to_bool v with
      | Some b -> b
      | None -> (
          match cx.script with
          | b :: r ->
              cx.script <- r;
              cx.taken <- b :: cx.taken;
              cx.pc <- (if b then v else S.bnot v) :: cx.pc;
              b
          | [] ->
              let t = feasible cx v and f = feasible cx (S.bnot v) in
              let b = match (t, f) with true, true -> cx.alts <- List.rev (false :: cx.taken) :: cx.alts; true | true, false -> true | false, true -> false | false, false -> true in
              cx.taken <- b :: cx.taken;
              cx.pc <- (if b then v else S.bnot v) :: cx.pc;
              b)
    in
    (* the event this decision is about (a term of one event symbol) *)
    (match S.vars v with
     | [ (x, _) ] -> (
         match List.find_opt (fun ((s : S.t), _) -> match s.node with S.Var y -> y = x | _ -> false) cx.pend with
         | Some ((s, k) as e) ->
             ignore s;
             let hi = match S.to_bool (S.subst (fun y -> if y = x then Some S.tru else None) v) with Some h -> b = h | None -> b in
             (match k with
              | `Data c -> emit cx (Avail (c, hi)); if not hi then cx.msgs <- cx.msgs + 1
              | `Armed -> if hi then (emit cx Cut; cx.cut <- true)
              | `Ev n -> if hi && cx.fired = None then cx.fired <- Some n)
         | None -> ())
     | _ -> ());
    b

  (* one value per instant *)
  let at_instant cx key w ~fresh_tok =
    match Hashtbl.find_opt cx.memo (key, cx.instant) with
    | Some v -> (v, false)
    | None ->
        let v = fresh cx key w in
        Hashtbl.replace cx.memo (key, cx.instant) v;
        fresh_tok v;
        (v, true)

  let pin cx (p : Core.pin) = fst (at_instant cx ("pin " ^ p.p_name) 1 ~fresh_tok:(fun v -> emit cx (Sampled (p.p_name, v))))

  let event cx (e : Core.event) =
    let n = ev_name (!pr_of ()) e in
    cx.checked <- cx.checked @ [ n ];
    let v, nw = at_instant cx n 1 ~fresh_tok:(fun _ -> ()) in
    if nw then cx.pend <- (v, (match e with Data c -> `Data c.c_name | _ -> `Ev n)) :: cx.pend;
    (* a level an If reads (not a Wait's): a sample, as Irsem's *)
    (match e with Level c when nw -> (match c.a with Spin p when c.b = None -> emit cx (Sampled (p.p_name, (if cond_name (!pr_of ()) c = Printf.sprintf "is(%s,0)" p.p_name then S.bnot v else v))) | _ -> ()) | _ -> ());
    v

  let armed cx (e : Core.event) =
    if not cx.sb.cuts then S.fls
    else
      let key = "on " ^ ev_name (!pr_of ()) e in
      match Hashtbl.find_opt cx.memo (key, cx.instant) with
      | Some _ -> S.fls (* decided low at this instant already *)
      | None ->
          let v = fresh cx key 1 in
          Hashtbl.replace cx.memo (key, cx.instant) v;
          cx.pend <- (v, `Armed) :: cx.pend;
          v

  (* each hook that touches the world: the bound *)
  let hook cx =
    cx.steps <- cx.steps + 1;
    if cx.steps > cx.sb.fuel then raise (Bound (Printf.sprintf "fuel %d" cx.sb.fuel));
    cx.checked <- [];
    cx.fired <- None

  (* a block's entry (the marker [paths] puts first in every block): the
     path ends here once it has its messages, after a cut, or at a stop
     block *)
  let entry cx =
    let _, cur, _ = !cur_th () in
    let k = 1 + Option.value ~default:0 (Hashtbl.find_opt cx.entries cur) in
    Hashtbl.replace cx.entries cur k;
    let stop_at = List.exists (fun (n, k) -> match List.assoc_opt n (!vars_of ()) with Some v -> S.to_int v = Some k | None -> false) cx.sb.stop_at in
    if cx.toks <> [] && (cx.msgs >= cx.sb.stop_after || (cx.cut && cx.sb.cut_stops) || (k >= 2 && List.mem cur cx.sb.stop_blocks) || stop_at) then
      raise (Stop (Again (Option.value ~default:cur (List.assoc_opt cur cx.sb.states))))

  let tick cx = cx.instant <- cx.instant + 1

  (* a run-time bit count: one path per value (the core's words are 1..16 bits) *)
  let const_n cx (n : S.t) =
    match S.to_int n with
    | Some k -> k
    | None ->
        let rec pick k = if k > 16 then raise (Drop "a word of a count outside 1..16") else if decide cx (S.eq n (S.of_int ~width:n.width k)) then k else pick (k + 1) in
        pick 1

  let zip_of cx (p : Core.pin) ~role = List.find_opt (fun (_, t, r) -> (role = `Tx && t = p.p_name) || (role = `Rx && r = p.p_name)) cx.sb.zip

  (* slots of a zipped line: emitted as both sides have them *)
  let zflush cx line =
    let t, r = Option.value ~default:([], []) (Hashtbl.find_opt cx.zipped line) in
    let rec go t r = match (t, r) with (oe, tx) :: t', rx :: r' -> emit cx (Bit { line; oe; tx; rx }); go t' r' | _ -> (t, r) in
    Hashtbl.replace cx.zipped line (go t r)

  (* a zipped line at the path's end: the side with fewer slots padded,
     the tx side by its idle (the port idles at its coder's level: drives
     it unless Released), the rx side by reads the program never took *)
  let zend cx =
    List.iter
      (fun (line, tpin, _) ->
        let t, r = Option.value ~default:([], []) (Hashtbl.find_opt cx.zipped line) in
        let idle =
          match List.find_map (fun ((p : Core.pin), _) -> if p.p_name = tpin then Hashtbl.find_opt cx.coders p.p_id else None) (!pr_of ()).pins with
          | Some c -> (S.of_bool (c.idle <> Released), S.of_bool (c.idle = High))
          | None -> (S.fls, S.fls)
        in
        let nt = List.length t and nr = List.length r in
        let t = t @ List.init (max 0 (nr - nt)) (fun _ -> idle) and r = r @ List.init (max 0 (nt - nr)) (fun _ -> fresh cx ("unread[" ^ line ^ "]") 1) in
        Hashtbl.replace cx.zipped line (t, r);
        zflush cx line)
      cx.sb.zip

  let slot cx (p : Core.pin) ~oe ~tx ~rx =
    match (zip_of cx p ~role:`Tx, zip_of cx p ~role:`Rx) with
    | Some (line, _, _), _ ->
        let t, r = Option.value ~default:([], []) (Hashtbl.find_opt cx.zipped line) in
        Hashtbl.replace cx.zipped line (t @ [ (oe, tx) ], r);
        zflush cx line
    | None, Some (line, _, _) ->
        let t, r = Option.value ~default:([], []) (Hashtbl.find_opt cx.zipped line) in
        Hashtbl.replace cx.zipped line (t, r @ [ rx ]);
        zflush cx line
    | None, None -> emit cx (Bit { line = line_of cx p; oe; tx; rx })

  let config cx _ (p : Core.pin) c ~ev:_ = hook cx; Hashtbl.replace cx.coders p.p_id c; tick cx; CI.Go ()

  let put cx _ (p : Core.pin) (item : Core.item) ~at:_ ~ev =
    hook cx;
    let coder = Hashtbl.find_opt cx.coders p.p_id in
    let lanes = match coder with Some c -> c.lanes <> [] | None -> false in
    (* the port holds 2 items: a Put behind 2 not known done may block (time passes) *)
    let out = Option.value ~default:[] (Hashtbl.find_opt cx.outst p.p_id) in
    cx.nid <- cx.nid + 1;
    let id = cx.nid in
    Hashtbl.replace cx.outst p.p_id (out @ [ id ]);
    let may_block = List.length out >= 2 in
    (match coder with Some c when c.hunt -> raise (CI.Unsupported "a hunting word") | _ -> ());
    (match item with
     | Word { drive = true; _ } when lanes -> raise (CI.Unsupported "a driven lanes word")
     | Word { v; n; drive; read; rep; _ } ->
         let n = const_n cx (ev n) in
         let _, wd = Cmd.item ~where:"frames" ~coder ~lanes item ~v:(ev v) ~n ~len:(S.zero 16) ~follow:false in
         if read then Hashtbl.replace cx.queues p.p_id (Option.value ~default:[] (Hashtbl.find_opt cx.queues p.p_id) @ [ { rid = id; n; rep; drive; wd; taken = 0 } ])
         else if rep then raise (CI.Unsupported "a repeating word that does not read")
         else
           for j = 0 to n - 1 do
             slot cx p ~oe:(S.of_bool drive) ~tx:(if drive then S.bit wd j else S.fls) ~rx:(fresh cx (Printf.sprintf "rx[%s]" p.p_name) 1)
           done
     | Seg { level; _ } -> (
         match level with `Low -> emit cx (Drv (p.p_name, Low)) | `High -> emit cx (Drv (p.p_name, High)) | `Released -> emit cx (Drv (p.p_name, Released)) | `Follow _ -> ()));
    if may_block then tick cx;
    CI.Go ()

  let get cx _ (p : Core.pin) n =
    hook cx;
    let rec head () =
      match Hashtbl.find_opt cx.queues p.p_id with
      | Some (r :: (_ :: _ as rest)) when r.rep && r.taken >= 1 -> Hashtbl.replace cx.queues p.p_id rest; head ()
      | Some (r :: rest) -> (r, rest)
      | _ -> raise (Drop "a Get with no read word queued (the core waits for ever)")
    in
    let r, rest = head () in
    if r.n <> n then raise (CI.Unsupported (Printf.sprintf "a Get of %d bits of a %d-bit word" n r.n));
    let coder = Hashtbl.find_opt cx.coders p.p_id in
    let lanes = match coder with Some c -> c.lanes <> [] | None -> false in
    let rx = List.init n (fun _ -> fresh cx (Printf.sprintf "rx[%s]" p.p_name) 1) in
    if lanes then List.iter (fun b -> emit cx (Bit { line = cx.sb.lanes_line; oe = S.fls; tx = S.fls; rx = b })) rx
    else List.iteri (fun j b -> slot cx p ~oe:(S.of_bool r.drive) ~tx:(if r.drive then S.bit r.wd j else S.fls) ~rx:b) rx;
    (* the port's q: the first bit at q[16 - n]; a lanes word's n bits as
       read, the first at the top of the low n (core.ml) *)
    let q =
      if lanes then S.zext (S.concat_list rx) 16
      else if n < 16 then S.concat (S.concat_list (List.rev rx)) (S.zero (16 - n)) else S.concat_list (List.rev rx)
    in
    r.taken <- r.taken + 1;
    if not r.rep then Hashtbl.replace cx.queues p.p_id rest;
    (* the items up to the one read are done (a repeating word runs on) *)
    let rec drop = function [] -> [] | i :: rest -> if i = r.rid then (if r.rep then i :: rest else rest) else drop rest in
    Hashtbl.replace cx.outst p.p_id (drop (Option.value ~default:[] (Hashtbl.find_opt cx.outst p.p_id)));
    tick cx;
    CI.Go (Cmd.result ~coder ~lanes ~n q)

  let abort cx _ = function
    | `Port (p : Core.pin) -> hook cx; Hashtbl.replace cx.queues p.p_id []; Hashtbl.replace cx.outst p.p_id []; CI.Go ()
    | `Cond _ -> CI.Go ()

  let wait cx _ ~fired dl =
    let checked = cx.checked and f = cx.fired in
    hook cx;
    tick cx;
    if fired then (
      emit cx (Waited (Option.value ~default:"?" f, true));
      CI.Go `Event)
    else
      match dl with
      | Some _ ->
          if checked <> [] then emit cx (Waited (String.concat "|" checked, false));
          CI.Go `Deadline
      | None -> raise (Drop "a Wait none of whose events holds, with no deadline (the same as at a later instant)")

  let push cx _ (c : Core.chan) (v : S.t) =
    hook cx;
    let w = chan_w cx c in
    cx.msgs <- cx.msgs + 1;
    if w < 16 then cx.fits <- S.eq (S.extract v 15 w) (S.zero (16 - w)) :: cx.fits;
    emit cx (Pushed (c.c_name, S.extract v (w - 1) 0));
    tick cx;
    CI.Go ()

  let pop cx _ (c : Core.chan) =
    hook cx;
    cx.msgs <- cx.msgs + 1;
    let v = fresh cx (Printf.sprintf "host[%s]" c.c_name) 16 in
    let w = S.extract v (chan_w cx c - 1) 0 in
    (match List.assoc_opt c.c_name cx.sb.pop_restrict with Some f -> cx.pc <- f w :: cx.pc | None -> ());
    emit cx (Popped (c.c_name, w));
    tick cx;
    CI.Go v

  let stamp cx =
    match !cur_th () with
    | Core.Stamp r :: _, _, _ when r == mark -> entry cx; S.zero 16
    | _ -> fresh cx "stamp" 16
end

module T = CI.Make (Dfr)

let mk_ctx sb script =
  { sb; toks = []; pc = []; script; taken = []; alts = []; coders = Hashtbl.create 8; queues = Hashtbl.create 8; outst = Hashtbl.create 8; nid = 0; entries = Hashtbl.create 8; cnt = Hashtbl.create 16; memo = Hashtbl.create 32; instant = 0; pend = []; fired = None; checked = [];
    steps = 0; msgs = 0; cut = false; fits = []; zipped = Hashtbl.create 2 }

(* the paths of a subject's transaction *)
let paths (sb : subject) : path list * string list =
  let pr = marked (sb.make ()) in
  Dfr.pr_of := (fun () -> pr);
  let tr = match List.find_opt (fun (t : Core.transaction) -> t.tr_name = sb.tx) pr.transactions with Some t -> t | None -> failwith ("core frames: no transaction " ^ sb.tx) in
  (* params and vars: symbols of their width, named as the monitors read them *)
  let params = List.filter_map (fun (r : Core.reg) -> if r.r_kind = `Param then Some (r.r_name, S.var ("param#" ^ r.r_name) r.r_width) else None) pr.regs in
  (* a host value of several registers (Core.Host: word k of [name] is
     name#k) as the monitors read it: the words high first *)
  let host =
    List.filter_map
      (fun (n, _) ->
        match Core.Host.word n with
        | base, 0 ->
            let ws = List.filter_map (fun (m, v) -> match Core.Host.word m with b, k when b = base -> Some (k, v) | _ -> None) params in
            Some (base, S.concat_list (List.map snd (List.sort (fun (a, _) (b, _) -> compare b a) ws)))
        | _ -> None)
      params
  in
  last_params := List.map (fun (n, (v : S.t)) -> match List.assoc_opt n sb.widths with Some w when w <> v.width -> (n, S.zext v w) | _ -> (n, v)) host;
  let out = ref [] and nc = ref [] in
  let todo = ref [ [] ] in
  while !todo <> [] do
    let script = List.hd !todo in
    todo := List.tl !todo;
    let cx = mk_ctx sb script in
    let th = T.thread pr in
    cur_th := (fun () -> (th.pc, th.cur, th.blocks));
    vars_of := (fun () -> List.map (fun (r : Core.reg) -> (r.r_name, Hashtbl.find th.regs r.r_id)) pr.regs);
    List.iter
      (fun (r : Core.reg) ->
        let v =
          match (r.r_kind, List.assoc_opt r.r_name sb.start) with
          | `Param, _ -> List.assoc r.r_name params
          | _, Some k -> S.of_int ~width:r.r_width k
          | _ -> S.var ("v#" ^ r.r_name) r.r_width
        in
        Hashtbl.replace th.regs r.r_id (S.zext v 16))
      pr.regs;
    let restr = List.map (fun (n, f) -> match List.find_opt (fun (r : Core.reg) -> r.r_name = n) pr.regs with Some r -> f (S.extract (Hashtbl.find th.regs r.r_id) (r.r_width - 1) 0) | None -> failwith ("core frames: restrict: no reg " ^ n)) sb.restrict in
    cx.pc <- restr;
    T.begin_ th tr;
    let ending =
      try
        T.run cx th;
        match th.status with
        | CI.Done -> Some Done
        | CI.Failed e -> Some (Failed (string_of_int e))
        | _ -> Some (Other "blocked")
      with
      | Stop e -> Some e
      | Drop _ -> None
      | Bound m -> nc := ("bound: " ^ m) :: !nc; None
      | CI.Unsupported m -> nc := ("unsupported: " ^ m) :: !nc; None
    in
    (match ending with
     | Some ending ->
         Dfr.zend cx;
         let vars = List.map (fun (r : Core.reg) -> (r.r_name, S.extract (Hashtbl.find th.regs r.r_id) (r.r_width - 1) 0)) pr.regs in
         out := { variant = 0; pc = cx.pc; toks = List.rev cx.toks; ending; vars = ("~fits", S.ands cx.fits) :: vars; env = [] } :: !out
     | None -> ());
    todo := cx.alts @ !todo
  done;
  (List.rev !out, List.sort_uniq compare !nc)

(* the generic claim the core adds: a pushed word is within the width
   the standard gives it (the high bits 0) *)
let with_fits m (p : path) = ("pushed words within the protocol's width", var p "~fits") :: m p

let check ?assume (sb : subject) ~claim m =
  check_paths ?assume ~subject:("core " ^ sb.name) ~bound:sb.bound (fun () -> paths sb) ~claim (with_fits m)

let dump (sb : subject) =
  let ps, nc = paths sb in
  List.iteri (fun i (p : path) -> Printf.printf "path %d (%s) pc: %s\n  %s\n" i (show_ending p.ending) (String.concat " & " (List.map S.show p.pc)) (String.concat "\n  " (List.map show_tok p.toks))) ps;
  List.iter (Printf.printf "not covered: %s\n") nc

(* ---------------- the core subjects ---------------- *)
module B = Jscore_boards

let depth = Frames.depth

let subjects =
  [ subject ~name:"uart_tx" ~make:B.Uart.transmitter ~tx:"send_bytes" ~bound:(Printf.sprintf "%d characters" depth) ~fuel:(40 * depth) ~stop_after:depth ~lines:[ ("tx", "tx/rx") ] ~chans:[ ("tx_data", 8) ] ();
    subject ~name:"uart_rx" ~make:B.Uart.receiver ~tx:"receive_bytes" ~bound:(Printf.sprintf "%d characters" depth) ~fuel:(40 * depth) ~stop_after:depth ~lines:[ ("rx", "tx/rx") ] ~chans:[ ("rx_data", 9) ] ();
    subject ~name:"spi_target" ~make:B.Spi.target ~tx:"serve" ~bound:(Printf.sprintf "%d host words, CS anywhere" depth) ~fuel:(60 * depth) ~cuts:true ~stop_after:depth ~stop_blocks:[ "Command" ] ~lines:[]
      ~zip:[ ("miso/mosi", "miso", "mosi") ] ~chans:[ ("read_data", 8); ("writes", 16) ] ();
    (* dummy 0 is the core program's Bad_length (one Word of 1..16 clocks, W5d): the bound starts at 1 *)
    subject ~name:"qspi_read" ~make:B.Qspi.flash_reader ~tx:"fast_read_quad" ~bound:"length <= 2, 1 <= dummy <= 8" ~fuel:100 ~stop_after:99 ~lines:[ ("io0", "io0/io1") ] ~chans:[ ("data", 8) ]
      ~restrict:[ ("length", Frames.le 16 2); ("dummy", fun v -> S.band (Frames.le 8 8 v) (S.neq v (S.zero 8))) ] ();
    (* break_extra, mab_extra past 27000: the core program's Bad_param (W5d: the At_t window) *)
    subject ~name:"dmx_tx" ~make:B.Dmx512.transmitter ~tx:"transmit" ~bound:"one packet; length <= 2 or > 512; break_extra, mab_extra <= 27000" ~fuel:100 ~stop_after:99 ~stop_blocks:[ "packet" ]
      ~lines:[ ("dmx_tx", "dmx_tx/dmx_rx") ] ~chans:[ ("tx_lengths", 16); ("tx_slots", 8) ]
      ~restrict:[ ("break_extra", Frames.le 16 27000); ("mab_extra", Frames.le 16 27000) ]
      ~pop_restrict:[ ("tx_lengths", fun v -> S.bor (Frames.le 16 2 v) (S.ult (S.of_int ~width:16 512) v)) ] ();
    subject ~name:"i2c_target" ~make:B.I2c.node ~tx:"target" ~bound:(Printf.sprintf "%d host words; START / STOP at any instant" depth) ~fuel:80 ~cuts:true ~stop_after:depth ~stop_blocks:[ "t:Idle" ]
      ~lines:[ ("sda", "sda/sda") ] ~chans:[ ("read_data", 8); ("writes", 16) ] ();
    subject ~name:"qspi_poll" ~make:B.Qspi.flash_reader ~tx:"wait_ready" ~bound:"max_polls <= 2" ~fuel:100 ~stop_after:99 ~lines:[ ("io0", "io0/io1") ] ~restrict:[ ("max_polls", Frames.le 16 2) ] () ]

let find n = match List.find_opt (fun s -> s.name = n) subjects with Some s -> s | None -> failwith ("core frames: no subject " ^ n)

(* each subject's monitor: Frames' (the one definition), with its teeth run *)
let monitors : (string * string * (path -> (string * S.t) list) * (path -> S.t list) option) list =
  [ ("uart_tx", "8E1 encoder: every byte popped is sent exactly", Frames.Uart.tx, None);
    ("uart_rx", "8E1 decoder: valid char -> its byte; bad parity/stop -> error word", Frames.Uart.rx, None);
    ("spi_target", "mode 0 register target: command, writes to host, reads from host, CS anywhere", Frames.Spi.target, None);
    ("dmx_tx", "transmitter: BREAK, MAB, START code + slots 8N2 LSB first, <= 512", Frames.Dmx.tx, None);
    ("i2c_target", "target: address ACK, register writes to the host, reads from the host, NACK ends; START/STOP anywhere", Frames.I2c_target.target, Some Frames.I2c.assume);
    ("qspi_read", "1-1-4 fast read: CS#, 6Bh, address, dummy, data bytes", Frames.Qspi.read, None);
    ("qspi_poll", "status poll: CS#, 05h, WIP", Frames.Qspi.poll, None) ]

let all ?(only = []) () =
  List.concat_map
    (fun (n, claim, m, assume) ->
      if only <> [] && not (List.mem n only) then []
      else
        let sb = find n in
        let r = check ?assume sb ~claim m in
        Frames.mutant := true;
        let t = Fun.protect ~finally:(fun () -> Frames.mutant := false) (fun () -> check ?assume sb ~claim m) in
        let teeth =
          { r with Jsverif.Report.claim = "teeth: the monitor with one error is refuted"; bound = t.bound; time = t.time;
            status = (match t.status with Jsverif.Report.Refuted _ -> Jsverif.Report.Proved | Jsverif.Report.Proved -> Jsverif.Report.Refuted "the mutated monitor passed: the claim may be vacuous" | s -> s) }
        in
        [ r; teeth ])
    monitors

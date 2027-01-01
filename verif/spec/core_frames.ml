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
  cut_stops : int; (* the cut that ends the path at the next block entry (1: the first; 2: a cut starts the message, the next ends it) *)
  lines : (string * string) list; (* pin -> the monitor's line name *)
  zip : (string * string * string) list; (* a line of two ports: line, tx pin (oe, tx), rx pin (rx) *)
  chans : (string * int) list; (* channel -> the width the standard gives its words *)
  states : (string * string) list; (* block -> the monitor's state name (Again) *)
  restrict : (string * (S.t -> S.t)) list; (* a param's or var's start value: assumed *)
  start : (string * int) list; (* vars known at the start *)
  widths : (string * int) list; (* a param as the monitor reads it: its width *)
  lanes_line : string; (* a lanes line's slots (4 a cell) *)
  pop_restrict : (string * (S.t -> S.t)) list; (* the bound on a channel's words (as the monitor reads them): assumed *)
  stop_into : string list; (* end the path at the first entry of a block with one of these prefixes *)
  slots : string list; (* pins whose segments are time slots (1-Wire): a low then a release of some length is a written bit (1: the low shorter), a low before a read word the read slot's start, a longer low a pulse *)
}

let subject ?(cuts = false) ?(stop_blocks = []) ?(stop_at = []) ?(cut_stops = 1) ?(zip = []) ?(chans = []) ?(states = []) ?(restrict = []) ?(start = []) ?(widths = []) ?(lanes_line = "-/lanes") ?(pop_restrict = []) ?(stop_into = []) ?(slots = []) ~name ~make ~tx ~bound ~fuel ~stop_after ~lines () =
  { name; make; tx; bound; fuel; cuts; stop_after; stop_blocks; stop_at; cut_stops; lines; zip; chans; states; restrict; start; widths; lanes_line; pop_restrict; stop_into; slots }

exception Stop of ending
exception Drop of string (* not a run of the world (a Get with nothing to take, a Wait with nothing to end it) *)
exception Bound of string

(* a read word queued on a port *)
type rd = { rid : int; n : int; rep : bool; drive : bool; arb : bool; wd : S.t; mutable taken : int }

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
  mutable cut : int;
  mutable fits : S.t list; (* pushed words within their channel's width *)
  zipped : (string, (S.t * S.t) list * S.t list) Hashtbl.t; (* line -> its tx slots (oe, tx), rx reads *)
  lostf : (int, S.t) Hashtbl.t; (* per port: the last arbitration word's loss (its flag) *)
  behind : (int, int) Hashtbl.t; (* a clocked port (Clock_in): the clock falls to its queued words' end (a word of n bits put on an idle port ends at the (n+1)-th) *)
  deferred : (string, tok list) Hashtbl.t; (* clock pin -> drives queued behind a running word, due at its next fall *)
  slot_low : (int, int list) Hashtbl.t; (* a slots pin: the low segments put since it was released *)
  low_line : (int, unit) Hashtbl.t; (* a slots pin last left low (a drive token given) *)
}

let solver = Frame_tok.solver
let nq = ref 0

let feasible cx c =
  incr nq;
  if Frame_tok.debug then Printf.eprintf "q%d pc=%d %s\n%!" !nq (List.length cx.pc) (let x = S.show c in if String.length x > 300 then String.sub x 0 300 else x);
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
              (* a decision on stamps alone (when an edge came: the time a
                 thread's At counts from) is timing (3b): one branch, not
                 both *)
              let timing = S.vars v <> [] && List.for_all (fun (x, _) -> String.starts_with ~prefix:"stamp#" x) (S.vars v) in
              let t = feasible cx v in
              let f = if timing && t then false else feasible cx (S.bnot v) in
              let b = match (t, f) with true, true -> cx.alts <- List.rev (false :: cx.taken) :: cx.alts; true | true, false -> true | false, true -> false | false, false -> true in
              cx.taken <- b :: cx.taken;
              cx.pc <- (if b then v else S.bnot v) :: cx.pc;
              b)
    in
    (* the event this decision is about (a term of one event symbol) *)
    (match S.vars v with
     | [ (x, _) ] -> (
         match List.find_opt (fun ((s : S.t), _) -> match s.node with S.Var y -> y = x | _ -> false) cx.pend with
         | Some (_, k) ->
             let hi = match S.to_bool (S.subst (fun y -> if y = x then Some S.tru else None) v) with Some h -> b = h | None -> b in
             (match k with
              | `Data c -> emit cx (Avail (c, hi)); if not hi then cx.msgs <- cx.msgs + 1
              | `Armed -> if hi then (emit cx Cut; cx.cut <- cx.cut + 1)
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
    match e with
    | Flag p when Hashtbl.mem cx.lostf p.p_id -> Hashtbl.find cx.lostf p.p_id
    | _ ->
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
    let into = List.exists (fun p -> String.starts_with ~prefix:p cur) cx.sb.stop_into in
    if cx.toks <> [] && (into || cx.msgs >= cx.sb.stop_after || (cx.cut >= cx.sb.cut_stops) || (k >= 2 && List.mem cur cx.sb.stop_blocks) || stop_at) then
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
         if List.mem p.p_name cx.sb.slots then Hashtbl.remove cx.slot_low p.p_id;
         let n = const_n cx (ev n) in
         let _, wd = Cmd.item ~where:"frames" ~coder ~lanes item ~v:(ev v) ~n ~len:(S.zero 16) ~follow:false in
         if read then Hashtbl.replace cx.queues p.p_id (Option.value ~default:[] (Hashtbl.find_opt cx.queues p.p_id) @ [ { rid = id; n; rep; drive; arb = (match item with Word { check = `Arb; _ } -> true | _ -> false); wd; taken = 0 } ])
         else if rep then raise (CI.Unsupported "a repeating word that does not read")
         else
           for j = 0 to n - 1 do
             slot cx p ~oe:(S.of_bool drive) ~tx:(if drive then S.bit wd j else S.fls) ~rx:(fresh cx (Printf.sprintf "rx[%s]" p.p_name) 1)
           done
     | Seg { level; len } when List.mem p.p_name cx.sb.slots -> (
         let len = Option.value ~default:0 (S.to_int (ev len)) in
         let lows = Option.value ~default:[] (Hashtbl.find_opt cx.slot_low p.p_id) in
         match level with
         | `Low -> Hashtbl.replace cx.slot_low p.p_id (lows @ [ len ])
         | `Released -> (
             Hashtbl.remove cx.slot_low p.p_id;
             match lows with
             | [ lo ] when len > 0 -> slot cx p ~oe:S.tru ~tx:(S.of_bool (lo < len)) ~rx:(fresh cx (Printf.sprintf "rx[%s]" p.p_name) 1)
             | _ :: _ -> emit cx (Drv (p.p_name, Low)); emit cx (Drv (p.p_name, Released))
             | [] -> if Hashtbl.mem cx.low_line p.p_id then (Hashtbl.remove cx.low_line p.p_id; emit cx (Drv (p.p_name, Released))))
         | `High | `Follow _ ->
             Hashtbl.remove cx.slot_low p.p_id;
             if lows <> [] then emit cx (Drv (p.p_name, Low));
             Hashtbl.remove cx.low_line p.p_id;
             if level = `High then emit cx (Drv (p.p_name, High)))
     | Seg { level; _ } -> (
         let drv l =
           (* a segment queued behind a word on a port clocked by a pin
              we drive (Clock_in): it starts after the word, at the
              clock's next fall; a fall of a pin flushes what waits on it *)
           match coder with
           | Some { timing = Clock_in { clock; _ }; _ } when Option.value ~default:0 (Hashtbl.find_opt cx.behind p.p_id) > 0 ->
               Hashtbl.replace cx.deferred clock.p_name (Option.value ~default:[] (Hashtbl.find_opt cx.deferred clock.p_name) @ [ Drv (p.p_name, l) ])
           | _ ->
               emit cx (Drv (p.p_name, l));
               if l = Low then (
                 let ended = ref false in
                 Hashtbl.iter
                   (fun pid (c : Core.coder) ->
                     match (c.timing, Hashtbl.find_opt cx.behind pid) with
                     | Clock_in { clock; _ }, Some r when clock.p_name = p.p_name && r > 0 -> Hashtbl.replace cx.behind pid (r - 1); if r = 1 then ended := true
                     | _ -> ())
                   cx.coders;
                 if !ended then (
                   List.iter (emit cx) (Option.value ~default:[] (Hashtbl.find_opt cx.deferred p.p_name));
                   Hashtbl.remove cx.deferred p.p_name))
         in
         match level with `Low -> drv Low | `High -> drv High | `Released -> drv Released | `Follow _ -> ()));
    (match (item, coder) with
     | Word { n; _ }, Some { timing = Clock_in _; _ } ->
         let n = Option.value ~default:1 (S.to_int (ev n)) and r = Option.value ~default:0 (Hashtbl.find_opt cx.behind p.p_id) in
         Hashtbl.replace cx.behind p.p_id (if r = 0 then n + 1 else r + n)
     | _ -> ());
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
    else if r.arb && r.drive then (
      (* an arbitration word (check Arb): a bit we leave recessive and
         read dominant is lost; the word goes on as a read (undriven) from
         the next bit; the port's flag (lost) is the loss *)
      let lost =
        List.fold_left
          (fun (lost, j) b ->
            let oe = S.bnot lost and tx = S.bit r.wd j in
            slot cx p ~oe ~tx ~rx:b;
            (S.bor lost (S.band (S.bnot (S.band oe (S.bnot tx))) (S.bnot b)), j + 1))
          (S.fls, 0) rx
        |> fst
      in
      Hashtbl.replace cx.lostf p.p_id lost)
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
    steps = 0; msgs = 0; cut = 0; fits = []; zipped = Hashtbl.create 2; lostf = Hashtbl.create 2; behind = Hashtbl.create 2; deferred = Hashtbl.create 2; slot_low = Hashtbl.create 2; low_line = Hashtbl.create 2 }

(* the paths of a subject's transaction *)
(* a slots pin's written bit: If (e, a 1's slot, a 0's slot) (the low
   shorter than the release in the first, longer in the second) is the
   slot of bit e, one 1-bit driven word whose token is that slot (the Seg
   decode, without a path per value of e) *)
let slot_words (sb : subject) (pr : Core.process) =
  let seg_slot = function
    | [ Core.Put (p, Seg { level = `Low; len = K a }, None); Put (p', Seg { level = `Released; len = K b }, None) ] when p.p_id = p'.p_id && List.mem p.p_name sb.slots -> Some (p, a < b)
    | _ -> None
  in
  let rec stmts l =
    List.map
      (function
        | Core.If (e, a, b) as st -> (
            match (seg_slot a, seg_slot b) with
            | Some (p, true), Some (p', false) when p.p_id = p'.p_id ->
                Core.Put (p, Word { v = e; n = K 1; drive = true; read = false; check = `No; rep = false; last = false; raw = false; alt = false }, None)
            | _ -> ( match st with If (e, a, b) -> If (e, stmts a, stmts b) | s -> s))
        | s -> s)
      l
  in
  if sb.slots = [] then pr
  else { pr with transactions = List.map (fun (t : Core.transaction) -> { t with blocks = List.map (fun (b : Core.block) -> { b with body = stmts b.body }) t.blocks }) pr.transactions }

let paths (sb : subject) : path list * string list =
  let pr = marked (slot_words sb (sb.make ())) in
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

(* SPI controller, mode 0 (SCK idles low, sample on the rise), MSB first:
   one byte each way per transaction, CS low around it, SCK 60 MHz / 20.
   A proof subject only (no board has a one-byte FIFO controller): the old
   DSL's verif/protocols/spi_ctrl in the core (r5 W10c). *)
let spi_ctrl () =
  let open Core in
  let open Jscore.Lib in
  let module L = Jscore.Lib_clocked in
  let sck = pin "sck" and mosi = pin "mosi" and miso = pin "miso" and cs_n = pin "cs_n" in
  proc "spi_controller" [ (sck, `Out); (mosi, `Out); (miso, `In); (cs_n, `Out) ] (fun () ->
      let tx_data = chan ~to_host:false "tx_data" and rx_data = chan ~to_host:true "rx_data" in
      let out_byte = var "out_byte" 8 and in_byte = var "in_byte" 8 in
      let spi = L.line ~rx:miso ~stretch:None ~sample:Rise ~t_low:(K 10) ~t_high:(K 10) sck in
      [ { tr_name = "exchange";
          blocks =
            [ { name = "init";
                body =
                  [ Config (mosi, spi); Config (cs_n, L.seg_pin ~idle:High ()); Pop (tx_data, out_byte); L.set_level cs_n `Low;
                    Put (mosi, L.xfer_word ~last:true (R out_byte) 8, None); Get (mosi, in_byte, 8); delay 10; L.set_level cs_n `High; Push (rx_data, R in_byte) ] } ] } ])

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
    subject ~name:"spi_ctrl" ~make:spi_ctrl ~tx:"exchange" ~bound:"1 byte (the transaction)" ~fuel:100 ~stop_after:99 ~lines:[ ("mosi", "mosi/miso") ] ~chans:[ ("tx_data", 8); ("rx_data", 8) ] ();
    subject ~name:"dmx_rx" ~make:B.Dmx512.receiver ~tx:"receive_packets" ~bound:"a packet to its 2nd slot; BREAK at any instant; first_slot, footprint <= 512 (E1.11 addresses)" ~fuel:200 ~cuts:true ~cut_stops:2
      ~stop_after:99 ~stop_blocks:[ "Waiting"; "Start_t"; "Slot_t" ] ~stop_at:[ ("slot_no", 3) ] ~lines:[ ("dmx_rx", "dmx_tx/dmx_rx") ] ~chans:[ ("rx_slots", 8); ("rx_status", 16) ]
      ~restrict:[ ("first_slot", Frames.le 16 512); ("footprint", Frames.le 16 512) ] ();
    subject ~name:"i2c_ctrl" ~make:B.I2c.node ~tx:"read_register" ~bound:"the transaction; a lost address byte to the target role's first block" ~fuel:600 ~stop_after:99 ~stop_into:[ "l:" ]
      ~lines:[ ("sda", "sda/sda") ] ~chans:[ ("read_data", 8); ("writes", 16) ] ();
    subject ~name:"ow_command" ~make:B.Onewire.master ~tx:"command" ~bound:"writes <= 1, reads <= 2; every ROM command, crc_last; pullup 0 or up to 4000 cycles (longer: the same, counted down in a loop: timing); standard speed at the start" ~fuel:600 ~stop_after:99
      ~start:[ ("fast", 0) ] ~restrict:[ ("writes", Frames.le 8 1); ("reads", Frames.le 8 2); ("pullup", Frames.le 16 4000); ("pullup#1", fun v -> S.eq v (S.zero v.width)) ] ~slots:[ "dq" ] ~lines:[ ("dq", "dq/dq") ] ~chans:[ ("tx_bytes", 8); ("rx_bytes", 8) ] ();
    subject ~name:"ow_search" ~make:B.Onewire.master ~tx:"search_first" ~bound:"search_first: the command and the first 4 id bits; either speed" ~fuel:600 ~stop_after:99
      ~stop_at:[ ("idx", 5) ] ~states:[ ("f:bit2", "0") (* the id-bit loop: the old machine's state 0 *) ] ~slots:[ "dq" ] ~lines:[ ("dq", "dq/dq") ] ();
    subject ~name:"qspi_poll" ~make:B.Qspi.flash_reader ~tx:"wait_ready" ~bound:"max_polls <= 2" ~fuel:100 ~stop_after:99 ~lines:[ ("io0", "io0/io1") ] ~restrict:[ ("max_polls", Frames.le 16 2) ] () ]

(* ---------------- concrete runs on a bus (CAN) ----------------
   A subject whose world is concrete: the bus is a function of the bit
   (another node's frame, wired-AND with ours, one bit flipped per
   variant) and the host's words are given, so each variant is one run.
   The run is the core interpreter's (Core_interp: the port's coder with
   its Linecoder rows, the stuff bits and the port's flags, the timing),
   on the bus; the tokens are sampled off the pins: bit k of the line at
   t0 + k * bit + sample (t0: the SOF, ours or the bus's), our level the
   transceiver's tx (1 recessive), the bus its rx. The path ends at a
   block of [w_states] (a machine state the monitor names). *)
module Wire = struct
  module Bits = Hardcaml.Bits
  module Bd = Jscore.Board

  type sub = {
    w_name : string;
    w_make : unit -> Core.process;
    w_tx : string;
    w_bound : string;
    variants : int;
    bus : int -> (int -> bool) * int; (* variant -> the other node's level at bit k, the flipped bit (-1: none) *)
    t0 : [ `Ours | `At of int ]; (* bit 0's start: our SOF, or a cycle *)
    host : (string * int list) list; (* words pushed before the start *)
    joins : (string * int) list; (* a channel's host value: n words, low first *)
    w_states : (string * string) list; (* block -> the monitor's state name *)
    line : string;
    tx_pin : string;
    rx_pin : string;
    bit : int;
    sample : int;
    max_cycles : int;
    w_vars : string list;
    settle : (string * int) list; (* a state whose path ends once the bus has been recessive this many bits (the frame's end: CAN's ACK delimiter and EOF) *)
  }

  let run (w : sub) v : path =
    let pr = w.w_make () in
    let b = Bd.make ("frames_" ^ w.w_name) [ (pr.pr_name, pr) ] in
    let name = pr.pr_name in
    let c = CI.create_board b in
    let txp = Bd.phys b (name, w.tx_pin) and rxp = Bd.phys b (name, w.rx_pin) in
    let other, flip = w.bus v in
    List.iter (fun (ch, ws) -> List.iter (fun x -> ignore (CI.push c name ch (Bits.of_int ~width:16 x))) ws) w.host;
    CI.start c name w.w_tx;
    let toks = ref [] in
    let emit t = toks := t :: !toks in
    let t0 = ref (match w.t0 with `At n -> Some n | `Ours -> None) in
    let popped = Hashtbl.create 2 and got = Hashtbl.create 2 in
    let joined ch tbl x =
      let n = Option.value ~default:1 (List.assoc_opt ch w.joins) in
      let l = Option.value ~default:[] (Hashtbl.find_opt tbl ch) @ [ x ] in
      if List.length l = n then (Hashtbl.replace tbl ch []; Some (S.concat_list (List.rev_map (S.of_int ~width:16) l))) else (Hashtbl.replace tbl ch l; None)
    in
    let levels = Array.make CI.pins true in
    let ending = ref None and cyc = ref 0 and last = ref "" and settling = ref None and quiet = ref 0 in
    let host_q = List.map (fun (ch, ws) -> (ch, ref ws)) w.host in
    while !ending = None do
      let o = CI.outputs c in
      let ours = (not o.(txp).enable) || o.(txp).value in
      if !t0 = None && not ours then t0 := Some !cyc;
      let bus, k =
        match !t0 with
        | Some t0 when !cyc >= t0 ->
            let k = (!cyc - t0) / w.bit in
            ((ours && other k) <> (k = flip), Some k)
        | _ -> (ours, None)
      in
      (match (k, !t0) with
       | Some k, Some t0 when !cyc = t0 + (k * w.bit) + w.sample ->
           emit (Bit { line = w.line; oe = S.tru; tx = S.of_bool ours; rx = S.of_bool bus });
           quiet := if bus then !quiet + 1 else 0;
           (match !settling with Some (st, n) when !quiet >= n || not bus -> ending := Some (Again st) | _ -> ())
       | _ -> ());
      levels.(rxp) <- bus;
      ignore (CI.step c (Array.copy levels));
      List.iter
        (fun (ch, q) ->
          let left = CI.level c name ch in
          while List.length !q > left do
            (match !q with x :: r -> q := r; (match joined ch popped x with Some x -> emit (Popped (ch, x)) | None -> ()) | [] -> ())
          done)
        host_q;
      List.iter
        (fun (ch : Core.chan) ->
          if ch.to_host then
            let rec drain () = match CI.pop c name ch.c_name with Some x -> (match joined ch.c_name got (Bits.to_int x) with Some x -> emit (Pushed (ch.c_name, x)) | None -> ()); drain () | None -> () in
            drain ())
        pr.chans;
      let cur = (CI.inst c name).th.cur in
      if cur <> !last then (
        last := cur;
        match List.assoc_opt cur w.w_states with
        | Some st when !settling = None -> (
            match List.assoc_opt st w.settle with Some n when !quiet < n -> settling := Some (st, n) | _ -> ending := Some (Again st))
        | _ -> ());
      (match CI.status c name with CI.Done -> ending := Some Done | CI.Failed e -> ending := Some (Failed (string_of_int e)) | _ -> ());
      incr cyc;
      if !cyc > w.max_cycles then ending := Some (Other "the cycle bound")
    done;
    let vars = List.map (fun n -> (n, S.of_int ~width:1 (Bits.to_int (CI.read c name n)))) w.w_vars in
    { variant = v; pc = []; toks = List.rev !toks; ending = Option.get !ending; vars; env = [] }

  (* the world as the standard has it: the bus is built unmutated *)
  let paths (w : sub) =
    let m = !Frames.mutant in
    Frames.mutant := false;
    let ps = Fun.protect ~finally:(fun () -> Frames.mutant := m) (fun () -> List.init w.variants (run w)) in
    (ps, [])

  let check (w : sub) ~claim m = check_paths ~subject:("core " ^ w.w_name) ~bound:w.w_bound (fun () -> paths w) ~claim m

  module F = Frames.Can

  let wire f = let w, ack, _ = F.wire f ~ack:true in (Array.of_list w, ack)
  let at a k = k >= Array.length a || a.(k)
  let entries f = List.map (fun e -> Option.get (S.to_int e)) (F.entries f)

  let can ~name ~bound ~variants ~bus ?(t0 = `Ours) ?(host = []) () =
    { w_name = name; w_make = B.Can.can_node; w_tx = "node"; w_bound = bound; variants; bus; t0; host; joins = [ ("tx_queue", 7); ("rx_frames", 7) ];
      w_states = [ ("Intermission", "10"); ("Inter_send", "10"); ("Error_flag", "5"); ("Overload", "8") ]; line = F.line; tx_pin = "can_tx"; rx_pin = "can_rx"; bit = 120; sample = 60;
      max_cycles = 60000; w_vars = [ "pending" ]; settle = [ ("10", 8) ] }

  (* the bus's frame starts once the node is idle (11 recessive bits) *)
  let rx_start = `At 2000

  let subjects =
    [ can ~name:"can_rx" ~bound:(Printf.sprintf "one base data frame (ID 07F, DLC 1, 00) on the bus; each one bit flip or none (%d runs)" (1 + F.wlen F.base)) ~variants:(1 + F.wlen F.base)
        ~bus:(fun v -> let w, _ = wire F.base in (at w, v - 1)) ~t0:rx_start ();
      can ~name:"can_rx_ext" ~bound:(Printf.sprintf "one extended remote frame (ID 400/3FFFF, DLC 2); each one bit flip or none (%d runs)" (1 + F.wlen F.remote)) ~variants:(1 + F.wlen F.remote)
        ~bus:(fun v -> let w, _ = wire F.remote in (at w, v - 1)) ~t0:rx_start ();
      can ~name:"can_tx" ~bound:(Printf.sprintf "one base data frame (ID 07F, DLC 1, 00) from the host, alone on the bus; ACK either x each one bit flip or none (%d runs)" (F.tx_variants F.base))
        ~variants:(F.tx_variants F.base) ~host:[ ("tx_queue", entries F.base) ]
        ~bus:(fun v -> let _, ack = wire F.base in let nack, flip = F.tx_case F.base v in ((fun k -> k <> ack || nack), flip)) ();
      can ~name:"can_tx_ext" ~bound:(Printf.sprintf "one extended data frame (ID 155/0F0F0, DLC 9 = 8 bytes), alone; ACK either x each one bit flip or none (%d runs)" (F.tx_variants F.ext))
        ~variants:(F.tx_variants F.ext) ~host:[ ("tx_queue", entries F.ext) ]
        ~bus:(fun v -> let _, ack = wire F.ext in let nack, flip = F.tx_case F.ext v in ((fun k -> k <> ack || nack), flip)) ();
      can ~name:"can_arb" ~bound:"we send ID 123, another node ID 122 (DLC 2): we lose at the ID's last bit" ~variants:1 ~host:[ ("tx_queue", entries F.loser) ]
        ~bus:(fun _ -> let w, _ = wire F.winner in (at w, -1)) () ]

  let monitors =
    [ ("can_rx", "receiver: F decoded and delivered, ACK driven; a single flipped bit never delivers another frame", F.rx F.base);
      ("can_rx_ext", "receiver, extended remote frame: as can_rx", F.rx F.remote);
      ("can_tx", "transmitter: F encoded and stuffed, EOF; ACK error; bit error; arbitration loss stops driving", F.tx F.base);
      ("can_tx_ext", "transmitter, extended, DLC 9: as can_tx (8 data bytes)", F.tx F.ext);
      ("can_arb", "arbitration lost: stop driving at the bit, ACK the winner, deliver it, ours stays pending", F.arb F.loser F.winner) ]

  let find n = List.find (fun s -> s.w_name = n) subjects

  (* each variant's failing claims, concretely *)
  let failing (w : sub) m =
    let ps, _ = paths w in
    List.iter
      (fun (p : path) ->
        let bad = List.filter_map (fun (n, c) -> if S.to_bool c = Some true then None else Some n) (m p) in
        if bad <> [] then Printf.printf "variant %d (%s, %d bits): %s\n" p.variant (show_ending p.ending) (List.length (bits_of w.line p.toks)) (String.concat "; " bad))
      ps

  let dump (w : sub) v =
    let p = run w v in
    Printf.printf "variant %d (%s)\n  %s\n" v (show_ending p.ending) (String.concat "\n  " (List.map show_tok p.toks))
end

let find n = match List.find_opt (fun s -> s.name = n) subjects with Some s -> s | None -> failwith ("core frames: no subject " ^ n)

(* each subject's monitor: Frames' (the one definition), with its teeth run *)
let monitors : (string * string * (path -> (string * S.t) list) * (path -> S.t list) option) list =
  [ ("uart_tx", "8E1 encoder: every byte popped is sent exactly", Frames.Uart.tx, None);
    ("uart_rx", "8E1 decoder: valid char -> its byte; bad parity/stop -> error word", Frames.Uart.rx, None);
    ("spi_target", "mode 0 register target: command, writes to host, reads from host, CS anywhere", Frames.Spi.target, None);
    ("dmx_tx", "transmitter: BREAK, MAB, START code + slots 8N2 LSB first, <= 512", Frames.Dmx.tx, None);
    ("i2c_target", "target: address ACK, register writes to the host, reads from the host, NACK ends; START/STOP anywhere", Frames.I2c_target.target, Some Frames.I2c.assume);
    ("qspi_read", "1-1-4 fast read: CS#, 6Bh, address, dummy, data bytes", Frames.Qspi.read, None);
    ("qspi_poll", "status poll: CS#, 05h, WIP", Frames.Qspi.poll, None);
    ("spi_ctrl", "mode 0 controller: CS frames 8 bits MSB first, both ways", Frames.Spi.controller, None);
    ("dmx_rx", "receiver: START code filter, slot window, framing, short MAB", Frames.Dmx.rx, None);
    ("ow_command", "reset/presence, ROM command LSB first, ROM id, writes, reads, CRC-8, strong pullup", Frames.Onewire.command, None);
    ("ow_search", "search: F0/EC, per id bit two reads and the direction written", Frames.Onewire.search, None);
    ("i2c_ctrl", "register read: S addr A reg A Sr addr A data N P; NACK, arbitration, busy, stretch", Frames.I2c.read_register, Some Frames.I2c.assume) ]

let teeth_of (r : Jsverif.Report.t) (t : Jsverif.Report.t) =
  { r with Jsverif.Report.claim = "teeth: the monitor with one error is refuted"; bound = t.bound; time = t.time;
    status = (match t.status with Jsverif.Report.Refuted _ -> Jsverif.Report.Proved | Jsverif.Report.Proved -> Jsverif.Report.Refuted "the mutated monitor passed: the claim may be vacuous" | s -> s) }

let all ?(only = []) () =
  List.concat_map
    (fun (n, claim, m) ->
      if only <> [] && not (List.mem n only) then []
      else
        let w = Wire.find n in
        let r = Wire.check w ~claim m in
        Frames.mutant := true;
        let t = Fun.protect ~finally:(fun () -> Frames.mutant := false) (fun () -> Wire.check w ~claim m) in
        [ r; teeth_of r t ])
    Wire.monitors
  @ List.concat_map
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

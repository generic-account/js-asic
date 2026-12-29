(* Translation validation of one compiled instance: its ISA A program (from
   the certificate) against its IR (Irsem), block by block.

   Cuts: the transaction entries and the machine states the certificate
   gives an address for (its block correspondence). From each cut both
   sides run symbolically to the next cuts (Irsem / Isa_exec), over the
   same named inputs. The cut's invariant: every var word live there (on
   the IR side) is in its home (certificate) — plus, found by a Houdini
   fixpoint, registers / page words / flags that hold one constant on
   every path into the cut (the clean-up pass relies on such facts). All
   else starts as fresh junk, so a proof holds whatever it holds.

   Obligation per pair of paths (ISA i, IR j) with compatible decisions
   (wait outcomes, stream takes): under both path conditions,
   - the same steps in order: drives, waits, holds, hunts, host words
     popped (by channel) and pushed (their values, to the channel's width);
   - per line, the same slots: who drives, and the bit driven;
   - the same end: done (results and the vars the next transaction may
     read in their homes), the same fail, or the same next cut with its
     invariant.
   One SMT query per pair: path conditions and not the obligation, unsat.
   Not yet: an ~on firing in the middle of a block (only the handler's
   code from its entry is checked), the host's stop, timing (the
   checker's), and what Unsupported lists. *)
module S = Jsverif.Smt
module E = Jsverif.Irsem
module R = Jsverif.Report
module X = Isa_exec
module B = Js_asic.Bisa
open Protodsl.Ir

(* ---------------- The IR's world ---------------- *)

let lines_of (p : process) =
  let out = ref [] in
  Jscompile.Target.process_nodes p (function Send (l, _) | Receive (l, _, _) -> out := (E.Names.line_key l, l) :: !out | _ -> ());
  !out

let chans_of (p : process) =
  let out = ref [] in
  let add (c : channel) = if not (List.mem_assoc c.chan_id !out) then out := (c.chan_id, c) :: !out in
  let rec ex (x : expr) = (match x.e with Has_data (c, _) | Has_room (c, _) -> add c | _ -> ()); List.iter ex (Jscompile.Target.sub_exprs x) in
  Jscompile.Target.process_nodes p (fun n ->
      (match n with Pop (c, _) | Push (c, _) -> add c | Stream { ch; into; _ } -> add ch; Option.iter add into | _ -> ());
      List.iter ex (Jscompile.Target.node_exprs n));
  !out

(* ---------------- Events, normalised for comparison ---------------- *)

let norm (evs : E.ev list) =
  let flat = List.concat_map (function E.Pop (c, l) -> List.map (fun e -> E.Pop (c, [ e ])) l | E.Push (c, l) -> List.map (fun e -> E.Push (c, [ e ])) l | e -> [ e ]) evs in
  let rec merge = function
    | E.Hold :: (E.Hold :: _ as r) -> merge r
    | E.Wait (k, false) :: (E.Wait (k', _) :: _ as r) when k = k' -> merge r
    | x :: r -> x :: merge r
    | [] -> []
  in
  merge flat

(* a drive of a line's tx pin to the level the pin is known to have
   (a no-op on the wire): its line's idle right after a frame on the line
   (the barrel's held level at a send's end), at a transaction's start
   (pins rest when a transaction ends: a line's tx at its idle, when the
   lines on the pin agree), or the level of the drive before; and a
   released pulse segment where the pin is released (a delay) *)
(* tx pins the ISA program only ever drives (DRV) to their line's idle:
   between items the port drives them at idle (idle_drv), so their level
   is idle at every cut, and a DRV to idle is no change *)
let idle_only = ref (fun (_ : int) -> false)

(* each line's tx pin and idle, by the line's (port) name *)
let tx_pins (lines : (string * line) list) = List.filter_map (fun (k, (l : line)) -> match l.tx with Some p -> Some (!E.line_alias k, (p.pin_id, l.idle)) | None -> None) lines

(* the tx pins at their idle (pins shared by lines of one idle only),
   filtered by [f] *)
let idle_levels ?(f = fun _ -> true) lines =
  let tx_of = tx_pins lines in
  List.sort_uniq compare (List.map (fun (_, (p, _)) -> p) tx_of)
  |> List.filter_map (fun p -> if not (f p) then None else match List.sort_uniq compare (List.filter_map (fun (_, (q, i)) -> if q = p then Some i else None) tx_of) with [ i ] -> Some (p, i) | _ -> None)

(* drop drives of a line's tx pin to the level it is known to have; the
   known levels at the start: [start] (the cut's, a fixpoint in
   run_instance), else all tx pins at idle when [at_rest] (a transaction
   entry), else the idle-only pins. Returns the events and the levels
   known at the end. *)
let idle_track ?(at_rest = false) ?start (lines : (string * line) list) evs =
  let tx_of = tx_pins lines in
  let is_tx pin = List.exists (fun (_, (p, _)) -> p = pin) tx_of in
  let rest = match start with Some k -> k | None -> if at_rest then idle_levels lines else idle_levels ~f:(fun p -> !idle_only p) lines in
  let after_frame known line = match List.assoc_opt line tx_of with Some (p, idle) -> (p, idle) :: List.remove_assoc p known | None -> known in
  let rec go known acc = function
    | [] -> (List.rev acc, known)
    | (E.Slot { line; _ } as e) :: r -> go (after_frame known line) (e :: acc) r
    | (E.Seg { sline; level; _ } as e) :: r -> (
        (* a segment holds its level; the pin idles once the line's
           segments end. A released one where the pin is released is a
           delay (timing) and no drive: dropped *)
        let pin = Option.map fst (List.assoc_opt sline tx_of) in
        let known' = match r with E.Seg { sline = l'; _ } :: _ when l' = sline -> (match pin with Some p -> (p, level) :: List.remove_assoc p known | None -> known) | _ -> after_frame known sline in
        match pin with
        | Some p when level = Released && List.assoc_opt p known = Some Released -> go known' acc r
        | _ -> go known' (e :: acc) r)
    | (E.Drive (pin, lvl) as e) :: r when is_tx pin -> if List.assoc_opt pin known = Some lvl then go known acc r else go ((pin, lvl) :: List.remove_assoc pin known) (e :: acc) r
    | (E.Drive (pin, _) as e) :: r -> go (List.remove_assoc pin known) (e :: acc) r
    | e :: r -> go known (e :: acc) r
  in
  go rest [] evs

let drop_idle_drives ?at_rest ?start lines evs = fst (idle_track ?at_rest ?start lines evs)

let decisions evs = List.filter_map (function E.Wait (k, b) -> Some (k, b) | E.Avail (c, b) -> Some (string_of_int c, b) | _ -> None) evs
let globals evs = List.filter (function E.Slot _ | E.Sample _ -> false | _ -> true) evs
let slots evs = List.filter_map (function E.Slot { line; oe; tx; _ } -> Some (line, oe, tx) | _ -> None) evs

let rec prefix a b = match (a, b) with [], _ | _, [] -> true | x :: r, y :: s -> x = y && prefix r s

(* ---------------- Cuts ---------------- *)

(* a loop head (the certificate's [loop]): the loop's item, its
   ancestors, how to go on, the frame state of its first arrival, and
   which of its state's parts stay constant (an IR-side Houdini) *)
type lp = {
  item : node;
  anc : node list;
  resume : E.st -> E.fs -> S.t -> (E.st * E.fout) list;
  fs0 : E.fs;
  rem0 : S.t;
  mode : [ `Head | `Body ];
  mutable consts : string list;
}

type ircut = { cid : int; kont : E.frame list; tx : int; label : string (* t.m.s *); addrs : int list; lp : lp option }

(* ---------------- Loop heads: the state of a loop ----------------
   The parts of a frame state (and the passes left) a loop carries, by
   name, wide ones in 16-bit pieces; and the frame state with them
   replaced by fresh symbols (the cut's generalisation) *)
let pieces name (t : S.t) = if t.width <= 16 then [ (name, t) ] else List.init (E.chunks t.width) (fun k -> (Printf.sprintf "%s.%d" name k, S.extract t (min (t.width - 1) ((16 * k) + 15)) (16 * k)))

let loop_comps (fs : E.fs) (rem : S.t) =
  pieces "rem" rem
  @ [ ("lost", fs.lost); ("mon_err", fs.mon_err); ("char_ok", fs.char_ok); ("char_bad_stop", fs.char_bad_stop); ("stuff_err", fs.stuff_err); ("last_rx", fs.last_rx); ("run_sym", fs.run_sym) ]
  @ (match fs.run_bit with Some b -> [ ("run_bit", b) ] | None -> [])
  @ (match fs.nrzi with Some b -> [ ("nrzi", b) ] | None -> [])
  @ (match fs.bsh with Some b -> [ ("bsh", b) ] | None -> [])
  @ (match fs.chars with Some (_, par) -> [ ("par", par) ] | None -> [])
  @ List.concat (List.mapi (fun i (c : E.crc) -> pieces (Printf.sprintf "crc%d" i) c.c_reg) fs.crcs)

(* what must be the same at every arrival *)
let loop_shape (fs : E.fs) =
  ( (fs.lkey, fs.lsb, fs.ours, fs.arb, fs.mon, fs.readback, fs.initiator),
    (fs.stuff, fs.char_cfg, Option.map fst fs.chars, fs.run_bit <> None, fs.nrzi <> None, fs.bsh <> None),
    List.map (fun (c : E.crc) -> (c.c_width, c.c_poly)) fs.crcs )

let loop_sym cid name width = S.var (Printf.sprintf "L%d.%s" cid name) width

(* the generalised frame state and passes left: comps not in [consts]
   become fresh symbols *)
let loop_gen cid (lp : lp) =
  let fs0 = lp.fs0 in
  let g name (t : S.t) =
    if List.mem name lp.consts then t
    else if t.width <= 16 then loop_sym cid name t.width
    else S.concat_list (List.rev (List.map (fun (n, (x : S.t)) -> if List.mem n lp.consts then x else loop_sym cid n x.width) (pieces name t)))
  in
  let fs =
    { fs0 with
      lost = g "lost" fs0.lost; mon_err = g "mon_err" fs0.mon_err; char_ok = g "char_ok" fs0.char_ok; char_bad_stop = g "char_bad_stop" fs0.char_bad_stop;
      stuff_err = g "stuff_err" fs0.stuff_err; last_rx = g "last_rx" fs0.last_rx; run_sym = g "run_sym" fs0.run_sym;
      run_bit = Option.map (g "run_bit") fs0.run_bit; nrzi = Option.map (g "nrzi") fs0.nrzi; bsh = Option.map (g "bsh") fs0.bsh;
      chars = Option.map (fun (n, par) -> (n, g "par" par)) fs0.chars;
      crcs = List.mapi (fun i (c : E.crc) -> { c with c_reg = g (Printf.sprintf "crc%d" i) c.c_reg }) fs0.crcs }
  in
  (fs, g "rem" lp.rem0)

(* a relation between an ISA location and a loop comp: the location's
   value is the comp zero-extended (z), MSB-aligned (h: shifted up to
   bit 15), or equal (f: a 1-bit flag) *)
let rel_form form (x : S.t) =
  match form with
  | 'z' -> S.zext x 16
  | 'h' -> S.concat x (S.zero (16 - x.width))
  | 'r' -> S.zext (if x.width = 1 then x else S.concat_list (List.init x.width (fun i -> S.bit x i))) 16 (* reflected (an LSB-first CRC's state) *)
  | _ -> x


(* a port's shape at a cut: its queued results' sizes, the repeating
   word (size, flags), idle, drop, mode *)
type pkey = { kres : int list; krep : (int * B.pf) option; kidle : bool; kdrop : bool; kmode : int option; karmed : bool }

type key = { ons : (int * int) option list; lr : int option; fresh : (int * pkey) list }

type cut = {
  ir : ircut;
  addr : int;
  key : key;
  mutable cands : (string * S.t) list; (* location -> constant *)
  mutable lrel : (string * char * string) list; (* at a loop head: location, form, loop comp (rel_form) *)
  mutable handler : bool;
}

type result = {
  reports : R.t list;
}

let trace = Sys.getenv_opt "JS_TV_TRACE" = Some "1"

let loc_names = List.init 8 (fun i -> Printf.sprintf "r%d" i) @ [ "Z"; "C"; "N"; "P" ]

let run_instance ?(log = fun (_ : string) -> ()) (solver : S.Solver.s) (cert : Cert.t) (inst : instance) : R.t list =
  let t0 = Unix.gettimeofday () in
  (* JS_TV_DEADLINE: seconds for the explorations (both sides); past it
     they end their paths as bounded, so a run still gives a verdict *)
  (match Sys.getenv_opt "JS_TV_DEADLINE" with Some d -> E.deadline := t0 +. float_of_string d | None -> ());
  let p = inst.process in
  let lines = lines_of p and chans = chans_of p in
  (idle_only :=
     fun pin ->
       let idles = List.filter_map (fun (_, (l : line)) -> match l.tx with Some t when t.pin_id = pin -> Some l.idle | _ -> None) lines |> List.sort_uniq compare in
       match idles with
       | [ idle ] ->
           let ports = List.filter_map (fun (c, id) -> if id = pin then Some c else None) cert.pins in
           ports <> []
           && Array.for_all
                (function
                  | Js_asic.Bisa.Drv { p; level } when List.mem p ports -> (match level with 0 -> Protodsl.Ir.Low | 1 -> High | _ -> Released) = idle
                  | _ -> true)
                cert.ops
       | _ -> false);
  (* the condition unit: the entries as the lowering numbers them
     (Cond_net.prescan first), checked against the certificate's; IR
     conditions get the canonical names the ISA side gives the sources *)
  let module CN = Protodsl.Cond_net in
  let cn = CN.create () in
  let cond_issues = ref [] in
  (try CN.prescan cn p with CN.Unsupported m -> cond_issues := ("conditions: " ^ m) :: !cond_issues);
  let canon1 (x : expr) =
    match x.e with
    | Has_data (c, _) -> Printf.sprintf "data:%d" c.chan_id
    | Has_room (c, _) -> Printf.sprintf "room:%d" c.chan_id
    | _ -> (
        match CN.use cn x with
        | Level k | Fired k -> Printf.sprintf "cond%d" k
        | Pin_low q -> Printf.sprintf "pinlow%d" q.pin_id
        | Always -> "true"
        | Never -> "never")
  in
  let canon (x : expr) =
    try
      let chs = List.filter CN.is_chan (CN.or_terms x) in
      if chs = [] then canon1 x else X.wait_key (List.map canon1 chs @ match CN.wait_cond x with Some c -> [ canon1 c ] | None -> [])
    with CN.Unsupported _ | Jscompile.Target.Unsupported _ -> Jscompile.Barrel_lower.show_cond x
  in
  E.canon := Some canon;
  (let src : CN.src -> string = function Pin q -> Printf.sprintf "P%d" q.pin_id | Flag v -> Printf.sprintf "F%d" v | Ent e -> Printf.sprintf "E%d" e | Zero -> "Z" in
   List.iteri
     (fun k (e : CN.entry) ->
       match List.assoc_opt k cert.conds with
       | Some (a, b, lut, held, thr, ts) ->
           if (a, b, lut, held, ts) <> (src e.a, src e.b, e.lut, e.mode = Held, e.tick) || thr <> (match e.thr with Static n -> n | Runtime _ -> -1) then
             cond_issues := Printf.sprintf "condition entry %d: the certificate's is not the prescan's" k :: !cond_issues
       | None -> ())
     cn.es);
  (* lines on two ports (a tx pin and an rx pin) *)
  let split = List.sort_uniq compare (List.filter_map (fun (pt, k) -> if List.exists (fun (q, k') -> q <> pt && k' = k) cert.ports then Some k else None) cert.ports) in
  E.split_lines := split;
  (* pulse lines made of segments (OUT seg on their port) *)
  let soft = Array.to_list cert.ops |> List.filter_map (function B.Out { p; f; _ } when f.seg -> List.assoc_opt p cert.ports | _ -> None) |> List.sort_uniq compare in
  E.soft_lines := soft;
  (* a segment length in its port's counts: the IR's cycles, rounded as
     the timing model does (Barrel_model.in_ticks), 12 bits *)
  let tick_of_line l = match List.find_opt (fun (_, k) -> k = l) cert.ports with Some (pt, _) -> Option.value ~default:1 (List.assoc_opt pt cert.ticks) | None -> 1 in
  let rec in_ticks u (t : S.t) =
    match S.to_int t with
    | Some c -> S.of_int ~width:16 (Protodsl.Barrel_model.in_ticks u c land 0xFFF)
    | None -> (match S.ite_parts t with Some (c, a, b) -> S.ite c (in_ticks u a) (in_ticks u b) | None -> failwith "tv: a run-time segment length")
  in
  (* channels an OUTC sends from: it waits for a word (the host keeps
     ahead of it), it does not send 0s *)
  let outc_chans = Array.to_list cert.ops |> List.filter_map (function Js_asic.Bisa.Outc { ch; _ } -> List.assoc_opt ch cert.chans | _ -> None) in
  (* lines sharing a port (a send-only and a two-way line on one pin):
     the port's first key, as the ISA names its slots *)
  (E.line_alias := fun k -> match List.find_opt (fun (_, k') -> k' = k) cert.ports with Some (pt, _) -> (match List.assoc_opt pt cert.ports with Some k0 -> k0 | None -> k) | None -> k);
  let line_of_port pt =
    match List.assoc_opt pt cert.ports with
    | Some k -> (match List.assoc_opt k lines with Some l -> l | None -> failwith ("tv: no IR line " ^ k))
    | None -> failwith (Printf.sprintf "tv: port %d not in the certificate" pt)
  in
  let chan_of id = match List.assoc_opt id chans with Some c -> c | None -> failwith (Printf.sprintf "tv: no IR channel %d" id) in
  let txs = Array.of_list p.transactions in
  let machines = Array.map Jscompile.Barrel_cert.machines_of txs in
  let vars = E.process_vars p in
  let width_of id = List.assoc id vars in
  let words_of id = List.init (E.chunks (width_of id)) (fun k -> (id, k)) in
  let results =
    let out = ref [] in
    let rec ex (x : expr) = (match x.e with Reg (Result, _, id) -> if not (List.mem id !out) then out := id :: !out | _ -> ()); List.iter ex (Jscompile.Target.sub_exprs x) in
    Jscompile.Target.process_nodes p (fun n -> List.iter ex (Jscompile.Target.node_exprs n));
    !out
  in
  let params =
    let out = ref [] in
    let rec ex (x : expr) = (match x.e with Reg (Param, _, id) -> if not (List.mem_assoc id !out) then out := (id, x.width) :: !out | _ -> ()); List.iter ex (Jscompile.Target.sub_exprs x) in
    Jscompile.Target.process_nodes p (fun n -> List.iter ex (Jscompile.Target.node_exprs n));
    !out
  in
  let home w = List.assoc_opt w cert.homes in
  let handler_addrs = List.map snd cert.handlers and state_addrs = List.map snd cert.states @ List.map snd cert.entries in
  let cert = if Sys.getenv_opt "JS_TV_LOOPS" = Some "0" then { cert with Cert.loops = [] } else cert in
  (* software hunts: kept where the IR hunts that pattern on that line *)
  let cert =
    let hunts = ref [] in
    Jscompile.Target.process_nodes p (function
      | Receive (l, Some h, _) -> (
          match E.const_int h.pattern with
          | Some pat ->
              let w = h.pattern.width in
              let rev v = List.fold_left (fun a i -> if v land (1 lsl i) <> 0 then a lor (1 lsl (w - 1 - i)) else a) 0 (List.init w Fun.id) in
              hunts := (!E.line_alias (E.Names.line_key l), w, if l.bit_order = Lsb_first then rev pat else pat) :: !hunts
          | None -> ())
      | _ -> ());
    let port_key pt = match List.assoc_opt pt cert.ports with Some k -> !E.line_alias k | None -> "" in
    { cert with shunts = List.filter (fun (_, (_, pt, w, wire)) -> List.mem (port_key pt, w, wire) !hunts) cert.shunts }
  in
  (* the ISA stops at every cut address: entries, states, handlers and loop heads *)
  let cut_addrs = List.map snd cert.entries @ List.map snd cert.states @ List.map snd cert.handlers @ List.map (fun (_, (a, _)) -> a) cert.loops |> List.sort_uniq compare in
  (* the IR cut of a machine-state kont *)
  let state_of tx (k : E.frame list) =
    match k with
    | E.Steps body :: (E.Mach { m; states; _ } :: _) -> (
        match Jscompile.Barrel_cert.index_q m machines.(tx) with
        | Some mi -> (
            match List.find_opt (fun (_, b) -> b == body) states with Some (s, _) -> Some (mi, s) | None -> None)
        | None -> None)
    | _ -> None
  in
  let addrs_of tx k =
    match state_of tx k with
    | Some (mi, s) -> List.filter_map (fun ((t, m, s'), a) -> if t = tx && m = mi && s' = s then Some a else None) cert.states
    | None -> []
  in
  (* ---- IR cuts: discovered from the entries ---- *)
  let ircuts : ircut list ref = ref [] in
  let ir_paths : (int, E.path list) Hashtbl.t = Hashtbl.create 16 in
  let find_ircut tx k =
    match List.find_opt (fun c -> c.lp = None && c.tx = tx && List.length c.kont = List.length k && List.for_all2 (fun a b -> match (a, b) with E.Steps x, E.Steps y -> x == y | E.Mach x, E.Mach y -> x.m == y.m | _ -> false) c.kont k) !ircuts with
    | Some c -> c
    | None ->
        let label = match state_of tx k with Some (mi, s) -> Printf.sprintf "t%d.m%d.s%d" tx mi s | None -> Printf.sprintf "t%d" tx in
        let c = { cid = List.length !ircuts; kont = k; tx; label; addrs = (match k with [ E.Steps _ ] -> [] | _ -> addrs_of tx k); lp = None } in
        ircuts := !ircuts @ [ c ];
        c
  in
  (* loop heads: the certificate's, by the item's pre-order index *)
  let tx_nodes = Array.map (fun (t : transaction) -> let l = ref [] in List.iter (Jscompile.Target.iter_node (fun n -> l := n :: !l)) t.body; List.rev !l) txs in
  let heads_at tx k = List.filter_map (fun ((t, k'), x) -> if t = tx && k' = k then Some x else None) cert.loops in
  let loop_of tx n = match Jscompile.Barrel_cert.index_q n tx_nodes.(tx) with Some k -> heads_at tx k | None -> [] in
  (* a node the program holds twice (one OCaml value in both arms of a
     branch: modbus's char items under 8N2 and 8E1) is two loops: its
     places are the pre-order indexes whose ancestors are the loop's
     [anc] (innermost first; Barrel_cert numbers the copies so). Copies
     with the same ancestors (siblings: sent's nibbles) are one IR loop
     cut (Irsem's key), with all their heads *)
  let loop_index tx item anc =
    let found = ref [] and i = ref 0 in
    let rec walk stack n =
      let k = !i in
      incr i;
      (if n == item then
         let rec prefix a b = match (a, b) with [], _ -> true | x :: a', y :: b' -> x == y && prefix a' b' | _ :: _, [] -> false in
         if prefix anc stack then found := k :: !found);
      List.iter (List.iter (walk (n :: stack))) (Jscompile.Target.arms n)
    in
    List.iter (walk []) txs.(tx).body;
    match List.rev !found with [] -> ( match Jscompile.Barrel_cert.index_q item tx_nodes.(tx) with Some k -> [ k ] | None -> [ -1 ]) | l -> l
  in
  let same_kont a b = List.length a = List.length b && List.for_all2 (fun a b -> match (a, b) with E.Steps x, E.Steps y -> x == y | E.Mach x, E.Mach y -> x.m == y.m | _ -> false) a b in
  let find_loopcut tx (fin : E.fin) =
    match fin with
    | E.At_loop { item; anc; rem; fs; resume; lkont } -> (
        let same (l : lp) = l.item == item && List.length l.anc = List.length anc && List.for_all2 ( == ) l.anc anc && l.fs0.lkey = fs.lkey in
        match List.find_opt (fun c -> c.tx = tx && (match c.lp with Some l -> same l && same_kont c.kont lkont | None -> false)) !ircuts with
        | Some c -> c
        | None ->
            let ks = loop_index tx item anc in
            let k = List.hd ks in
            let heads = List.concat_map (heads_at tx) ks in
            let mode = match heads with (_, true) :: _ -> `Body | _ -> `Head in
            let consts = List.filter_map (fun (n, (t : S.t)) -> if S.is_const t && n <> "rem" then Some n else None) (loop_comps fs rem) in
            let c =
              { cid = List.length !ircuts; kont = lkont; tx; label = Printf.sprintf "t%d.loop%d" tx k; addrs = List.map fst heads;
                lp = Some { item; anc; resume; fs0 = fs; rem0 = rem; mode; consts } }
            in
            ircuts := !ircuts @ [ c ];
            c)
    | _ -> invalid_arg "find_loopcut"
  in
  (* the IR cut a path ends at (a state or a loop head) *)
  let target_of tx (fin : E.fin) = match fin with E.At_state k -> Some (find_ircut tx k) | E.At_loop _ -> Some (find_loopcut tx fin) | _ -> None in
  (* stop at a state with an address, unless nothing happened yet and the
     ISA is already there (the entry and the start state at one address) *)
  let self_addrs c = match c.kont with [ E.Steps _ ] -> List.filter_map (fun (t, a) -> if t = c.tx then Some a else None) cert.entries | _ -> c.addrs in
  let oracle c =
    { E.default_oracle with
      underrun = (fun id -> not (List.mem id outc_chans));
      on_state = (fun st k -> let a = addrs_of c.tx k in a <> [] && not (st.evs = [] && List.exists (fun x -> List.mem x (self_addrs c)) a));
      loop = (fun _ n -> match loop_of c.tx n with (_, true) :: _ -> `Body | (_, false) :: _ -> `Head | [] -> `No);
      merge = Sys.getenv_opt "JS_TV_IR_MERGE" <> Some "0";
      bitrun = (fun n -> match Jscompile.Barrel_cert.index_q n tx_nodes.(c.tx) with Some k -> List.assoc_opt (c.tx, k) cert.bitruns | None -> None) }
  in
  (* pins rest when a transaction ends, however it ends (proto.mli,
     Pins; the reference's rest_all): a pin a [drive] moves that is no
     line's tx and no line's clock goes to its rest, an output low, any
     other released (a line's tx and clock pins rest at the line's idle,
     which its port holds) *)
  let rest_drives =
    let ids (q : pin) = q.pin_id :: List.map (fun (m : pin) -> m.pin_id) (Jscompile.Target.members q) in
    let busy = List.concat_map (fun (_, (l : line)) -> (match l.tx with Some t -> ids t | None -> []) @ match l.timing with Clocked { clock; _ } -> ids clock | _ -> []) lines in
    let driven = ref [] in
    Jscompile.Target.process_nodes p (function Drive (q, _) -> if not (List.mem_assoc q.pin_id !driven) then driven := (q.pin_id, q) :: !driven | _ -> ());
    List.sort compare !driven
    |> List.filter_map (fun (id, (q : pin)) -> if List.mem id busy then None else Some (E.Drive (id, if q.kind = Output then Low else Released)))
  in
  let at_end (pa : E.path) = match pa.p_fin with E.Done | E.Failed _ -> { pa with p_evs = pa.p_evs @ rest_drives } | _ -> pa in
  let ir_paths_of (c : ircut) =
    E.forks := 0;
    let st = E.init ~fuel:3000 p in
    match c.lp with
    | None -> List.map at_end (E.run_from (oracle c) st c.kont)
    | Some lp ->
        let fs, rem = loop_gen c.cid lp in
        let st = if lp.mode = `Body then { st with pc = [ S.neq rem (S.zero rem.width) ] } else st in
        List.map at_end (E.run_loop (oracle c) st lp.resume fs rem c.kont)
  in
  let rec explore_ir ?(again = false) (c : ircut) =
    if again || not (Hashtbl.mem ir_paths c.cid) then (
      let t1 = Unix.gettimeofday () in
      let paths = ir_paths_of c in
      if trace then Printf.eprintf "tv: IR cut %d %s: %d paths, %.1fs\n%!" c.cid c.label (List.length paths) (Unix.gettimeofday () -. t1);
      Hashtbl.replace ir_paths c.cid paths;
      List.iter (fun (pa : E.path) -> match target_of c.tx pa.p_fin with Some tc -> explore_ir tc | None -> ()) paths)
  in
  let entry_cuts = List.map (fun (ti, a) -> (find_ircut ti [ E.Steps txs.(ti).body ], a)) cert.entries in
  List.iter (fun (c, _) -> explore_ir c) entry_cuts;
  (* loop heads: a comp stays constant while every arrival has its first
     value; the frame state's shape must be the same at every arrival *)
  let loop_issues = ref [] in
  let fix = ref true in
  while !fix do
    fix := false;
    List.iter
      (fun lc ->
        match lc.lp with
        | None -> ()
        | Some lp ->
            let arrivals =
              List.concat_map
                (fun c ->
                  List.filter_map
                    (fun (pa : E.path) -> match (pa.p_fin, target_of c.tx pa.p_fin) with E.At_loop x, Some t when t.cid = lc.cid -> Some (x.fs, x.rem) | _ -> None)
                    (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.cid)))
                !ircuts
            in
            let c0 = loop_comps lp.fs0 lp.rem0 in
            let keep =
              List.filter
                (fun n ->
                  let v0 = List.assoc n c0 in
                  List.for_all (fun (fs, rem) -> loop_shape fs <> loop_shape lp.fs0 || match List.assoc_opt n (loop_comps fs rem) with Some v -> v == v0 | None -> false) arrivals)
                lp.consts
            in
            if List.length keep <> List.length lp.consts then (
              lp.consts <- keep;
              explore_ir ~again:true lc;
              fix := true))
      !ircuts
  done;
  (* the shapes: every arrival's frame state as the first's *)
  List.iter
    (fun c ->
      List.iter
        (fun (pa : E.path) ->
          match (pa.p_fin, target_of c.tx pa.p_fin) with
          | E.At_loop { fs; _ }, Some ({ lp = Some lp; _ } as t) -> if loop_shape fs <> loop_shape lp.fs0 then loop_issues := Printf.sprintf "loop head %s: frame states of different shapes" t.label :: !loop_issues
          | _ -> ())
        (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.cid)))
    !ircuts;
  (* handlers: the kont after an ~on fires, from a cut inside its machine *)
  let handler_cuts =
    List.filter_map
      (fun ((ti, mi, hi), a) ->
        let m = List.nth machines.(ti) mi in
        let inside = List.find_opt (fun c -> c.tx = ti && List.exists (function E.Mach x -> x.m == m | _ -> false) c.kont) !ircuts in
        match inside with
        | None -> None
        | Some c ->
            let rec drop = function (E.Mach x as f) :: rest when x.m == m -> f :: rest | _ :: rest -> drop rest | [] -> [] in
            let suffix = drop c.kont in
            (match suffix with
            | E.Mach x :: _ -> (
                match List.nth_opt x.ons hi with
                | Some (_, target) -> (
                    match List.assoc_opt target x.states with
                    | Some body ->
                        let k = E.Steps body :: suffix in
                        let tc = find_ircut ti k in
                        explore_ir tc;
                        Some (tc, a, c)
                    | None -> None)
                | None -> None)
            | _ -> None))
      cert.handlers
  in
  (* ---- liveness of var words at IR cuts ---- *)
  let var_syms t = List.filter_map (fun (n, _) -> Scanf.sscanf_opt n "v%d.%d%!" (fun id k -> (id, k))) (S.vars t) in
  let word_val (vs : S.t E.IM.t) (id, k) =
    let v = E.IM.find id vs in
    S.extract v (min (v.width - 1) ((16 * k) + 15)) (16 * k)
  in
  let live : (int, (int * int) list) Hashtbl.t = Hashtbl.create 16 in
  let get_live c = Option.value ~default:[] (Hashtbl.find_opt live c.cid) in
  let entry_live () = List.sort_uniq compare (List.concat_map (fun (c, _) -> get_live c) entry_cuts) in
  let result_words = List.concat_map words_of results in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun c ->
        let paths = Option.value ~default:[] (Hashtbl.find_opt ir_paths c.cid) in
        let uses =
          List.concat_map
            (fun (pa : E.path) ->
              let evs = List.concat_map (function E.Slot { oe; tx; _ } -> var_syms oe @ var_syms tx | E.Seg { len; _ } -> var_syms len | E.Pop _ -> [] | E.Push (_, l) -> List.concat_map var_syms l | _ -> []) pa.p_evs in
              let pcs = List.concat_map var_syms pa.p_pc in
              let fin =
                match pa.p_fin with
                | E.At_state _ | E.At_loop _ ->
                    let tc = Option.get (target_of c.tx pa.p_fin) in
                    List.concat_map (fun w -> var_syms (word_val pa.p_vars w)) (get_live tc)
                    @ (match pa.p_fin with E.At_loop { fs; rem; _ } -> List.concat_map (fun (_, t) -> var_syms t) (loop_comps fs rem) | _ -> [])
                | E.Done -> List.concat_map (fun w -> var_syms (word_val pa.p_vars w)) (entry_live () @ result_words)
                | _ -> []
              in
              evs @ pcs @ fin)
            paths
        in
        let l = List.sort_uniq compare (get_live c @ uses) in
        if l <> get_live c then (Hashtbl.replace live c.cid l; changed := true))
      !ircuts;
    (* a handler's cut has its target's *)
    ()
  done;
  (* ---- relations at IR cuts (Houdini): var = param, var = var ----
     A var the lowering keeps in place of a param or of another var
     (clk_tdm := tdm, then tdm's uses read clk_tdm's home). Candidates:
     every same-width pair; a cut keeps those that hold after every IR
     path into it, assuming its sources' relations. Entry cuts and
     handler targets (entered at any point of a machine) have none, and
     an unexplored IR path (bound, stub) turns them all off. *)
  let rel_subst (r : (int * [ `P of int | `V of int ]) list) =
    if r = [] then Fun.id
    else
      let target v =
        match List.find_map (fun (v', t) -> match t with `P pid when v' = v -> Some (`P pid) | _ -> None) r with
        | Some t -> Some t
        | None -> List.find_map (fun (v', t) -> match t with `V u when v' = v && not (List.mem_assoc u r) -> Some (`V u) | _ -> None) r
      in
      let f name =
        match Scanf.sscanf_opt name "v%d.%d%!" (fun id k -> (id, k)) with
        | None -> None
        | Some (id, k) -> (
            match target id with
            | Some (`P pid) ->
                let w = List.assoc pid params in
                Some (S.extract (S.var (E.Names.param pid) w) (min (w - 1) ((16 * k) + 15)) (16 * k))
            | Some (`V u) -> Some (S.var (E.var_name u k) (min 16 (width_of u - (16 * k))))
            | None -> None)
      in
      S.subst f
  in
  let rel_of : (int, (int * [ `P of int | `V of int ]) list) Hashtbl.t = Hashtbl.create 16 in
  (let all_ok =
     Hashtbl.fold (fun _ ps ok -> ok && List.for_all (fun (pa : E.path) -> match pa.p_fin with E.Bound _ | E.Unsup _ -> false | _ -> true) ps) ir_paths true
   in
   let handler_targets = List.map (fun (tc, _, _) -> tc.cid) handler_cuts in
   let entry_ids = List.map (fun (c, _) -> c.cid) entry_cuts in
   let cands =
     List.concat_map
       (fun (v, w) ->
         List.filter_map (fun (pid, pw) -> if pw = w then Some (v, `P pid) else None) params
         @ List.filter_map (fun (u, uw) -> if uw = w && u < v then Some (v, `V u) else None) vars)
       vars
   in
   if all_ok then (
     List.iter (fun c -> Hashtbl.replace rel_of c.cid (if List.mem c.cid entry_ids || List.mem c.cid handler_targets then [] else cands)) !ircuts;
     let changed = ref true in
     while !changed do
       changed := false;
       List.iter
         (fun c ->
           let r = Option.value ~default:[] (Hashtbl.find_opt rel_of c.cid) in
           let sub = rel_subst r in
           List.iter
             (fun (pa : E.path) ->
               match pa.p_fin with
               | E.At_state _ | E.At_loop _ ->
                   let tc = Option.get (target_of c.tx pa.p_fin) in
                   let rt = Option.value ~default:[] (Hashtbl.find_opt rel_of tc.cid) in
                   let fv id = sub (E.IM.find id pa.p_vars) in
                   let keep = List.filter (fun (v, t) -> fv v == (match t with `P pid -> S.var (E.Names.param pid) (List.assoc pid params) | `V u -> fv u)) rt in
                   if List.length keep <> List.length rt then (Hashtbl.replace rel_of tc.cid keep; changed := true)
               | _ -> ())
             (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.cid)))
         !ircuts
     done));
  let rels c = Option.value ~default:[] (Hashtbl.find_opt rel_of c.cid) in
  (* ---- tx pin levels at the IR cuts (a Houdini fixpoint over the IR
     paths): entries start at rest, handler targets know nothing, the
     rest start with every tx pin at idle and keep a level only while
     every IR path into the cut ends with it *)
  let pin_of : (int, (int * Protodsl.Ir.level) list) Hashtbl.t = Hashtbl.create 16 in
  (let all_ok = Hashtbl.fold (fun _ ps ok -> ok && List.for_all (fun (pa : E.path) -> match pa.p_fin with E.Bound _ | E.Unsup _ -> false | _ -> true) ps) ir_paths true in
   let handler_targets = List.map (fun (tc, _, _) -> tc.cid) handler_cuts in
   let entry_ids = List.map (fun (c, _) -> c.cid) entry_cuts in
   let base = idle_levels ~f:(fun p -> !idle_only p) lines in
   List.iter
     (fun c ->
       Hashtbl.replace pin_of c.cid
         (if List.mem c.cid entry_ids then idle_levels lines else if List.mem c.cid handler_targets || not all_ok then base else idle_levels lines))
     !ircuts;
   if all_ok then (
     let changed = ref true in
     while !changed do
       changed := false;
       List.iter
         (fun c ->
           let start = Option.value ~default:[] (Hashtbl.find_opt pin_of c.cid) in
           List.iter
             (fun (pa : E.path) ->
               match target_of c.tx pa.p_fin with
               | Some tc when not (List.mem tc.cid entry_ids) ->
                   let _, known = idle_track ~start lines pa.p_evs in
                   let cur = Option.value ~default:[] (Hashtbl.find_opt pin_of tc.cid) in
                   let keep = List.filter (fun (p, l) -> List.assoc_opt p known = Some l || List.mem (p, l) base) cur in
                   if List.length keep <> List.length cur then (Hashtbl.replace pin_of tc.cid keep; changed := true)
               | _ -> ())
             (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.cid)))
         !ircuts
     done));
  let pin_start (c : ircut) = Option.value ~default:[] (Hashtbl.find_opt pin_of c.cid) in
  (* ---- ISA side ---- *)
  let env_page_init cutname off = S.var (Printf.sprintf "j.%s.pg%d" cutname off) 16 in
  let cuts : cut list ref = ref [] in
  let key_of (st : X.st) =
    { ons = Array.to_list st.ons; lr = st.lr;
      fresh = E.IM.bindings st.ports |> List.map (fun (p, (x : X.port)) -> (p, { kres = List.map List.length x.res; krep = Option.map (fun (w : X.word) -> (w.wn, w.wf)) x.rep; kidle = x.idle; kdrop = x.drop; kmode = x.mode; karmed = x.armed })) }
  in
  let find_cut ir addr key = List.find_opt (fun c -> c.ir.cid = ir.cid && c.addr = addr && c.key = key) !cuts in
  let cut_name c = Printf.sprintf "c%d_%d" c.ir.cid c.addr in
  (* a location set *)
  let set_loc (st : X.st) l v : X.st =
    match l with
    | "Z" -> { st with fl = { st.fl with z = v } } | "C" -> { st with fl = { st.fl with c = v } } | "N" -> { st with fl = { st.fl with n = v } } | "P" -> { st with fl = { st.fl with p = v } }
    | _ when String.starts_with ~prefix:"lost" l -> let p = int_of_string (String.sub l 4 (String.length l - 4)) in X.set_port st p { (X.port st p) with lost = v }
    | _ when String.starts_with ~prefix:"mis" l -> let p = int_of_string (String.sub l 3 (String.length l - 3)) in X.set_port st p { (X.port st p) with mis = v }
    | _ when l.[0] = 'r' -> X.setr st (int_of_string (String.sub l 1 1)) v
    | _ when String.starts_with ~prefix:"pg" l -> { st with page = E.IM.add (int_of_string (String.sub l 2 (String.length l - 2))) v st.page }
    | _ -> st
  in
  (* the initial ISA state of a cut *)
  let start_state c =
    let n = cut_name c in
    let lv = get_live c.ir in
    let r = Array.init 8 (fun i -> match List.assoc_opt (Printf.sprintf "r%d" i) c.cands with Some v -> v | None -> S.var (Printf.sprintf "j.%s.r%d" n i) 16) in
    let page = ref E.IM.empty in
    let wv (id, k) = S.zext (S.var (E.var_name id k) (min 16 (width_of id - (16 * k)))) 16 in
    List.iter
      (fun w ->
        match home w with
        | Some (Cert.Reg reg) -> r.(reg) <- wv w
        | Some (Cert.Page off) -> page := E.IM.add off (wv w) !page
        | None -> ())
      lv;
    (* params: their homes hold the IR's param values *)
    List.iter
      (fun (id, w) ->
        List.iter
          (fun k ->
            let v = S.zext (S.extract (S.var (E.Names.param id) w) (min (w - 1) ((16 * k) + 15)) (16 * k)) 16 in
            match home (id, k) with Some (Cert.Reg reg) -> r.(reg) <- v | Some (Cert.Page off) -> page := E.IM.add off v !page | None -> ())
          (List.init (E.chunks w) Fun.id))
      params;
    List.iter (fun (l, v) -> if String.length l > 2 && String.sub l 0 2 = "pg" then page := E.IM.add (int_of_string (String.sub l 2 (String.length l - 2))) v !page) c.cands;
    let fl name = match List.assoc_opt name c.cands with Some v -> v | None -> S.var (Printf.sprintf "j.%s.%s" n name) 1 in
    let ports =
      List.fold_left
        (fun m (pt, (k : pkey)) ->
          let res = List.mapi (fun i w -> List.init w (fun b -> S.var (Printf.sprintf "j.%s.res%d.%d.%d" n pt i b) 1)) k.kres in
          let rep = Option.map (fun (wn, (wf : B.pf)) -> { X.wn; wf; wtx = List.init wn (fun b -> if wf.tx then S.var (Printf.sprintf "j.%s.rep%d.%d" n pt b) 1 else S.fls) }) k.krep in
          E.IM.add pt { X.res; rep; lost = fl (Printf.sprintf "lost%d" pt); mis = fl (Printf.sprintf "mis%d" pt); idle = k.kidle; drop = k.kdrop; mode = k.kmode; armed = k.karmed; ahead = None } m)
        E.IM.empty c.key.fresh
    in
    let sflags = List.fold_left (fun m (k, v) -> E.IM.add k (match List.assoc_opt v vars with Some _ when List.mem (v, 0) lv -> S.bit (wv (v, 0)) 0 | _ -> fl (Printf.sprintf "sf%d" k)) m) E.IM.empty cert.flags in
    let st =
      { X.r; fl = { z = fl "Z"; c = fl "C"; n = fl "N"; p = fl "P" }; pc = c.addr; lr = c.key.lr; page = !page; ons = Array.of_list c.key.ons; ports; sflags; evs = []; cond = []; run = 0;
        samples = E.SM.empty; pos = E.SM.empty; fuel = 6000; ns = ""; fired = false; cph = E.IM.empty }
    in
    (* a loop head: its relations put the loop's symbols in their places *)
    match c.ir.lp with
    | None -> st
    | Some lp ->
        let ws = List.map (fun (n, (t : S.t)) -> (n, t.width)) (loop_comps lp.fs0 lp.rem0) in
        List.fold_left (fun st (l, form, comp) -> set_loc st l (rel_form form (loop_sym c.ir.cid comp (List.assoc comp ws)))) st (List.rev c.lrel)
  in
  let env c = { X.ops = cert.ops; cert; line_of_port; chan_of; cuts = cut_addrs; page_init = env_page_init (cut_name c); crc_wide = (fun i -> match List.assoc_opt i cert.polys with Some (w, _) -> w > 16 | None -> false); split } in
  (* the value of a location in a final state *)
  let loc_val (st : X.st) l =
    match l with
    | "Z" -> st.fl.z | "C" -> st.fl.c | "N" -> st.fl.n | "P" -> st.fl.p
    | _ when String.starts_with ~prefix:"lost" l -> (X.port st (int_of_string (String.sub l 4 (String.length l - 4)))).lost
    | _ when String.starts_with ~prefix:"mis" l -> (X.port st (int_of_string (String.sub l 3 (String.length l - 3)))).mis
    | _ when String.starts_with ~prefix:"sf" l -> (match E.IM.find_opt (int_of_string (String.sub l 2 (String.length l - 2))) st.sflags with Some v -> v | None -> S.var ("j.unknown." ^ l) 1)
    | _ when l.[0] = 'r' -> st.r.(int_of_string (String.sub l 1 1))
    | _ -> (match E.IM.find_opt (int_of_string (String.sub l 2 (String.length l - 2))) st.page with Some v -> v | None -> S.var ("j.unknown." ^ l) 16)
  in
  (* candidates at a new cut: the constant locations of the arriving state (not homes of live words) *)
  let initial_cands ir (st : X.st) =
    let homes_live = List.filter_map (fun w -> home w) (get_live ir) in
    let regs = List.filter_map (fun i -> if List.mem (Cert.Reg i) homes_live then None else if S.is_const st.r.(i) then Some (Printf.sprintf "r%d" i, st.r.(i)) else None) (List.init 8 Fun.id) in
    let flags = List.filter_map (fun (n, v) -> if S.is_const v then Some (n, v) else None) [ ("Z", st.fl.z); ("C", st.fl.c); ("N", st.fl.n); ("P", st.fl.p) ] in
    let pages = E.IM.bindings st.page |> List.filter_map (fun (off, v) -> if List.mem (Cert.Page off) homes_live then None else if S.is_const v then Some (Printf.sprintf "pg%d" off, v) else None) in
    let ports = E.IM.bindings st.ports |> List.concat_map (fun (pt, (x : X.port)) -> List.filter (fun (_, v) -> S.is_const v) [ (Printf.sprintf "lost%d" pt, x.lost); (Printf.sprintf "mis%d" pt, x.mis) ]) in
    let sfs = E.IM.bindings st.sflags |> List.filter_map (fun (k, v) -> if S.is_const v then Some (Printf.sprintf "sf%d" k, v) else None) in
    regs @ flags @ pages @ ports @ sfs
  in
  let isa_paths : (string, X.path list) Hashtbl.t = Hashtbl.create 16 in
  let explore_isa c =
    let k = cut_name c ^ String.concat "," (List.map fst c.cands) ^ "|" ^ String.concat "," (List.map (fun (l, f, n) -> Printf.sprintf "%s%c%s" l f n) c.lrel) in
    match Hashtbl.find_opt isa_paths k with
    | Some ps -> ps
    | None ->
        let t1 = Unix.gettimeofday () in
        let ps = X.explore (env c) (start_state c) in
        if trace then Printf.eprintf "tv: ISA cut %s@%d: %d paths, %.1fs\n%!" c.ir.label c.addr (List.length ps) (Unix.gettimeofday () -. t1);
        Hashtbl.replace isa_paths k ps;
        ps
  in
  (* the IR cuts an ISA path ending at [a] may meet, from cut [c] *)
  let targets c a =
    let paths = Option.value ~default:[] (Hashtbl.find_opt ir_paths c.ir.cid) in
    List.filter_map (fun (pa : E.path) -> match target_of c.ir.tx pa.p_fin with Some tc -> if List.mem a tc.addrs then Some tc else None | None -> None) paths
    |> List.sort_uniq (fun a b -> compare a.cid b.cid)
  in
  (* ---- loop heads: relations (Houdini, by models) ----
     Candidates: an ISA location (a register, a page word, a flag, a
     port flag) holds a loop comp in a form (rel_form). Kept while every
     pair of paths into the head (an ISA path, an IR path with the same
     decisions, their conditions satisfiable together) has it: one SMT
     query per pair finds a model where some fail, those go, until none
     does. *)
  let lrel_cands (tc : ircut) (st : X.st) =
    match tc.lp with
    | None -> []
    | Some lp ->
        let homes_live = List.filter_map (fun w -> home w) (get_live tc) in
        let comps = List.filter (fun (n, _) -> not (List.mem n lp.consts)) (loop_comps lp.fs0 lp.rem0) in
        let regs = List.filter_map (fun i -> if List.mem (Cert.Reg i) homes_live then None else Some (Printf.sprintf "r%d" i)) (List.init 8 Fun.id) in
        let pages = E.IM.bindings st.page |> List.filter_map (fun (off, _) -> if List.mem (Cert.Page off) homes_live then None else Some (Printf.sprintf "pg%d" off)) in
        let flags = [ "Z"; "C"; "N"; "P" ] @ List.concat_map (fun (pt, _) -> [ Printf.sprintf "lost%d" pt; Printf.sprintf "mis%d" pt ]) (E.IM.bindings st.ports) in
        List.concat_map
          (fun (n, (t : S.t)) ->
            List.concat_map (fun l -> (if t.width <= 16 then [ (l, 'z', n) ] else []) @ (if t.width < 16 then [ (l, 'h', n) ] else []) @ if t.width > 1 && t.width <= 16 then [ (l, 'r', n) ] else []) (regs @ pages)
            @ if t.width = 1 then List.map (fun l -> (l, 'f', n)) flags else [])
          comps
  in
  let rel_holds (st : X.st) comps (l, form, n) = match List.assoc_opt n comps with Some x -> S.eq (loc_val st l) (rel_form form x) | None -> S.fls in
  (* the pairs into loop head [tc] at [a] from cut [c] along ISA path [pa] *)
  let arrival_pairs c (pa : X.path) (tc : ircut) =
    let start = pin_start c.ir in
    let xd = decisions (norm (drop_idle_drives ~start lines pa.evs)) in
    List.filter_map
      (fun (ip : E.path) ->
        match (ip.p_fin, target_of c.ir.tx ip.p_fin) with
        | E.At_loop { fs; rem; _ }, Some t when t.cid = tc.cid && prefix xd (decisions (norm (drop_idle_drives ~start lines ip.p_evs))) -> Some (S.ands (pa.pc_cond @ ip.p_pc), loop_comps fs rem)
        | _ -> None)
      (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.ir.cid))
  in
  let refine_lrel c (pa : X.path) (tc : ircut) cands =
    (* past the deadline: no relations (sound: fewer facts assumed) *)
    if Unix.gettimeofday () > !E.deadline then [] else
    let sub = rel_subst (rels c.ir) in
    List.fold_left
      (fun cands (pc, comps) ->
        let rec go cands =
          if cands = [] then []
          else
            let terms = List.map (fun r -> (r, rel_holds pa.final comps r)) cands in
            let q = sub (S.band pc (S.bnot (S.ands (List.map snd terms)))) in
            if S.to_bool q = Some false then cands
            else
              match S.Solver.check solver q with
              | S.Solver.Unsat -> cands
              | S.Solver.Sat m ->
                  let ev = S.env_of m in
                  let keep = List.filter_map (fun (r, t) -> if S.to_bool (S.eval ev (sub t)) = Some true then Some r else None) terms in
                  if List.length keep = List.length cands then cands (* the model fails none: give up on all *) |> fun _ -> [] else go keep
              | S.Solver.Unknown _ -> []
        in
        go cands)
      cands (arrival_pairs c pa tc)
  in
  (* ---- the Houdini fixpoint ---- *)
  let work = Queue.create () in
  let add_cut ?(lrel = []) ir addr key cands handler =
    match find_cut ir addr key with
    | Some c -> c
    | None ->
        let c = { ir; addr; key; cands; handler; lrel } in
        cuts := !cuts @ [ c ];
        Queue.add c work;
        c
  in
  List.iter (fun (ir, a) -> ignore (add_cut ir a { ons = [ None; None; None; None ]; lr = None; fresh = [] } [] false)) entry_cuts;
  let handlers_added = ref [] in
  let rounds = ref 0 in
  while not (Queue.is_empty work) do
    incr rounds;
    let c = Queue.pop work in
    let ps = explore_isa c in
    List.iter
      (fun (pa : X.path) ->
        match pa.fin with
        | X.At a ->
            List.iter
              (fun tc ->
                let key = key_of pa.final in
                match find_cut tc a key with
                | None -> ignore (add_cut ~lrel:(refine_lrel c pa tc (lrel_cands tc pa.final)) tc a key (initial_cands tc pa.final) false)
                | Some c' ->
                    let keep = List.filter (fun (l, v) -> loc_val pa.final l == v) c'.cands in
                    let lkeep = if c'.lrel = [] then [] else refine_lrel c pa tc c'.lrel in
                    if List.length keep <> List.length c'.cands || List.length lkeep <> List.length c'.lrel then (c'.cands <- keep; c'.lrel <- lkeep; Queue.add c' work))
              (targets c a)
        | _ -> ())
      ps;
    (* handlers of machines this cut is inside: start them with its ~on table *)
    List.iter
      (fun (tc, ha, inside) ->
        if inside.cid = c.ir.cid && not (List.mem (ha, c.key) !handlers_added) then (
          handlers_added := (ha, c.key) :: !handlers_added;
          (* the entry that fired is spent; the ports are aborted by the handler *)
          let key = { c.key with ons = List.mapi (fun e x -> match x with Some (_, t) when t = ha -> ignore e; None | x -> x) c.key.ons } in
          (* its IR side: the arrival at the target state, nothing else; a
             target state with no address of its own (its code is the
             handler's) runs its body *)
          let hid = 1000 + tc.cid in
          Hashtbl.replace live hid (get_live tc);
          let st = E.init p in
          Hashtbl.replace ir_paths hid
            (if tc.addrs <> [] then [ { E.p_pc = []; p_evs = []; p_vars = st.vars; p_fin = E.At_state tc.kont; p_pos = E.SM.empty } ]
             else Option.value ~default:[] (Hashtbl.find_opt ir_paths tc.cid));
          ignore (add_cut { tc with cid = hid; label = tc.label ^ "(handler)"; addrs = [] } ha key [] true)))
      handler_cuts
  done;
  (* ---- obligations ---- *)
  if trace then Printf.eprintf "tv: %d cuts, Houdini done at %.1fs\n%!" (List.length !cuts) (Unix.gettimeofday () -. t0);
  let reports = ref [] in
  let nq = ref 0 and npairs = ref 0 and bounded = ref [] and unsup = ref [] and refuted = ref [] in
  let mask_entry ch e = (* the bits of entry [e] the channel has *)
    let w = (chan_of ch).chan_width in
    min 16 (max 0 (w - (16 * e)))
  in
  List.iter
    (fun c ->
      (* one counterexample per cut, a few per instance *)
      let n_before = List.length !refuted in
      let more () = List.length !refuted = n_before && n_before < 4 in
      let irps = Option.value ~default:[] (Hashtbl.find_opt ir_paths c.ir.cid) in
      let isaps = explore_isa c in
      (* the IR's relations at the cut, as assumptions *)
      let sub = rel_subst (rels c.ir) in
      let start = pin_start c.ir in
      let irn = List.map (fun (pa : E.path) -> (pa, norm (drop_idle_drives ~start lines pa.p_evs))) irps in
      List.iter
        (fun (xp : X.path) ->
          (match xp.fin with
          | X.Bound m -> bounded := Printf.sprintf "%s@%d ISA %s" c.ir.label c.addr m :: !bounded
          | X.Unsup m -> unsup := ("ISA " ^ m) :: !unsup
          | X.Stuck m when more () -> (
              incr nq;
              match S.Solver.check solver (sub (S.ands xp.pc_cond)) with
              | S.Solver.Sat _ -> refuted := Printf.sprintf "cut %s @%d: the ISA blocks for ever: %s\n ISA events: %s" c.ir.label c.addr m (String.concat "; " (List.map E.show_ev xp.evs)) :: !refuted
              | _ -> ())
          | _ -> ());
          let xe = norm (drop_idle_drives ~start lines xp.evs) in
          let xd = decisions xe in
          List.iter
            (fun ((ip : E.path), ie) ->
              (match ip.p_fin with E.Bound m -> bounded := Printf.sprintf "%s IR %s" c.ir.label m :: !bounded | E.Unsup m -> unsup := ("IR " ^ m) :: !unsup | _ -> ());
              let skip = match (xp.fin, ip.p_fin) with (X.Bound _ | X.Unsup _ | X.Stuck _), _ | _, (E.Bound _ | E.Unsup _) -> true | _ -> false in
              (* an ~on taken (the machine's start found its condition
                 true): the handler's own cut checks what follows *)
              let skip = skip || match xp.fin with X.At a -> List.mem a handler_addrs && not (List.mem a state_addrs) | _ -> false in
              (* the obligations' own deadline (15% after the explorations'): the pairs left are bounded *)
              let late = (not skip) && Unix.gettimeofday () > t0 +. ((!E.deadline -. t0) *. 1.15) in
              if late then bounded := Printf.sprintf "%s@%d obligations past the deadline" c.ir.label c.addr :: !bounded;
              if (not skip) && (not late) && prefix xd (decisions ie) && more () then (
                incr npairs;
                (* the obligation; None: the shapes differ *)
                let why = ref "" in
                let obl =
                  let ge = globals xe and gi = globals ie in
                  let shape_ok =
                    List.length ge = List.length gi
                    && List.for_all2
                         (fun a b ->
                           match (a, b) with
                           | E.Drive (p, l), E.Drive (p', l') -> p = p' && l = l'
                           | E.Wait (k, f), E.Wait (k', f') -> k = k' && f = f'
                           | E.Hold, E.Hold -> true
                           | E.Hunt l, E.Hunt l' -> l = l'
                           | E.Pop (ch, _), E.Pop (ch', _) -> ch = ch'
                           | E.Avail (ch, f), E.Avail (ch', f') -> ch = ch' && f = f'
                           | E.Push (ch, _), E.Push (ch', _) -> ch = ch'
                           | E.Fired i, E.Fired j -> i = j
                           | E.Seg a, E.Seg b -> a.sline = b.sline && a.level = b.level
                           | _ -> false)
                         ge gi
                  in
                  if not shape_ok then (
                    (* the first step that differs, and a few around it *)
                    let a = Array.of_list ge and b = Array.of_list gi in
                    let same x y = E.show_ev x = E.show_ev y in
                    let i = ref 0 in
                    while !i < Array.length a && !i < Array.length b && same a.(!i) b.(!i) do incr i done;
                    let win arr = let lo = max 0 (!i - 2) in String.concat "; " (List.map E.show_ev (Array.to_list (Array.sub arr lo (min (Array.length arr - lo) 6)))) in
                    why := Printf.sprintf "steps differ at step %d (ISA %d steps, IR %d):\n ISA: ... %s\n IR:  ... %s" !i (Array.length a) (Array.length b) (win a) (win b);
                    None)
                  else
                    let pushes =
                      let cnt = Hashtbl.create 4 in
                      List.concat
                        (List.map2
                           (fun a b ->
                             match (a, b) with
                             | E.Push (ch, [ x ]), E.Push (_, [ y ]) ->
                                 let e = Option.value ~default:0 (Hashtbl.find_opt cnt ch) in
                                 Hashtbl.replace cnt ch (e + 1);
                                 let nb = mask_entry ch (e mod E.chunks (chan_of ch).chan_width) in
                                 if nb = 0 then [] else [ S.eq (S.extract x (nb - 1) 0) (S.extract y (nb - 1) 0) ]
                             | E.Seg a, E.Seg b when a.level <> Released ->
                                 (* a released segment drives nothing: its length is timing *)
                                 [ S.eq a.len (in_ticks (tick_of_line a.sline) b.len) ]
                             | _ -> [])
                           ge gi)
                    in
                    let lines_used = List.sort_uniq compare (List.map (fun (l, _, _) -> l) (slots xe @ slots ie)) in
                    let slot_ok =
                      List.fold_left
                        (fun acc l ->
                          match acc with
                          | None -> None
                          | Some fs ->
                              (* a line on two ports: the tx port's driven slots in
                                 order (the rx side is its inputs' names); where
                                 its released slots fall against the rx port's
                                 is timing *)
                              let on_line (l', oe, _) = l' = l && not (List.mem l split && S.to_bool oe = Some false) in
                              let a = List.filter on_line (slots xe) and b = List.filter on_line (slots ie) in
                              if List.length a <> List.length b then (
                                why := Printf.sprintf "line %s: %d slots (ISA) vs %d (IR)" l (List.length a) (List.length b);
                                None)
                              else Some (fs @ List.map2 (fun (_, oa, ta) (_, ob, tb) -> S.band (S.eq oa ob) (S.implies oa (S.eq ta tb))) a b))
                        (Some []) lines_used
                    in
                    match slot_ok with
                    | None -> None
                    | Some sl ->
                        let fin =
                          match (xp.fin, ip.p_fin) with
                          | X.Done, E.Done ->
                              Some
                                (List.filter_map
                                   (fun w ->
                                     let iv = word_val ip.p_vars w in
                                     let xv = match home w with Some (Cert.Reg r) -> Some xp.final.r.(r) | Some (Cert.Page off) -> Some (match E.IM.find_opt off xp.final.page with Some v -> v | None -> env_page_init (cut_name c) off) | None -> None in
                                     Option.map (fun xv -> S.eq (S.extract xv (iv.width - 1) 0) iv) xv)
                                   (List.sort_uniq compare (entry_live () @ result_words)))
                          | X.Fail e, E.Failed e' when e = e' -> Some []
                          | X.At a, (E.At_state _ | E.At_loop _) ->
                              let tc = Option.get (target_of c.ir.tx ip.p_fin) in
                              if not (List.mem a tc.addrs) then (why := Printf.sprintf "ISA reaches %d, IR state %s (at %s)" a tc.label (String.concat "," (List.map string_of_int tc.addrs)); None)
                              else
                                Some
                                  (List.filter_map
                                     (fun w ->
                                       let iv = word_val ip.p_vars w in
                                       let xv = match home w with Some (Cert.Reg r) -> Some xp.final.r.(r) | Some (Cert.Page off) -> Some (match E.IM.find_opt off xp.final.page with Some v -> v | None -> env_page_init (cut_name c) off) | None -> None in
                                       Option.map (fun xv -> S.eq (S.extract xv (iv.width - 1) 0) iv) xv)
                                     (get_live tc))
                          | _ ->
                              why :=
                                Printf.sprintf "ends differ: ISA %s, IR %s"
                                  (match xp.fin with X.Done -> "done" | Fail e -> "fail " ^ string_of_int e | At a -> "at " ^ string_of_int a | _ -> "?")
                                  (match ip.p_fin with E.Done -> "done" | Failed e -> "fail " ^ string_of_int e | At_state _ | At_loop _ -> "state " ^ (Option.get (target_of c.ir.tx ip.p_fin)).label | _ -> "?");
                              None
                        in
                        Option.map (fun f -> S.ands (pushes @ sl @ f)) fin
                in
                (* the line's physics: a line reading the pin it drives sees
                   its own level when push-pull, and low when it pulls low
                   open-drain (wired AND); both sides get the assumption *)
                let phys =
                  List.concat_map
                    (function
                      | E.Slot { line; oe; tx; rx } -> (
                          match List.assoc_opt line lines with
                          | Some { tx = Some tp; rx = Some rp; _ } when tp.pin_id = rp.pin_id ->
                              if tp.kind = Open_drain then [ S.implies (S.band oe (S.bnot tx)) (S.bnot rx) ] else [ S.implies oe (S.eq rx tx) ]
                          | _ -> [])
                      | _ -> [])
                    (xe @ ie)
                in
                let pcs = S.ands (xp.pc_cond @ ip.p_pc @ phys) in
                let q = sub (match obl with Some o -> S.band pcs (S.bnot o) | None -> pcs) in
                if not (S.to_bool q = Some false) then (
                  incr nq;
                  match S.Solver.check solver q with
                  | S.Solver.Unsat -> ()
                  | S.Solver.Sat m ->
                      let ev = S.env_of m in
                      let show_evs l = String.concat "; " (List.map (fun e -> match e with E.Slot { oe; tx; rx; _ } -> Printf.sprintf "slot oe=%s tx=%s rx=%s" (S.show (S.eval ev oe)) (S.show (S.eval ev tx)) (S.show (S.eval ev rx)) | e -> E.show_ev e) l) in
                      refuted :=
                        Printf.sprintf "cut %s @%d: %s\n ISA events: %s\n IR events:  %s\n inputs: %s" c.ir.label c.addr
                          (if !why = "" then "values differ" else !why)
                          (show_evs xe) (show_evs ie)
                          (String.concat " " (List.map (fun (k, v) -> k ^ "=" ^ v) (List.filteri (fun i _ -> i < 24) m)))
                        :: !refuted
                  | S.Solver.Unknown x -> unsup := ("solver: " ^ x) :: !unsup)))
            irn)
        isaps)
    !cuts;
  (* the image's first start (Barrel_image.setup_segment): an entry's
     segment with its pre-run ops first must end as the entry's order
     does: registers, flags, page, each port register's last PCFG value,
     and the same steps *)
  let prerun_issues = ref [] and prerun_n = ref 0 in
  List.iter
    (fun (addr, (pre, n)) ->
      incr prerun_n;
      let order = pre @ List.filter (fun i -> not (List.mem i pre)) (List.init n Fun.id) in
      let env = { (env (List.hd !cuts)) with X.page_init = env_page_init "pre" } in
      let st0 =
        { X.r = Array.init 8 (fun i -> S.var (Printf.sprintf "j.pre.r%d" i) 16); fl = { z = S.var "j.pre.Z" 1; c = S.var "j.pre.C" 1; n = S.var "j.pre.N" 1; p = S.var "j.pre.P" 1 };
          pc = addr; lr = None; page = E.IM.empty; ons = Array.make 4 None; ports = E.IM.empty; sflags = E.IM.empty; evs = []; cond = []; run = 0; samples = E.SM.empty;
          pos = E.SM.empty; fuel = 100; ns = ""; fired = false; cph = E.IM.empty }
      in
      let run order =
        List.fold_left
          (fun acc i ->
            match acc with
            | None -> None
            | Some (st, cfg) -> (
                let a = addr + i in
                match cert.ops.(a) with
                | Js_asic.Bisa.Pcfg { p; reg; sub; b } when not (Js_asic.Bisa.is_cond_port p) ->
                    let v = match b with R r -> st.X.r.(r) | I k -> S.of_int ~width:16 (k land 0xFFFF) in
                    Some (st, ((p, reg, sub), v) :: List.remove_assoc (p, reg, sub) cfg)
                | _ -> (
                    match X.step env { st with X.pc = a } with
                    | [ Either.Left st' ] -> Some (st', cfg)
                    | _ | (exception _) -> None)))
          (Some (st0, [])) order
      in
      match (run (List.init n Fun.id), run order) with
      | Some (a, ca), Some (b, cb) ->
          let evs_ok = List.length a.evs = List.length b.evs && List.for_all2 (fun x y -> E.show_ev x = E.show_ev y) a.evs b.evs in
          let keys = List.sort_uniq compare (List.map fst ca @ List.map fst cb) in
          let pages = List.sort_uniq compare (List.map fst (E.IM.bindings a.page) @ List.map fst (E.IM.bindings b.page)) in
          let pg (st : X.st) o = match E.IM.find_opt o st.page with Some v -> v | None -> env.page_init o in
          let eqs =
            List.init 8 (fun i -> S.eq a.r.(i) b.r.(i))
            @ [ S.eq a.fl.z b.fl.z; S.eq a.fl.c b.fl.c; S.eq a.fl.n b.fl.n; S.eq a.fl.p b.fl.p ]
            @ List.map (fun o -> S.eq (pg a o) (pg b o)) pages
            @ List.map (fun k -> match (List.assoc_opt k ca, List.assoc_opt k cb) with Some x, Some y -> S.eq x y | _ -> S.fls) keys
          in
          incr nq;
          let same = evs_ok && match S.Solver.check solver (S.bnot (S.ands eqs)) with S.Solver.Unsat -> true | _ -> S.to_bool (S.ands eqs) = Some true in
          if not same then prerun_issues := Printf.sprintf "the pre-run of the entry at %d (ops %s first) ends unlike the entry's order" addr (String.concat "," (List.map string_of_int pre)) :: !prerun_issues
      | _ -> unsup := Printf.sprintf "the pre-run at %d: an op TV cannot run straight" addr :: !unsup)
    (if !cuts = [] then [] else cert.prerun);
  if !prerun_issues <> [] then refuted := !refuted @ [ String.concat "; " !prerun_issues ];
  unsup := !unsup @ List.sort_uniq compare !loop_issues;
  let dt = Unix.gettimeofday () -. t0 in
  let subject = cert.board ^ "/" ^ cert.instance in
  let n_isa = List.fold_left (fun s c -> s + List.length (explore_isa c)) 0 !cuts in
  let n_ir = List.fold_left (fun s c -> s + List.length (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.ir.cid))) 0 !cuts in
  let bound = Printf.sprintf "%d cuts, %d+%d paths, %d pairs, %d SMT" (List.length !cuts) n_isa n_ir !npairs !nq in
  log (Printf.sprintf "%s: %d Houdini rounds; cuts: %s" subject !rounds (String.concat " " (List.map (fun c -> Printf.sprintf "%s@%d[%s]" c.ir.label c.addr (String.concat "," (List.map (fun (l, v) -> l ^ "=" ^ S.show v) c.cands))) !cuts)));
  let uniq l = List.sort_uniq compare l in
  let status =
    if !refuted <> [] then R.Refuted (List.hd (List.rev !refuted))
    else if !cond_issues <> [] then R.Refuted (String.concat "; " (List.rev !cond_issues))
    else if !unsup <> [] then R.Stubbed ("unsupported (those paths unchecked): " ^ String.concat "; " (List.filteri (fun i _ -> i < 6) (uniq !unsup)))
    else R.Proved
  in
  let claim = "ISA A program = IR (ports, host, steps, next state)" in
  reports := [ { R.layer = "tv"; subject; claim; bound = (if !bounded = [] then bound else bound ^ " (bounded paths)"); status; time = dt } ];
  if !bounded <> [] then
    reports := !reports @ [ { R.layer = "tv"; subject; claim = "paths cut by the exploration bound"; bound = ""; status = R.Stubbed (String.concat "; " (List.filteri (fun i _ -> i < 6) (uniq !bounded))); time = 0. } ];
  !reports

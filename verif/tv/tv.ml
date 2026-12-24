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

let decisions evs = List.filter_map (function E.Wait (k, b) -> Some (k, b) | E.Avail (c, b) -> Some (string_of_int c, b) | _ -> None) evs
let globals evs = List.filter (function E.Slot _ | E.Sample _ -> false | _ -> true) evs
let slots evs = List.filter_map (function E.Slot { line; oe; tx; _ } -> Some (line, oe, tx) | _ -> None) evs

let rec prefix a b = match (a, b) with [], _ | _, [] -> true | x :: r, y :: s -> x = y && prefix r s

(* ---------------- Cuts ---------------- *)

type ircut = { cid : int; kont : E.frame list; tx : int; label : string (* t.m.s *); addrs : int list }

type key = { ons : (int * int) option list; lr : int option; fresh : (int * (bool * bool)) list (* port: fresh, receiving *) }

type cut = {
  ir : ircut;
  addr : int;
  key : key;
  mutable cands : (string * S.t) list; (* location -> constant *)
  mutable handler : bool;
}

type result = {
  reports : R.t list;
}

let loc_names = List.init 8 (fun i -> Printf.sprintf "r%d" i) @ [ "Z"; "C"; "N"; "P" ]

let run_instance ?(log = fun (_ : string) -> ()) (solver : S.Solver.s) (cert : Cert.t) (inst : instance) : R.t list =
  let t0 = Unix.gettimeofday () in
  let p = inst.process in
  let lines = lines_of p and chans = chans_of p in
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
  let cut_addrs = List.map snd cert.entries @ List.map snd cert.states @ List.map snd cert.handlers |> List.sort_uniq compare in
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
    match List.find_opt (fun c -> c.tx = tx && List.length c.kont = List.length k && List.for_all2 (fun a b -> match (a, b) with E.Steps x, E.Steps y -> x == y | E.Mach x, E.Mach y -> x.m == y.m | _ -> false) c.kont k) !ircuts with
    | Some c -> c
    | None ->
        let label = match state_of tx k with Some (mi, s) -> Printf.sprintf "t%d.m%d.s%d" tx mi s | None -> Printf.sprintf "t%d" tx in
        let c = { cid = List.length !ircuts; kont = k; tx; label; addrs = (match k with [ E.Steps _ ] -> [] | _ -> addrs_of tx k) } in
        ircuts := !ircuts @ [ c ];
        c
  in
  (* stop at a state with an address, unless nothing happened yet and the
     ISA is already there (the entry and the start state at one address) *)
  let self_addrs c = match c.kont with [ E.Steps _ ] -> List.filter_map (fun (t, a) -> if t = c.tx then Some a else None) cert.entries | _ -> c.addrs in
  let oracle c =
    { E.default_oracle with on_state = (fun st k -> let a = addrs_of c.tx k in a <> [] && not (st.evs = [] && List.exists (fun x -> List.mem x (self_addrs c)) a)) }
  in
  let rec explore_ir (c : ircut) =
    if not (Hashtbl.mem ir_paths c.cid) then (
      let st = E.init ~fuel:3000 p in
      let paths = E.run_from (oracle c) st c.kont in
      Hashtbl.replace ir_paths c.cid paths;
      List.iter (fun (pa : E.path) -> match pa.p_fin with E.At_state k -> explore_ir (find_ircut c.tx k) | _ -> ()) paths)
  in
  let entry_cuts = List.map (fun (ti, a) -> (find_ircut ti [ E.Steps txs.(ti).body ], a)) cert.entries in
  List.iter (fun (c, _) -> explore_ir c) entry_cuts;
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
              let evs = List.concat_map (function E.Slot { oe; tx; _ } -> var_syms oe @ var_syms tx | E.Pop _ -> [] | E.Push (_, l) -> List.concat_map var_syms l | _ -> []) pa.p_evs in
              let pcs = List.concat_map var_syms pa.p_pc in
              let fin =
                match pa.p_fin with
                | E.At_state k ->
                    let tc = find_ircut c.tx k in
                    List.concat_map (fun w -> var_syms (word_val pa.p_vars w)) (get_live tc)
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
  (* ---- ISA side ---- *)
  let env_page_init cutname off = S.var (Printf.sprintf "j.%s.pg%d" cutname off) 16 in
  let cuts : cut list ref = ref [] in
  let key_of (st : X.st) = { ons = Array.to_list st.ons; lr = st.lr; fresh = E.IM.bindings st.ports |> List.map (fun (p, (x : X.port)) -> (p, (x.fresh, x.recv))) } in
  let find_cut ir addr key = List.find_opt (fun c -> c.ir.cid = ir.cid && c.addr = addr && c.key = key) !cuts in
  let cut_name c = Printf.sprintf "c%d_%d" c.ir.cid c.addr in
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
        (fun m (pt, (fresh, recv)) -> E.IM.add pt { X.pend = []; rxq = []; lost = S.var (Printf.sprintf "j.%s.lost%d" n pt) 1; err = S.var (Printf.sprintf "j.%s.err%d" n pt) 1; fresh; recv } m)
        E.IM.empty c.key.fresh
    in
    { X.r; fl = { z = fl "Z"; c = fl "C"; n = fl "N"; p = fl "P" }; pc = c.addr; lr = c.key.lr; page = !page; ons = Array.of_list c.key.ons; ports; evs = []; cond = []; run = 0;
      samples = E.SM.empty; pos = E.SM.empty; fuel = 6000; ns = "" }
  in
  let env c = { X.ops = cert.ops; cert; line_of_port; chan_of; cuts = cut_addrs; page_init = env_page_init (cut_name c); crc_wide = (fun i -> match List.assoc_opt i cert.polys with Some (w, _) -> w > 16 | None -> false) } in
  (* the value of a location in a final state *)
  let loc_val (st : X.st) l =
    match l with
    | "Z" -> st.fl.z | "C" -> st.fl.c | "N" -> st.fl.n | "P" -> st.fl.p
    | _ when l.[0] = 'r' -> st.r.(int_of_string (String.sub l 1 1))
    | _ -> (match E.IM.find_opt (int_of_string (String.sub l 2 (String.length l - 2))) st.page with Some v -> v | None -> S.var ("j.unknown." ^ l) 16)
  in
  (* candidates at a new cut: the constant locations of the arriving state (not homes of live words) *)
  let initial_cands ir (st : X.st) =
    let homes_live = List.filter_map (fun w -> home w) (get_live ir) in
    let regs = List.filter_map (fun i -> if List.mem (Cert.Reg i) homes_live then None else if S.is_const st.r.(i) then Some (Printf.sprintf "r%d" i, st.r.(i)) else None) (List.init 8 Fun.id) in
    let flags = List.filter_map (fun (n, v) -> if S.is_const v then Some (n, v) else None) [ ("Z", st.fl.z); ("C", st.fl.c); ("N", st.fl.n); ("P", st.fl.p) ] in
    let pages = E.IM.bindings st.page |> List.filter_map (fun (off, v) -> if List.mem (Cert.Page off) homes_live then None else if S.is_const v then Some (Printf.sprintf "pg%d" off, v) else None) in
    regs @ flags @ pages
  in
  let isa_paths : (string, X.path list) Hashtbl.t = Hashtbl.create 16 in
  let explore_isa c =
    let k = cut_name c ^ String.concat "," (List.map fst c.cands) in
    match Hashtbl.find_opt isa_paths k with
    | Some ps -> ps
    | None ->
        let ps = X.explore (env c) (start_state c) in
        Hashtbl.replace isa_paths k ps;
        ps
  in
  (* the IR cuts an ISA path ending at [a] may meet, from cut [c] *)
  let targets c a =
    let paths = Option.value ~default:[] (Hashtbl.find_opt ir_paths c.ir.cid) in
    List.filter_map (fun (pa : E.path) -> match pa.p_fin with E.At_state k -> let tc = find_ircut c.ir.tx k in if List.mem a tc.addrs then Some tc else None | _ -> None) paths
    |> List.sort_uniq (fun a b -> compare a.cid b.cid)
  in
  (* ---- the Houdini fixpoint ---- *)
  let work = Queue.create () in
  let add_cut ir addr key cands handler =
    match find_cut ir addr key with
    | Some c -> c
    | None ->
        let c = { ir; addr; key; cands; handler } in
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
                | None -> ignore (add_cut tc a key (initial_cands tc pa.final) false)
                | Some c' ->
                    let keep = List.filter (fun (l, v) -> loc_val pa.final l == v) c'.cands in
                    if List.length keep <> List.length c'.cands then (c'.cands <- keep; Queue.add c' work))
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
      let irn = List.map (fun (pa : E.path) -> (pa, norm pa.p_evs)) irps in
      List.iter
        (fun (xp : X.path) ->
          (match xp.fin with
          | X.Bound m -> bounded := Printf.sprintf "%s@%d ISA %s" c.ir.label c.addr m :: !bounded
          | X.Unsup m -> unsup := ("ISA " ^ m) :: !unsup
          | X.Stuck m when more () -> (
              incr nq;
              match S.Solver.check solver (S.ands xp.pc_cond) with
              | S.Solver.Sat _ -> refuted := Printf.sprintf "cut %s @%d: the ISA blocks for ever: %s\n ISA events: %s" c.ir.label c.addr m (String.concat "; " (List.map E.show_ev xp.evs)) :: !refuted
              | _ -> ())
          | _ -> ());
          let xe = norm xp.evs in
          let xd = decisions xe in
          List.iter
            (fun ((ip : E.path), ie) ->
              (match ip.p_fin with E.Bound m -> bounded := Printf.sprintf "%s IR %s" c.ir.label m :: !bounded | E.Unsup m -> unsup := ("IR " ^ m) :: !unsup | _ -> ());
              let skip = match (xp.fin, ip.p_fin) with (X.Bound _ | X.Unsup _ | X.Stuck _), _ | _, (E.Bound _ | E.Unsup _) -> true | _ -> false in
              if (not skip) && prefix xd (decisions ie) && more () then (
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
                           | _ -> false)
                         ge gi
                  in
                  if not shape_ok then (
                    why := Printf.sprintf "steps differ:\n ISA: %s\n IR:  %s" (String.concat "; " (List.map E.show_ev ge)) (String.concat "; " (List.map E.show_ev gi));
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
                              let a = List.filter (fun (l', _, _) -> l' = l) (slots xe) and b = List.filter (fun (l', _, _) -> l' = l) (slots ie) in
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
                          | X.At a, E.At_state k ->
                              let tc = find_ircut c.ir.tx k in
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
                                  (match ip.p_fin with E.Done -> "done" | Failed e -> "fail " ^ string_of_int e | At_state k -> "state " ^ (find_ircut c.ir.tx k).label | _ -> "?");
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
                let q = match obl with Some o -> S.band pcs (S.bnot o) | None -> pcs in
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
  let dt = Unix.gettimeofday () -. t0 in
  let subject = cert.board ^ "/" ^ cert.instance in
  let n_isa = List.fold_left (fun s c -> s + List.length (explore_isa c)) 0 !cuts in
  let n_ir = List.fold_left (fun s c -> s + List.length (Option.value ~default:[] (Hashtbl.find_opt ir_paths c.ir.cid))) 0 !cuts in
  let bound = Printf.sprintf "%d cuts, %d+%d paths, %d pairs, %d SMT" (List.length !cuts) n_isa n_ir !npairs !nq in
  log (Printf.sprintf "%s: %d Houdini rounds; cuts: %s" subject !rounds (String.concat " " (List.map (fun c -> Printf.sprintf "%s@%d[%s]" c.ir.label c.addr (String.concat "," (List.map (fun (l, v) -> l ^ "=" ^ S.show v) c.cands))) !cuts)));
  let uniq l = List.sort_uniq compare l in
  let status =
    if !refuted <> [] then R.Refuted (List.hd (List.rev !refuted))
    else if !unsup <> [] then R.Stubbed ("unsupported (those paths unchecked): " ^ String.concat "; " (List.filteri (fun i _ -> i < 6) (uniq !unsup)))
    else R.Proved
  in
  let claim = "ISA A program = IR (ports, host, steps, next state)" in
  reports := [ { R.layer = "tv"; subject; claim; bound = (if !bounded = [] then bound else bound ^ " (bounded paths)"); status; time = dt } ];
  if !bounded <> [] then
    reports := !reports @ [ { R.layer = "tv"; subject; claim = "paths cut by the exploration bound"; bound = ""; status = R.Stubbed (String.concat "; " (List.filteri (fun i _ -> i < 6) (uniq !bounded))); time = 0. } ];
  !reports

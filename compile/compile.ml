(* The compiler: a process instance of a built program into its engine's
   words, configuration and host image; CALL sharing (isa.ml section 7);
   the cycle check (each record's cycles recomputed from the encoded words
   against the checker's) and the program verifier (section 9's rules). *)
open Protodsl
open Ir
module I = Js_asic.Isa
module C = Code

(* ---------------- CALL sharing ---------------- *)

let header (w : I.word) = match w.body with I.Item { payload = I.Until { header = true; _ }; _ } -> true | _ -> false

(* CALL sharing (isa.ml sections 7, 9): a piece of words met twice or more,
   entered only by falling into it from a word that can take the CALL in
   its NX, and left by falling out of its end or jumping to the word after
   it (those become RET), with every other jump inside it or to the same
   word outside; no table (entry, ~on, handler) points into it. One copy
   is called; the others go. Returns the pieces called and the words
   saved. *)

(* The word before a piece takes CALL (T, LR := PC+1) with the same
   successors otherwise: a step's last RUN/IMM word, a hold, a wait with no
   timeout, an item that falls through with no leaf event. *)
let site_ok (w : C.cw) =
  (not w.called)
  && w.tgt = C.No
  &&
  match w.w.body, w.w.head.nx with
  | (I.Run _ | I.Imm _), I.Next -> not (C.pure_end w.w)
  | I.Timed { c = { src = I.False; _ }; _ }, I.Br -> true
  | I.Timed { len = I.Cycles 0; _ }, I.Seq -> true
  | I.Item _, I.Seq -> (not (I.leaf_event w.w.body)) && not (header w.w)
  | _ -> false

(* A word that falls out of the piece's end: RET instead (same otherwise). *)
let fall_ret (w : C.cw) =
  match w.w.body, w.w.head.nx with
  | (I.Run _ | I.Imm _), I.Next -> not (C.pure_end w.w)
  | I.Timed { c = { src = I.False; _ }; _ }, I.Br -> true
  | I.Timed { len = I.Cycles 0; _ }, I.Seq -> true
  | I.Item _, I.Seq -> not (header w.w)
  | _ -> false

(* Whether a word falls through to PC+1 at all. *)
let falls (w : C.cw) =
  match w.w.body, w.w.head.nx with
  | _, (I.Seq | I.Next | I.Br) -> true
  | _ -> false

type tnorm = Rel of int | Ret | Abs of int | Err of int | Not

let share ?(min_len = 3) ?(max_len = 64) ~(extern : C.label list) (c : C.t) =
  let items = Array.sub c.items 0 c.n in
  (* the words, with their item index; labels' addresses *)
  let ws = ref [] in
  Array.iteri (fun i it -> match it with C.W w -> ws := (i, w) :: !ws | C.Lbl _ -> ()) items;
  let ws = Array.of_list (List.rev !ws) in
  let nw = Array.length ws in
  let lab = Hashtbl.create 64 in
  let k = ref 0 in
  Array.iter (fun it -> match it with C.Lbl l -> Hashtbl.replace lab l !k | C.W _ -> incr k) items;
  let addr l = Hashtbl.find_opt lab (C.resolve c l) in
  let tgt (w : C.cw) = match w.tgt with C.L l -> addr l | _ -> None in
  (* what points at each address: words, tables *)
  let refs = Array.make (nw + 1) [] in
  Array.iteri (fun a (_, w) -> match tgt w with Some t when t <= nw -> refs.(t) <- a :: refs.(t) | _ -> ()) ws;
  let ext = Array.make (nw + 1) false in
  List.iter (fun l -> match addr l with Some a when a <= nw -> ext.(a) <- true | _ -> ()) extern;
  let chosen = Array.make nw false and site = Array.make nw false in
  let valid a b =
    a >= 1 && b <= nw && b - a >= min_len
    && (let _, s = ws.(a - 1) in site_ok s && (not chosen.(a - 1)) && not site.(a - 1))
    && (let ok = ref true in
        for x = a to b - 1 do
          let _, w = ws.(x) in
          if chosen.(x) || site.(x) || ext.(x) || w.called || w.w.head.nx = I.Call || w.w.head.nx = I.Ret then ok := false;
          if List.exists (fun r -> r < a || r >= b) refs.(x) then ok := false;
          (match tgt w with
          | Some t when t = b -> if not (w.w.head.nx = I.Jmp) then ok := false
          | _ -> ());
          if x = b - 1 && falls w && not (fall_ret w) then ok := false
        done;
        !ok)
  in
  let signature a b =
    List.init (b - a) (fun j ->
        let _, w = ws.(a + j) in
        let t =
          match w.tgt with
          | C.L _ -> ( match tgt w with Some t when t >= a && t < b -> Rel (t - a) | Some t when t = b -> Ret | Some t -> Abs t | None -> Not)
          | C.Err e -> Err e
          | C.No -> Not
        in
        (w.w, t))
  in
  let groups = ref [] in
  for len = min max_len nw downto min_len do
    let tbl = Hashtbl.create 64 in
    for a = 1 to nw - len do
      if valid a (a + len) then Hashtbl.add tbl (signature a (a + len)) a
    done;
    let keys = Hashtbl.fold (fun key _ acc -> if List.mem key acc then acc else key :: acc) tbl [] in
    List.iter
      (fun key ->
        let occ = List.sort compare (Hashtbl.find_all tbl key) in
        let picked =
          List.fold_left
            (fun acc a ->
              if valid a (a + len) then (
                for x = a to a + len - 1 do
                  chosen.(x) <- true
                done;
                site.(a - 1) <- true;
                a :: acc)
              else acc)
            [] occ
        in
        match picked with
        | _ :: _ :: _ -> groups := (List.rev picked, len) :: !groups
        | [ a ] ->
            for x = a to a + len - 1 do
              chosen.(x) <- false
            done;
            site.(a - 1) <- false
        | [] -> ())
      keys
  done;
  let groups = List.rev !groups in
  if groups = [] then (0, 0)
  else
    (* item ranges: from after the site's item to the piece's last word *)
    let range a len = (fst ws.(a - 1) + 1, fst ws.(a + len - 1)) in
    let removed = Array.make (Array.length items) false in
    let calls = List.map (fun (occ, len) -> (C.label c, occ, len)) groups in
    List.iter
      (fun (_, occ, len) ->
        List.iter
          (fun a ->
            let i0, i1 = range a len in
            for i = i0 to i1 do
              removed.(i) <- true
            done)
          occ)
      calls;
    let site_of = Hashtbl.create 16 in
    List.iter (fun (lab, occ, _) -> List.iter (fun a -> Hashtbl.replace site_of (a - 1) lab) occ) calls;
    let moved = ref [] in
    (* the copies' RETs, decided on the old addresses *)
    let rets =
      List.concat_map
        (fun (_, occ, len) ->
          let a = List.hd occ in
          let b = a + len in
          List.filter_map
            (fun x ->
              let _, w = ws.(x) in
              let jumps = match tgt w with Some t -> t = b | None -> false in
              if jumps || (x = b - 1 && falls w) then Some (w, jumps) else None)
            (List.init len (fun j -> a + j)))
        calls
    in
    c.n <- 0;
    Array.iteri
      (fun i it ->
        if not removed.(i) then (
          (match it with
          | C.W w -> (
              let a = ref (-1) in
              Array.iteri (fun x (ii, _) -> if ii = i then a := x) ws;
              match Hashtbl.find_opt site_of !a with
              | Some lab ->
                  w.w <- { w.w with head = { w.w.head with nx = I.Call } };
                  w.tgt <- C.L lab
              | None -> ())
          | C.Lbl _ -> ());
          C.push c it))
      items;
    List.iter
      (fun (lab, occ, len) ->
        C.place c lab;
        let a = List.hd occ in
        let i0, i1 = range a len in
        for i = i0 to i1 do
          C.push c items.(i)
        done;
        let copy = List.init len (fun j -> snd ws.(a + j)) in
        List.iter (fun (w : C.cw) -> w.called <- true) copy;
        List.iter
          (fun a' -> if a' <> a then List.iteri (fun j w -> moved := (snd ws.(a' + j), w) :: !moved) copy)
          occ)
      calls;
    List.iter
      (fun ((w : C.cw), jumps) ->
        w.w <- { w.w with head = { w.w.head with nx = I.Ret } };
        if jumps then w.tgt <- C.No)
      rets;
    List.iter (fun (r : C.record) -> r.words <- List.map (fun w -> match List.assq_opt w !moved with Some x -> x | None -> w) r.words) c.records;
    (List.length calls, List.fold_left (fun s (_, occ, len) -> s + ((List.length occ - 1) * len)) 0 calls)

(* ---------------- The result ---------------- *)

type mismatch = { m_what : string; m_kind : C.kind; checker : int; words : int }

type compiled = {
  env : Target.env;
  lower : Lower.t;
  words : I.word list;
  encoded : int64 list;
  records : C.record list; (* in order *)
  contexts : I.context list;
  ons : (I.cond * int) list;
  sets : int list;
  entries : int list;
  image : Tables.image;
  shared : int * int; (* pieces called, words saved *)
  mismatches : mismatch list;
  violations : string list;
  temps_used : int * int; (* RF temp words, flag temps the words touch *)
}

type result = { board : string; inst : instance; cls : string; needs : (string * int) list; out : (compiled, string) Stdlib.result }

(* ---------------- The cycle check ---------------- *)

let cycles (r : C.record) decoded =
  List.fold_left
    (fun s (w : C.cw) ->
      let d = decoded.(w.addr) in
      s + match r.kind with C.Timed_len -> C.timed_cycles d | _ -> C.run_cycles d)
    0 r.words

let check records decoded =
  List.filter_map
    (fun (r : C.record) ->
      let k = cycles r decoded in
      let extra = r.checker - r.expect in
      match r.kind with
      | C.Timed_len -> if r.checker > 0 && k <> r.checker then Some { m_what = r.what; m_kind = r.kind; checker = r.checker; words = k } else None
      | _ -> if k <> r.expect then Some { m_what = r.what; m_kind = r.kind; checker = r.checker; words = k + extra } else None)
    records

(* ---------------- The verifier ---------------- *)

let successors (w : I.word) a =
  let t = w.head.t in
  match w.body, w.head.nx with
  | (I.Run _ | I.Imm _), (I.Seq | I.Next) -> [ a + 1 ]
  | (I.Run _ | I.Imm _), (I.Jmp | I.Call) -> [ t ]
  | (I.Run _ | I.Imm _), I.Br -> [ t; a + 1 ]
  | (I.Run _ | I.Imm _), _ -> []
  | I.Timed _, I.Seq -> [ a + 1; t ]
  | I.Timed _, I.Br -> [ t; a + 1 ]
  | I.Timed _, (I.Jmp | I.Call) -> [ t ]
  | I.Timed _, _ -> []
  | I.Item _, I.Seq -> if I.leaf_event w.body then [ a + 1; t ] else [ a + 1 ]
  | I.Item _, I.Next -> [ a + 1 ]
  | I.Item _, (I.Jmp | I.Call) -> [ t ]
  | I.Item _, I.Br -> [ t; a + 1 ]
  | I.Item _, I.Ret -> if I.leaf_event w.body then [ t ] else []
  | I.Item _, _ -> []

let is_inf (w : I.word) = match w.body with I.Run { inf; _ } | I.Imm { inf; _ } -> inf | _ -> false

let verify (cws : C.cw list) decoded records =
  let v = ref [] in
  let add fmt = Printf.ksprintf (fun s -> v := !v @ [ s ]) fmt in
  let n = Array.length decoded in
  let preds = Array.make n [] in
  Array.iteri (fun a w -> List.iter (fun b -> if b >= 0 && b < n then preds.(b) <- a :: preds.(b)) (successors w a)) decoded;
  (* INF words only after an HS item or another INF word *)
  Array.iteri
    (fun a w ->
      if is_inf w then
        List.iter
          (fun p ->
            let ok = is_inf decoded.(p) || match decoded.(p).body with I.Item { hs = true; _ } -> true | _ -> false in
            if not ok then add "word %d: an INF word after word %d (%s), not an HS item" a p (I.show decoded.(p)))
          preds.(a))
    decoded;
  (* an UNTIL header right before its START; a CONT after a TIMED with BR *)
  Array.iteri
    (fun a (w : I.word) ->
      if header w then (match if a + 1 < n then Some decoded.(a + 1).body else None with Some (I.Item { st = Some _; _ }) -> () | _ -> add "word %d: an UNTIL header not right before a START" a);
      match w.body with
      | I.Timed { cont = true; _ } -> (
          match if a > 0 then Some decoded.(a - 1) else None with
          | Some { body = I.Timed _; head = { nx = I.Br; _ } } -> ()
          | _ -> add "word %d: a CONT not after a TIMED with BR" a)
      | _ -> ())
    decoded;
  (* RET only in called code, no CALL there *)
  List.iter
    (fun (w : C.cw) ->
      if w.w.head.nx = I.Ret && not w.called then add "word %d: RET outside called code" w.addr;
      if w.w.head.nx = I.Call && w.called then add "word %d: CALL in called code" w.addr)
    cws;
  (* NX other than SEQ only on a step's last word *)
  List.iter
    (fun (r : C.record) ->
      match r.kind with
      | C.Run_step | C.Setup ->
          let ws = List.filter (fun (w : C.cw) -> match w.w.body with I.Run _ | I.Imm _ -> true | _ -> false) r.words in
          List.iteri
            (fun i (w : C.cw) ->
              if i < List.length ws - 1 && decoded.(w.addr).head.nx <> I.Seq then add "%s: word %d ends its step before the step's last word" r.what w.addr)
            ws
      | _ -> ())
    records;
  !v

(* The temps the words touch. *)
let temps_used (env : Target.env) words =
  let t0, t1 = env.temps and f0, f1 = env.ftemps in
  let rf = ref [] and fl = ref [] in
  List.iter
    (fun (w : I.word) ->
      let e = Ops.effects w.body in
      List.iter (fun r -> match r with I.R i when (i = t0 || i = t1) && not (List.mem i !rf) -> rf := i :: !rf | _ -> ()) (e.r @ e.w);
      List.iter (fun f -> if (f = f0 || f = f1) && not (List.mem f !fl) then fl := f :: !fl) (e.fr @ e.fw))
    words;
  (List.length !rf, List.length !fl)

(* ---------------- One instance ---------------- *)

let resolve at (x : Lower.ctx) =
  {
    I.line = x.line;
    crc = x.crc;
    parity = x.parity;
    stuff = x.stuff;
    chars = x.chars;
    mon = x.mon;
    arb = x.arb;
    mon_in = x.mon_in;
    inst = 0;
    won = x.won;
    h_reg = Option.map at x.h_reg;
    h_mon = Option.map at x.h_mon;
  }

let p_contexts (env : Target.env) = env.p.contexts

let show_ctx (x : Lower.ctx) =
  String.concat ","
    (List.filter_map Fun.id
       [
         Some (Printf.sprintf "line%d" x.line);
         Option.map (Printf.sprintf "crc%d") x.crc;
         Option.map (fun _ -> "par") x.parity;
         Option.map (fun (a, _) -> Printf.sprintf "stf%d" a) x.stuff;
         Option.map (fun (_, s, _) -> Printf.sprintf "chr%d" s) x.chars;
         (if x.mon then Some "mon" else None);
         (if x.arb then Some "arb" else None);
         (if x.mon_in then Some "mon_in" else None);
         Option.map (Printf.sprintf "won f%d") x.won;
         Option.map (Printf.sprintf "hreg L%d") x.h_reg;
         Option.map (Printf.sprintf "hmon L%d") x.h_mon;
       ])

(* The real counts against the engine class the instance is placed on
   (chip.ml; the checker's needs are estimates of these): what does not fit,
   each with its count and the class's. FIFO memory and bit widths are the
   declarations' (the checker's counts are exact); a width too wide for a
   field fails in the encoder. *)
let misfits (cls : Chip.engine_class) (env : Target.env) (st : Lower.t) ~words ~temps:(tw, tf) =
  List.filter_map
    (fun (what, real, limit) -> if real > limit then Some (Printf.sprintf "%s %d > %d" what real limit) else None)
    [
      ("program_words", words, cls.program_words);
      ("rf_words", env.rf_used, cls.rf_words);
      ("flags", env.flags_used, cls.flags);
      ("temps", tw, Chip.temps);
      ("flag_temps", tf, Chip.flag_temps);
      ("contexts", List.length st.ctxs, cls.contexts);
      ("on_entries", List.length st.ons, cls.on_entries);
      ("on_sets", List.length st.sets + 1 (* the empty one *), cls.on_sets);
      ("lines", List.length env.lines, cls.lines);
      ("channels", List.length env.chans, cls.channels);
      ("crc_configs", List.length env.crcs, cls.crc_configs);
      ("slots", List.length env.slots, cls.slots);
      ("stables", List.length env.stables, cls.stables);
      ("copies", List.fold_left (fun s (x : expr) -> s + Target.chunks x.width) 0 env.copies, cls.copies);
      ("local_pins", Array.length env.pins, cls.local_pins);
      ("transactions", List.length st.entries, cls.transactions);
    ]

let instance ?(share_calls = true) (prog : program) (inst : instance) =
  let env = Target.create prog inst in
  let st = Lower.create env in
  Lower.process st inst.process;
  if List.length st.ctxs > p_contexts env then
    Target.unsupported "%d contexts; the engine has %d: %s" (List.length st.ctxs) (p_contexts env)
      (String.concat "; " (List.map show_ctx st.ctxs));
  let extern =
    st.entries @ List.map snd st.ons @ List.concat_map (fun (x : Lower.ctx) -> Option.to_list x.h_reg @ Option.to_list x.h_mon) st.ctxs
  in
  let shared = if share_calls then share ~extern st.c else (0, 0) in
  let cws, at = C.layout st.c in
  let p = env.p in
  if List.length cws > 1 lsl p.pc_bits then Target.unsupported "%d program words; the engine has %d" (List.length cws) (1 lsl p.pc_bits);
  let encoded = List.map (fun (w : C.cw) -> try I.encode p w.w with Invalid_argument m -> Target.unsupported "word %d (%s): %s" w.addr (I.show w.w) m) cws in
  let decoded = Array.of_list (List.map (I.decode p) encoded) in
  let records = List.rev st.c.records in
  let mismatches = check records decoded in
  let violations = verify cws decoded records in
  let contexts = List.map (resolve at) st.ctxs in
  let ons = List.map (fun (c, l) -> (c, at l)) st.ons in
  let entries = List.map at st.entries in
  if List.length st.sets > p.on_sets then Target.unsupported "%d armed sets; the engine has %d" (List.length st.sets) p.on_sets;
  let image = Tables.build env p ~words:encoded ~contexts ~ons ~sets:st.sets ~entries in
  let words = Array.to_list decoded in
  let temps = temps_used env words in
  (match List.find_opt (fun (c : Chip.engine_class) -> c.name = env.cls_name) (prog.engines @ Chip.classes) with
  | None -> Target.unsupported "no engine class %s" env.cls_name
  | Some cls -> (
      match misfits cls env st ~words:(List.length cws) ~temps with
      | [] -> ()
      | l -> Target.unsupported "does not fit a %s engine: %s" cls.name (String.concat ", " l)));
  {
    env;
    lower = st;
    words;
    encoded;
    records;
    contexts;
    ons;
    sets = st.sets;
    entries;
    image;
    shared;
    mismatches;
    violations;
    temps_used = temps;
  }

(* The checker's needs per instance, from [Proto.summary]'s text. *)
let parse_needs summary =
  let lines = String.split_on_char '\n' summary in
  let cur = ref None and acc = ref [] in
  List.iter
    (fun l ->
      let t = String.trim l in
      (match String.index_opt t ' ' with
      | Some i when String.length t > i + 4 && String.sub t (i + 1) 4 = "(on " -> cur := Some (String.sub t 0 i)
      | _ -> ());
      if String.length t > 7 && String.sub t 0 7 = "needs: " then
        match !cur with
        | Some name ->
            let kv =
              List.filter_map
                (fun f -> match String.split_on_char ' ' (String.trim f) with [ k; v ] -> Option.map (fun v -> (k, v)) (int_of_string_opt v) | _ -> None)
                (String.split_on_char ',' (String.sub t 7 (String.length t - 7)))
            in
            acc := (name, kv) :: !acc
        | None -> ())
    lines;
  List.rev !acc

let program ?share_calls ?(summary = "") (prog : program) =
  let needs = parse_needs summary in
  List.map
    (fun (inst : instance) ->
      let cls = Option.value (List.assoc_opt inst.i_name prog.placed) ~default:"?" in
      let needs = Option.value (List.assoc_opt inst.i_name needs) ~default:[] in
      let out =
        try
          (match Ir.extensions inst.process with
          | [] -> ()
          | l -> Target.unsupported "IR version 2 constructs, not lowered yet (docs/studies/lang-ext.md): %s" (String.concat ", " l));
          Ok (instance ?share_calls prog inst)
        with
        | Target.Unsupported m -> Error m
        | Invalid_argument m -> Error ("invalid: " ^ m)
        | Not_found -> Error "Not_found"
        | Failure m -> Error ("failure: " ^ m)
      in
      { board = prog.prog_name; inst; cls; needs; out })
    prog.instances

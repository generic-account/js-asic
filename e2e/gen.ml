(* Generated benches (W10a): every registered program's e2e cell, from
   the program alone (no per-protocol bench).

   - The peer: the library's program of the same protocol (registry name
     <protocol>.<name>) whose pins best complement this one's ([pairing]: a
     pin this program drives and one the other reads, or two bus pins, by
     name; failing a name, the one pin left on each side), the program
     itself for a bus node (two CAN or I2C nodes), else none (the pins
     rest at the pull-up). It runs on the core interpreter in the bench.
     Where this program drives a clock (a Clock_out), the peer is closed
     loop (a twin in the chip's worlds: it follows the RTL's clock).
   - Host words: each param random in its range (Lib.require's branches
     [require_range], else its width), the same value for a param of the
     same name on both sides; each channel to the chip filled with words
     random in the width of the register its Pop takes; every channel to
     the host popped as words arrive; each transaction started in turn
     once the last ended.
   - The adversarial line: the peer's drive on a line this program reads
     is delayed, edge by edge, by a seeded random 0 .. bit / 16 cycles
     (the line's bit as the peer configured it: Core_interp.bits): the
     jitter a receiver's sample point tolerates.

   E2E_SEED (default 1), E2E_GEN_CYCLES (default 100000).

   wit:<key> (W5g): the schedule check's refusal of the program replayed
   on the RTL against the reference: the same bench, the witness's
   transaction started (Core_barrel.witness_host; a handler's: each in
   turn) with each param at its bound on the witness's path (the low end,
   the high one for a miss "ahead"), the rest as gen's. A FAIL shows the
   miss (REPLAYED); a PASS is a witness that does not replay (a check
   bug, or a path these inputs do not take: the report says which it
   needs).

   cwit:<file> (W11): the validator's refutation (cc CC_WIT's file)
   replayed the same way: each param at the model's value; where the
   program has one channel from the host, its words are pushed at the
   model's data cycles (data#k less the start's now c#0, the k-th), not
   before the start; the other world values (line levels, cells, room)
   are gen's. A FAIL replays it (REPLAYED); a PASS is a witness these
   inputs do not reproduce (a cc bug, or a world the bench does not
   make). *)
module C = Jscore.Core_interp
module Co = Jscore.Core
module Board = Jscore.Board
module Reg = Jscore_boards.Registry
module B = Hardcaml.Bits

(* ---- what the program says ---- *)

let rec stmts_of (l : Co.stmt list) = List.concat_map (fun s -> s :: (match s with Co.If (_, a, b) -> stmts_of a @ stmts_of b | _ -> [])) l
let all_stmts (pr : Co.process) = List.concat_map (fun (t : Co.transaction) -> List.concat_map (fun (b : Co.block) -> stmts_of b.body) t.blocks) pr.transactions

(* a param's range from Lib.require's branches: [lo, hi] *)
let require_range pr (r : Co.reg) =
  let ends l = List.exists (function Co.End (Some _) -> true | _ -> false) l in
  List.fold_left
    (fun (lo, hi) s ->
      match s with
      | Co.If (Op (Ltu, R r', K k), a, []) when r'.r_id = r.r_id && ends a -> (max lo k, hi)
      | Co.If (Op (Geu, R r', K k), a, []) when r'.r_id = r.r_id && ends a -> (lo, min hi (k - 1))
      | _ -> (lo, hi))
    (0, (1 lsl min 30 r.r_width) - 1)
    (all_stmts pr)

(* the width of what a channel's Pop takes *)
let pop_width pr (c : Co.chan) = List.fold_left (fun w s -> match s with Co.Pop (c', r) when c'.c_id = c.c_id -> max w r.r_width | _ -> w) 0 (all_stmts pr) |> fun w -> if w = 0 then 16 else w

let drives = function `Out | `Od | `Io -> true | `In -> false
let reads = function `In | `Od | `Io -> true | `Out -> false
let clock_out pr = List.exists (function Co.Config (_, { timing = Clock_out _; _ }) -> true | _ -> false) (all_stmts pr)

(* the nets between x's pins and y's: (x pin, y pin) *)
let pairing (x : Co.process) (y : Co.process) =
  let named =
    List.filter_map
      (fun ((p : Co.pin), dp) ->
        match List.find_opt (fun ((q : Co.pin), _) -> q.p_name = p.p_name) y.pins with
        | Some (q, dq) when (drives dp && reads dq) || (reads dp && drives dq) -> Some (p.p_name, q.p_name)
        | _ -> None)
      x.pins
  in
  let left_x = List.filter (fun ((p : Co.pin), _) -> not (List.mem_assoc p.p_name named)) x.pins in
  let left_y = List.filter (fun ((q : Co.pin), _) -> not (List.exists (fun (_, b) -> b = q.p_name) named)) y.pins in
  match (left_x, left_y) with
  | [ (p, dp) ], [ (q, dq) ] when (drives dp && reads dq) || (reads dp && drives dq) -> named @ [ (p.p_name, q.p_name) ]
  | _ -> named

let proto key = match String.index_opt key '.' with Some i -> String.sub key 0 i | None -> key

(* the peer of a registered program: the same protocol's program with the
   most nets, another one first *)
let peer_of (e : Reg.entry) =
  let x = e.make () in
  let cands = List.filter (fun (f : Reg.entry) -> proto f.key = proto e.key) Reg.all in
  let scored = List.map (fun (f : Reg.entry) -> (f, List.length (pairing x (f.make ())), if f.key = e.key then 1 else 0)) cands in
  match List.sort (fun (_, a, s) (_, b, t) -> compare (b, s) (a, t)) scored with (f, n, _) :: _ when n > 0 -> Some f | _ -> None

(* ---- the bench ---- *)

let seed () = Option.value ~default:1 (Option.bind (Sys.getenv_opt "E2E_SEED") int_of_string_opt)
let gen_cycles () = Option.value ~default:100_000 (Option.bind (Sys.getenv_opt "E2E_GEN_CYCLES") int_of_string_opt)

type side = {
  b : Board.t;
  c : C.t; (* the bench's copy *)
  inst : Board.inst;
  mutable trs : string list; (* transactions not started *)
  mutable started : bool;
}

let side b = let inst = List.hd b.Board.insts in { b; c = C.create_board b; inst; trs = List.map (fun (t : Co.transaction) -> t.tr_name) inst.pr.transactions; started = false }

let host_params (pr : Co.process) = List.filter (fun (r : Co.reg) -> r.r_kind = `Param && snd (Co.Host.word r.r_name) = 0) pr.regs

module CB = Jscore_compile.Core_barrel

let witness_of key =
  let l, _, _ = CB.compile_board ~min_period:Reg.min_period (Reg.solo (Reg.get key)) in
  List.find_map (fun (_, (c : CB.compiled)) -> match (c.witness, c.prog) with Some w, Some pg -> Some (CB.witness_host pg w, w) | _ -> None) l

(* a cc witness file: (params, symbols) *)
let read_cwit f =
  let ps = ref [] and sy = ref [] and why = ref "" in
  In_channel.with_open_text f (fun ic ->
      let rec go () =
        match In_channel.input_line ic with
        | None -> ()
        | Some l ->
            (match String.split_on_char ' ' l with
             | "refuted" :: w -> why := String.concat " " w
             | [ "param"; n; v ] -> ps := (n, int_of_string v) :: !ps
             | [ "sym"; n; v ] -> sy := (n, int_of_string v) :: !sy
             | _ -> ());
            go ()
      in
      go ());
  (!why, !ps, !sy)

let run ?(witness = false) ?cwit key =
  let e = Reg.get key in
  let test = (if witness then "wit:" else if cwit <> None then "cwit:" else "gen:") ^ key in
  let cw = Option.map read_cwit cwit in
  Option.iter (fun (why, ps, _) -> Printf.printf "%s: the refutation: %s; params %s\n%!" test why (String.concat " " (List.map (fun (n, v) -> Printf.sprintf "%s=%d" n v) ps))) cw;
  (* the host's words on the one channel to the chip at the model's data cycles *)
  let sched =
    match cw with
    | Some (_, _, sy) ->
        let c0 = Option.value ~default:0 (List.assoc_opt "c#0" sy) in
        let rel v = let d = (v - c0) land 0xFFFFFFFF in if d >= 0x80000000 then d - 0x100000000 else d in
        List.filter_map (fun (n, v) -> match String.split_on_char '#' n with [ "data"; k ] -> Some (int_of_string k, max 0 (rel v)) | _ -> None) sy |> List.sort compare |> List.map snd
    | None -> []
  in
  let wit = if witness then witness_of key else None in
  if witness && wit = None then Printf.printf "e2e %s: no witness (the check passes, or a tool gap)\n%!" test
  else
  let wtr, wb = match wit with Some ((tr, b), _) -> (tr, b) | None -> (None, []) in
  let ahead = match wit with Some (_, w) -> (let n = String.length w.miss in let rec go i = i + 5 <= n && (String.sub w.miss i 5 = "ahead" || go (i + 1)) in go 0) | None -> false in
  Option.iter (fun ((tr, b), (w : Jscore_compile.Core_time.witness)) ->
      Printf.printf "%s: the witness: %s; transaction %s; params %s\n%!" test w.miss (Option.value tr ~default:"(a handler's: each)")
        (String.concat " " (List.map (fun (n, (lo, hi)) -> Printf.sprintf "%s=%d..%d" n lo hi) b))) wit;
  let rng = Random.State.make [| seed (); Hashtbl.hash key |] in
  let x = side (Reg.solo e) in
  let py = Option.map (fun (f : Reg.entry) -> (f, side (Reg.board (f.key ^ "~peer") [ f.key ]))) (peer_of e) in
  let nets = match py with Some (_, y) -> pairing x.inst.pr y.inst.pr | None -> [] in
  let at (s : side) n = List.assoc n s.inst.at in
  Printf.printf "%s: %s%s\n%!" test key
    (match py with Some (f, _) -> Printf.sprintf ", peer %s, nets %s" f.key (String.concat " " (List.map (fun (a, b) -> a ^ "-" ^ b) nets)) | None -> ", no peer");
  let chip = Chip.create ~test x.b in
  (* the peer closed loop where x drives a clock *)
  let twin =
    match py with
    | Some (_, y) when clock_out x.inst.pr && nets <> [] ->
        Chip.closed chip ~nets:(List.map (fun (a, _) -> (a, [ at x a ])) nets);
        let others = List.filter_map (fun (q, ph) -> if List.exists (fun (_, b) -> b = q) nets then None else Some ([ ph ], fun () -> true)) y.inst.at in
        Chip.twin chip y.b ~nets:(List.map (fun (a, b) -> (a, [ at y b ])) nets) ~others
    | _ -> []
  in
  (* the params: one value a name *)
  let values = Hashtbl.create 8 in
  let value pr (r : Co.reg) =
    match Hashtbl.find_opt values r.r_name with
    | Some v -> v
    | None ->
        let lo, hi = require_range pr r in
        let hi = max lo hi in
        (* the witness's bound on the param, met with its range *)
        let lo, hi = match List.assoc_opt r.r_name wb with Some (a, b) when max lo a <= min hi b -> (max lo a, min hi b) | _ -> (lo, hi) in
        let lo, hi = match cw with Some (_, ps, _) -> (match List.assoc_opt r.r_name ps with Some v -> (v, v) | None -> (lo, hi)) | None -> (lo, hi) in
        if List.mem_assoc r.r_name wb then (let v = if ahead then hi else lo in Hashtbl.replace values r.r_name v; v) else
        (* half the time near the low end (a short run), else anywhere *)
        let v = if Random.State.bool rng then lo + Random.State.int rng (1 + min 64 (hi - lo)) else lo + Random.State.int rng (1 + min ((1 lsl 30) - 1) (hi - lo)) in
        Hashtbl.replace values r.r_name v;
        v
  in
  let width pr (r : Co.reg) = List.fold_left (fun w (q : Co.reg) -> let b, k = Co.Host.word q.r_name in if b = r.r_name then max w ((16 * k) + q.r_width) else w) r.r_width pr.Co.regs in
  let one_in (s : side) = List.length (List.filter (fun (c : Co.chan) -> not c.to_host) s.inst.pr.chans) = 1 in
  let pending = ref sched in
  let setup (s : side) ~on_chip =
    List.iter
      (fun r ->
        let v = B.of_int ~width:(width s.inst.pr r) (value s.inst.pr r) in
        C.write s.c s.inst.name r.r_name v;
        if on_chip then Chip.write chip s.inst.name r.r_name v;
        if not on_chip then List.iter (fun t -> try C.write t s.inst.name r.r_name v with _ -> ()) twin)
      (host_params s.inst.pr);
    List.iter
      (fun (ch : Co.chan) ->
        if not ch.to_host && not (sched <> [] && s == x && one_in s) then
          let w = pop_width s.inst.pr ch in
          for _ = 1 to min ch.depth 8 do
            let v = Random.State.int rng (1 lsl min w 30) land 0xFFFF in
            if C.push s.c s.inst.name ch.c_name (B.of_int ~width:16 v) then (
              if on_chip then Chip.push chip s.inst.name ch.c_name v;
              if not on_chip then List.iter (fun t -> ignore (try C.push t s.inst.name ch.c_name (B.of_int ~width:16 v) with _ -> false)) twin)
          done)
      s.inst.pr.chans
  in
  (match wtr with Some tr -> x.trs <- [ tr ] | None -> ());
  setup x ~on_chip:true;
  Option.iter (fun (_, y) -> setup y ~on_chip:false) py;
  (* the transactions in turn; the host's pops *)
  let host (s : side) ~on_chip =
    (match (C.status s.c s.inst.name, s.trs) with
    | (Idle | Done | Failed _ | Stopped), tr :: rest ->
        s.trs <- rest;
        C.start s.c s.inst.name tr;
        if on_chip then Chip.start chip s.inst.name tr else List.iter (fun t -> try C.start t s.inst.name tr with _ -> ()) twin
    | _ -> ());
    List.iter
      (fun (ch : Co.chan) ->
        if ch.to_host then
          while C.level s.c s.inst.name ch.c_name > 0 do
            ignore (C.pop s.c s.inst.name ch.c_name);
            if on_chip then Chip.pop chip s.inst.name ch.c_name else List.iter (fun t -> ignore (try C.pop t s.inst.name ch.c_name with _ -> None)) twin
          done)
      s.inst.pr.chans
  in
  (* the adversarial line: the peer's drive into x, each edge late by a
     seeded 0 .. bit / 16 *)
  let hist = Hashtbl.create 8 (* x pin -> (history of the peer's drive, its current delay) *) in
  let delayed (s : side) a (o : C.out) =
    let h, d =
      match Hashtbl.find_opt hist a with
      | Some x -> x
      | None -> let x = (Array.make 4096 o, ref 0) in Hashtbl.replace hist a x; x
    in
    let n = C.cycle s.c in
    let prev = h.((n + 4095) land 4095) in
    if prev <> o then (
      let bit = List.fold_left (fun acc (p, b) -> if p = at s (List.assoc a nets) then max acc b else acc) 0 (C.bits s.c) in
      d := if bit >= 16 then Random.State.int rng (1 + (bit / 16)) else 0);
    h.(n land 4095) <- o;
    h.((n - min !d 4095 + 4096) land 4095)
  in
  let quiet = ref 0 in
  let cycles = gen_cycles () in
  let n = ref 0 in
  (* a random host word the program accepts (its requires) but the core
     refuses: the program's FAIL (a require missing), no RTL verdict *)
  try
  while !n < cycles && !quiet < 2000 do
    (* the witness's host words, each at its cycle *)
    (match !pending with
     | t :: rest when t <= !n && one_in x ->
         pending := rest;
         let ch = List.find (fun (c : Co.chan) -> not c.to_host) x.inst.pr.chans in
         let v = Random.State.int rng (1 lsl min (pop_width x.inst.pr ch) 30) land 0xFFFF in
         if C.push x.c x.inst.name ch.c_name (B.of_int ~width:16 v) then Chip.push chip x.inst.name ch.c_name v
     | _ -> ());
    host x ~on_chip:true;
    Option.iter (fun (_, y) -> host y ~on_chip:false) py;
    let ox = C.outputs x.c in
    let wx = Array.map (fun o -> C.resolve [ o ]) ox in
    (match py with
    | Some (_, y) ->
        let oy = C.outputs y.c in
        let wy = Array.map (fun o -> C.resolve [ o ]) oy in
        List.iter
          (fun (a, b) ->
            let pa = at x a and pb = at y b in
            let oyd = if twin = [] then delayed y a oy.(pb) else oy.(pb) in
            wx.(pa) <- C.resolve [ ox.(pa); oyd ];
            wy.(pb) <- C.resolve [ ox.(pa); oy.(pb) ])
          nets;
        ignore (C.step y.c wy)
    | None -> ());
    Chip.step chip wx;
    ignore (C.step x.c wx);
    let busy (s : side) = C.status s.c s.inst.name = Busy || s.trs <> [] in
    if busy x || !pending <> [] || (match py with Some (_, y) -> busy y | None -> false) then quiet := 0 else incr quiet;
    incr n
  done;
  Chip.report ()
  with C.Unsupported m ->
    let line = Printf.sprintf "e2e %s %s FAIL the reference refuses a host word in the program's ranges (E2E_SEED %d): %s" test key (seed ()) m in
    print_endline line;
    Option.iter (fun f -> Out_channel.with_open_gen [ Open_append; Open_creat ] 0o644 f (fun oc -> output_string oc (line ^ "\n"))) (Sys.getenv_opt "E2E_OUT")

(* the grid's programs: Registry.listed (the held-out protocols' with HELDOUT=1) *)
let keys () = List.map (fun (e : Reg.entry) -> e.key) Reg.listed

(* Slots a barrel thread needs: each transfer's trace (Barrel_lower) is run
   against its port at the line's top speed (the shortest bit time).

   Issue (Protodsl.Barrel_model's rule, the RTL's: hw/src/barrel.ml, set
   by BARREL_VARIANT): a thread with k of the 8 slots has one every
   ceil(8/k) cycles; each op issues at the first of them at or after the
   previous op + 1 and every older op + [separation] (A: 4 after any op;
   B/C: 3 after a control op, after a write the op reads (C: 2 if the
   write is late, LD/LDX/POP/CRC, else 1), 2 after a port op if it uses
   port state), from the ops' [facts] below; an op's effect reaches the
   port 4 cycles after it issues (the pipeline). An ISA B word issues as
   one, with its two ops' facts together. The port is tport (one item and
   one ahead; [simulate] below). Loops with no constant count, or long
   ones, are run 8 passes and must also hold in steady state: a pass's
   work fits its bits' time. Between transfers ([junction] below): the
   work from a transfer's last item to the next one's first item on the
   same port, when nothing waits between, must fit the item ahead. *)
module L = Barrel_lower
module R = Protodsl.Barrel_model
module Bi = Js_asic.Bisa

type isa = A | B

let cost ?crc_wide isa ops = match isa with A -> List.length ops | B -> Barrel_code.b_count ?crc_wide ops

(* An op's facts for the issue rule, from its meaning: the registers
   from Bisa.effects (the RTL's Hz takes the same from its decode:
   Bdecode's rd_a / rd_b), the rest by class as barrel.ml's Hz has them. *)
let facts (op : Bi.op) : R.facts =
  let e = Bi.effects op in
  let m l = List.fold_left (fun a r -> a lor (1 lsl r)) 0 l in
  let p = { R.plain with reads = m e.r; writes = m e.w } in
  let port = { p with port_op = true; port_user = true } in
  let ctl = { p with control = true } in
  match op with
  | Nop | Alu _ | Ldi _ | St _ | Stx _ | Time _ -> p
  | Crc _ | Ld _ | Ldx _ -> { p with late = true }
  | Pop _ -> { port with late = true }
  | Push _ | Out _ | At _ | In _ | Cin _ | Drv _ | Pcfg _ | Pstat _ | Pabort _ | Outc _ | Inc _ -> port
  | Chk _ | Rdp _ | Evt _ -> { p with port_user = true }
  | Sett _ | Addt _ | B _ | Bi _ | Dbnz _ | Jmp _ | Call _ | Ret | Done | Fail _ | On _ | Off _ -> ctl
  | Wait _ -> { ctl with port_user = true }

(* ISA B: a word issues as one: its two ops' facts together *)
let union (a : R.facts) (b : R.facts) : R.facts =
  { reads = a.reads lor b.reads; writes = a.writes lor b.writes; late = a.late || b.late; port_op = a.port_op || b.port_op;
    port_user = a.port_user || b.port_user; control = a.control || b.control }

let facts_of ?crc_wide isa ops =
  match isa with
  | A -> List.map facts ops
  | B ->
      (* the words of [ops], as Barrel_code.b_count packs them *)
      let rec split acc cur = function
        | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
        | o :: r -> if Bi.jumps o then split (List.rev (o :: cur) :: acc) [] r else split acc (o :: cur) r
      in
      List.concat_map
        (fun b -> List.map (fun ({ x; y } : Bi.pair) -> union (facts x) (facts y)) (Barrel_code.schedule ?crc_wide b))
        (split [] [] ops)

(* an event kind's letter (reports) *)
let ev_name : L.ev_kind -> string = function
  | Ev_out -> "o" | Ev_in -> "i" | Ev_soft -> "s" | Ev_drv -> "d" | Ev_skip -> "k" | Ev_late -> "l" | Ev_cap -> "c" | Ev_item -> "r" | Ev_at -> "@" | Ev_rd -> "b" | Ev_ops -> "w"

(* an event: its kind, bits, op count and ops' facts (in issue order) *)
type fev = { k : L.ev_kind; bits : int; c : int; ops : R.facts list }

let unroll_max = 64

let rec flat ?crc_wide isa (tl : L.tl list) =
  List.concat_map
    (function
      | L.Ev e -> [ { k = e.kind; bits = e.bits; c = cost ?crc_wide isa e.pre; ops = facts_of ?crc_wide isa e.pre } ]
      | L.Loop { body; iters } ->
          let n = match iters with Some n when n <= unroll_max -> n | _ -> 8 in
          let b = flat ?crc_wide isa body in
          List.concat (List.init n (fun _ -> b)))
    tl

(* steady-state passes of loops that run long: (the facts of a pass's
   ops, its bits); the pass's cycles: R.pass_cycles *)
let rec loops ?crc_wide isa (tl : L.tl list) =
  List.concat_map
    (function
      | L.Ev _ -> []
      | L.Loop { body; iters } ->
          let inner = loops ?crc_wide isa body in
          let long = match iters with Some n -> n > unroll_max | None -> true in
          if long then
            let b = flat ?crc_wide isa body in
            (List.concat_map (fun e -> e.ops) b, List.fold_left (fun s e -> s + match e.k with L.Ev_rd | L.Ev_item | L.Ev_at | L.Ev_late -> 0 | _ -> e.bits) 0 b) :: inner
          else inner)
    tl

(* soft bits gather into 16-bit OUT words, each with the flush's work *)
let group_soft ~flush ?(flush_ops = []) ?(first = 16) evs =
  let out = ref [] and pb = ref 0 and pc = ref 0 and po = ref [] in
  (* r4-slots: the first word after a start or a partial flush has
     [first] bits (Barrel_lower.soft_prime), then 16 *)
  let lim = ref first in
  let word bits c ops = { k = L.Ev_out; bits; c; ops } in
  List.iter
    (fun e ->
      match e.k with
      | L.Ev_soft ->
          pb := !pb + 1;
          pc := !pc + e.c;
          po := !po @ e.ops;
          if !pb = !lim then (
            out := word !lim (!pc + flush) (!po @ flush_ops) :: !out;
            lim := 16;
            pb := 0;
            pc := 0;
            po := [])
      | L.Ev_ops when !pb > 0 ->
          (* work between a soft word's bits: the word's *)
          pc := !pc + e.c;
          po := !po @ e.ops
      | L.Ev_out when !pb > 0 ->
          lim := first;
          out := { e with bits = !pb; c = e.c + !pc; ops = !po @ e.ops } :: !out;
          pb := 0;
          pc := 0;
          po := []
      | _ ->
          if e.k <> L.Ev_ops then lim := first;
          if !pb > 0 then (
            out := word !pb (!pc + flush) (!po @ flush_ops) :: !out;
            pb := 0;
            pc := 0;
            po := []);
          out := e :: !out)
    evs;
  if !pb > 0 then out := word !pb (!pc + flush) (!po @ flush_ops) :: !out;
  List.rev !out

type verdict = { ok : bool; pause : int; (* our clock: cycles paused *) why : string }

(* where a transfer leaves its port and thread (our clock: absolute
   cycles of the simulation): the end of its last bit time, the start of
   its last item, the issue of its last op and that op's facts *)
type fin = { t_end : int option; last_start : int; t_last : int; f_last : R.facts }

let pipe = 4
let accept = 2 (* an item written to an idle port starts this much later; a successor is due this much before its start *)
let sync = 3 (* an IN's data: this long after its word's last read *)
let cap = 32 (* the hottest window's bits *)

(* Run one transfer's events at k slots (the issue rule: R.issue, op by
   op) against the real port
   (hw/src/tport.ml section 3; the checker's sim_tport, dsl/src/barrel_model.ml):
   - an item (a word, a keep word, a pulse symbol) reaches the port [pipe]
     after its op issues; it is accepted once the item before it is
     current (the thread waits), and must be accepted [accept] before its
     start (else a period line underruns: a miss; our clock pauses);
   - the first item starts [accept] after it is written;
   - a receive's RX item (a new size) is due [accept] before the first
     bit of the word it covers (the IN's after it when written before
     the IN of the word before);
   - an IN's data is there [sync] after its word's last read; it must be
     taken before the next word's last read (one result is held). *)
let simulate (x : L.xfer) (evs : fev list) k =
  let p = max 1 x.x_p in
  let st = R.issue_start R.variant k in
  let a = Array.of_list evs in
  let n = Array.length a in
  let t = ref 0 and s0 = ref None and pos = ref 0 and pause = ref 0 and bad = ref None and f_last = ref R.plain in
  let last_start = ref min_int and capq = ref [] in
  let pwhy = ref "" in
  (* the issue of the op before the newest (Ev_at: the ADDT before AT) *)
  let t_prev = ref 0 in
  (* the thread's newest op blocks until [v] *)
  let wait_until v = if v > !t then (t := v; R.issue_wait st v) in
  let miss what late =
    if x.x_mode = L.Tours then (
      if !pwhy = "" then pwhy := what;
      pause := !pause + late;
      s0 := Option.map (fun s -> s + late) !s0)
    else if !bad = None then bad := Some what
  in
  let is_in k = k = L.Ev_in in
  let next_in i =
    let rec go j = if j >= n then None else if is_in a.(j).k && a.(j).bits > 0 then Some a.(j).bits else if a.(j).k = L.Ev_item || a.(j).k = L.Ev_ops then go (j + 1) else None in
    go (i + 1)
  in
  (* write an item due to start [bit] bits in *)
  let write what bit =
    let w0 = !t + pipe in
    match !s0 with
    | None ->
        s0 := Some (w0 + accept);
        last_start := w0 + accept
    | Some s ->
        let start = s + (bit * p) in
        let w = max w0 (!last_start + 1) in
        if w > w0 then wait_until (w - pipe);
        let due = start - accept in
        if w > due then miss (Printf.sprintf "%s is %d cycles late" what (w - due)) (w - due);
        last_start := (match !s0 with Some s -> s | None -> s) + (bit * p)
  in
  Array.iteri
    (fun i e ->
      if !bad = None then (
        List.iter (fun f -> t_prev := !t; t := R.issue st f; f_last := f) e.ops;
        match e.k with
        | L.Ev_ops -> ()
        | (L.Ev_out | L.Ev_soft) when e.bits = 0 -> ()
        | L.Ev_out | L.Ev_soft | L.Ev_cap | L.Ev_drv ->
            let what = if e.k = L.Ev_drv then Printf.sprintf "pulse bit %d" !pos else Printf.sprintf "word %d (%d bits)" i e.bits in
            write what !pos;
            if e.k = L.Ev_cap || (e.k = L.Ev_out && not x.x_recv && false) then capq := !capq @ [ (!pos, e.bits) ];
            pos := !pos + e.bits
        | L.Ev_item ->
            let bit = match next_in i with Some nb when nb <> e.bits -> !pos + nb | _ -> !pos in
            write (Printf.sprintf "the RX item of word %d (%d bits)" i e.bits) bit
        | L.Ev_skip ->
            (* the receive split: these bits are read later (Ev_late) *)
            capq := !capq @ [ (!pos, e.bits) ];
            pos := !pos + e.bits
        | L.Ev_late ->
            let s = match !s0 with Some s -> s | None -> !t in
            (match !capq with
            | (f, k) :: rest ->
                capq := rest;
                wait_until (s + ((f + k - 1) * p) + x.x_sample + sync)
            | [] -> ())
        | L.Ev_at ->
            (* ADDT now + d one op before, then AT: the first item starts at T *)
            if !s0 = None then (
              s0 := Some (!t_prev + 2 + e.bits);
              last_start := min_int)
        | L.Ev_in ->
            (* a receive's IN: the next word *)
            if !s0 = None then (
              s0 := Some (!t + pipe + accept);
              last_start := !t + pipe + accept);
            let s = Option.get !s0 in
            let lst = !pos + e.bits - 1 in
            (match next_in i with
            | Some nb ->
                let dl = s + ((lst + nb) * p) + x.x_sample + 1 in
                if !t + pipe > dl then miss (Printf.sprintf "read %d (%d bits) overruns by %d cycles" i e.bits (!t + pipe - dl)) (!t + pipe - dl)
            | None -> ());
            let s = Option.get !s0 in
            wait_until (s + (lst * p) + x.x_sample + sync);
            pos := !pos + e.bits
        | L.Ev_rd ->
            (* a send's IN: the oldest keep word's result *)
            let s = match !s0 with Some s -> s | None -> let s = !t + pipe + accept in s0 := Some s; s in
            let first, k =
              match !capq with
              | (f, k) :: rest ->
                  capq := rest;
                  (f, k)
              | [] -> (max 0 (!pos - e.bits), e.bits)
            in
            wait_until (s + ((first + k - 1) * p) + x.x_sample + sync)))
    a;
  let fin = { t_end = Option.map (fun s -> s + (!pos * p)) !s0; last_start = !last_start; t_last = !t; f_last = !f_last } in
  ((match !bad with Some why -> { ok = false; pause = !pause; why } | None -> { ok = true; pause = !pause; why = !pwhy }), fin)

(* A transfer's ops up to its first item, and that item's event: the
   events before it (setup, a bit subroutine's call), a loop's first
   pass; a soft writer's first word (16 bits and the flush). None: it
   reads before it writes an item (nothing to time from here). *)
let head (y : L.xfer) =
  let soft = ref 0 in
  let rec go acc = function
    | [] -> None
    | L.Ev e :: rest -> (
        match e.kind with
        | L.Ev_soft ->
            incr soft;
            if !soft = 16 then Some (acc @ e.pre @ y.x_flush, e) else go (acc @ e.pre) rest
        | (L.Ev_out | L.Ev_cap | L.Ev_drv | L.Ev_item) when e.bits > 0 -> Some (acc @ e.pre, e)
        | L.Ev_at -> Some (acc @ e.pre, e)
        | L.Ev_in | L.Ev_rd | L.Ev_skip | L.Ev_late -> if !soft > 0 then Some (acc @ y.x_flush, e) else None
        | _ -> go (acc @ e.pre) rest)
    | L.Loop { body; _ } :: rest -> go acc (body @ rest)
  in
  go [] (List.rev y.x_trace)

(* The junction from [x0] to [y] (y in x0's x_from, with [gap]) at k
   slots: how late y's first item is (<= 0: in time). From x0's last op
   (its [fin]), the gap's ops and y's [head] issue by the rule, where:
   - a PCFG of the port waits until it is idle (x0's end): tport takes a
     CFG only while idle;
   - an item op on the port (a DRV, the first item) waits until x0's last
     item is current (the one ahead);
   - a hold resumes its least cycles after its ADDT, and moves the due by
     as much (the DSL times it from x0's end).
   y's first item must reach the port [accept] before x0's end (the next
   bit time; for a receive the next word's first bit, back to back); an AT
   start, its T by then. *)
(* r3-a: a receive whose machine keeps its RX item armed (x_armed n):
   y's head runs to its first IN, which takes the result of the word
   after x0's; that result is held until the next word's last read
   (n bits on). A gap that re-arms the port (an OUT after PABORT) starts
   from idle: no junction. *)
let armed_head (y : L.xfer) =
  let rec go acc = function
    | [] -> None
    | L.Ev e :: rest -> (
        match e.kind with
        | L.Ev_in when e.bits > 0 -> Some (acc @ e.pre, e)
        | L.Ev_in | L.Ev_ops -> go (acc @ e.pre) rest
        | _ -> None)
    | L.Loop { body; _ } :: rest -> go acc (body @ rest)
  in
  go [] (List.rev y.x_trace)

let armed_junction ?crc_wide isa (x0 : L.xfer) (fin : fin) (gap : L.gap list) (y : L.xfer) n k =
  let port = y.x_port in
  let rearms = List.exists (function L.Gop (Bi.Out { p; _ } | Pabort { p } | Pcfg { p; _ }) -> p = port | _ -> false) gap in
  match (fin.t_end, armed_head y) with
  | None, _ | _, None -> None
  | _ when rearms || not x0.x_recv || x0.x_port <> port -> None
  | Some t_end, Some (hops, ev) ->
      let st = R.issue_start R.variant k in
      st.last <- [ (0, fin.f_last) ];
      let rel v = v - fin.t_last in
      let t = ref 0 and t_a = ref 0 in
      let wait_until v = if v > !t then (t := v; R.issue_wait st v) in
      let run ops = List.iter (fun f -> t := R.issue st f) (facts_of ?crc_wide isa ops) in
      List.iter
        (function
          | L.Gop o -> (match o with Bi.Addt _ -> (run [ o ]; t_a := !t) | _ -> run [ o ])
          | L.Ghold d -> wait_until (!t_a + 2 + d))
        gap;
      run hops;
      let p = max 1 y.x_p in
      (* x0's last read at t_end - p + sample; y's word's n2 bits, then n *)
      let dl = rel t_end - p + y.x_sample + ((ev.bits + n) * p) + 1 in
      Some (!t + pipe - dl)
(* /r3-a *)

let junction ?crc_wide isa (x0 : L.xfer) (fin : fin) (gap : L.gap list) (y : L.xfer) k =
  match y.x_armed with
  | Some n -> armed_junction ?crc_wide isa x0 fin gap y n k (* r3-a *)
  | None ->
  match (fin.t_end, head y) with
  | None, _ | _, None -> None
  | Some t_end, Some (hops, ev) ->
      (* r3-a: a pulse send's last bit is several segment items (one
         ahead each): its last segment's OUT waits until the bit has
         started, not only the bit before *)
      let fin = if x0.x_tail > 0 && not x0.x_recv then { fin with t_last = max fin.t_last (fin.last_start + 1 - pipe) } else fin in
      (* /r3-a *)
      let port = y.x_port in
      let st = R.issue_start R.variant k in
      st.last <- [ (0, fin.f_last) ];
      let rel v = v - fin.t_last in
      let idle = rel t_end and cur = rel (if x0.x_tail > 0 then t_end - x0.x_tail else fin.last_start) in
      let t = ref 0 and dead = ref (rel t_end) and t_a = ref 0 in
      let held = ref false (* r3-a *) in
      let wait_until v = if v > !t then (t := v; R.issue_wait st v) in
      let stop (o : Bi.op) =
        match o with
        | Pcfg { p; _ } when p = port -> true
        | (Out { p; _ } | Outc { p; _ } | Drv { p; _ } | At { p }) when p = port -> true
        | Addt _ -> true
        | _ -> false
      in
      (* a run of ops: issued in segments that end at an op that blocks or is noted *)
      let run ops =
        let rec seg cur = function
          | [] -> if cur <> [] then issue (List.rev cur) None
          | o :: r -> if stop o then (issue (List.rev (o :: cur)) (Some o); seg [] r) else seg (o :: cur) r
        and issue ops last =
          List.iter (fun f -> t := R.issue st f) (facts_of ?crc_wide isa ops);
          match last with
          | Some (Pcfg _) -> wait_until (idle - pipe)
          | Some (Addt _) -> t_a := !t
          (* r3-a: an item after a held level (DRV) waits until the DRV
             is current, at x0's end (it takes the item ahead) *)
          | Some _ when !held -> wait_until (idle + 1 - pipe)
          | Some (Drv _) -> wait_until (cur - pipe); held := true
          (* /r3-a *)
          | Some _ -> wait_until (cur - pipe)
          | None -> ()
        in
        seg [] ops
      in
      (* the gap: runs of ops (ISA B packs each run), holds between *)
      let rec gaps cur = function
        | [] -> run (List.rev cur)
        | L.Gop o :: r -> gaps (o :: cur) r
        | L.Ghold d :: r ->
            run (List.rev cur);
            wait_until (!t_a + 2 + d);
            dead := !dead + d;
            gaps [] r
      in
      gaps [] gap;
      (* to the first item op on the port (a pulse bit's first segment) *)
      let rec upto acc = function
        | [] -> List.rev acc
        | ((Bi.Out { p; _ } | Outc { p; _ } | At { p }) as o) :: _ when p = port -> List.rev (o :: acc)
        | o :: r -> upto (o :: acc) r
      in
      run (upto [] hops);
      Some
        (match ev.kind with
        | L.Ev_at -> !t_a + 2 + ev.bits - !dead
        | _ -> !t + pipe - (!dead - accept))

(* the cycles between a thread's slots at k slots (reports) *)
let gap = R.slot_gap R.variant

type xresult = {
  x : L.xfer;
  slots : int option; (* the fewest slots with no late word (our clock: no pause); None: > 8 *)
  slots_alone : int option; (* the same, the transfer alone (no junction) *)
  ops_bit : float; (* the hottest window: work per bit time *)
  win_bits : int;
  win_ops : int;
  why1 : string; (* at 1 slot *)
  why8 : string; (* at 8 slots (alone: the transfer without its junctions; steady: a long loop's pass over its bits' time) *)
  pause1 : int;
}

let hottest evs =
  (* windows of consecutive events with >= cap bits (the FIFO): the most work per bit *)
  let a = Array.of_list (List.filter (fun e -> e.bits > 0) evs) in
  let n = Array.length a in
  let best = ref (0., 0, 0) in
  for i = 0 to n - 1 do
    let b = ref 0 and c = ref 0 and j = ref i in
    while !j < n && !b < cap do
      b := !b + a.(!j).bits;
      c := !c + a.(!j).c;
      incr j
    done;
    if !b > 0 then
      let r = float !c /. float !b in
      let r0, _, _ = !best in
      if r > r0 then best := (r, !b, !c)
  done;
  !best

let events ?crc_wide isa (x : L.xfer) =
  let flush = cost ?crc_wide isa x.x_flush in
  let flush_ops = facts_of ?crc_wide isa x.x_flush in
  group_soft ~flush ~flush_ops ~first:x.x_soft_first (flat ?crc_wide isa (List.rev x.x_trace))

(* the junctions into [x] at k slots: the latest (cycles late, from
   which transfer), if any is late *)
let late_junction ?crc_wide isa (x : L.xfer) k =
  List.fold_left
    (fun acc ((x0 : L.xfer), gap) ->
      let _, fin = simulate x0 (events ?crc_wide isa x0) k in
      let jl = junction ?crc_wide isa x0 fin gap x k in
      match jl with
      | Some late when late > 0 && (match acc with Some (l, _) -> late > l | None -> true) -> Some (late, x0)
      | _ -> acc)
    None x.x_from

(* r3-b2: a receive after the wait for its pin's edge (x_wake: its budget,
   Barrel_model.wake_budget): 1 (the condition unit) + its first item op's
   issue after the wait leaves X (as an op issued at 0) + the pipe; how
   late, if late *)
let wake_late ?crc_wide isa (x : L.xfer) k =
  match (x.x_wake, head x) with
  | Some d, Some (hops, _) ->
      let rec upto acc = function
        | [] -> List.rev acc
        | ((Bi.Out { p; _ } | Outc { p; _ } | At { p }) as o) :: _ when p = x.x_port -> List.rev (o :: acc)
        | o :: r -> upto (o :: acc) r
      in
      let st = R.issue_start R.variant k in
      st.last <- [ (0, facts (Bi.Wait { src0 = Bi.src_t; src1 = Bi.src_none; target = 0 })) ];
      let t = List.fold_left (fun _ f -> R.issue st f) 0 (facts_of ?crc_wide isa (upto [] hops)) in
      let l = 1 + t + pipe in
      if l > d then Some (l - d) else None
  | _ -> None
(* /r3-b2 *)

let analyse ?crc_wide isa (x : L.xfer) =
  let evs = events ?crc_wide isa x in
  let steady = loops ?crc_wide isa (List.rev x.x_trace) in
  let fits ?(alone = false) k =
    let v, _ = simulate x evs k in
    let v =
      match if alone then None else late_junction ?crc_wide isa x k with
      | None -> v
      | Some (late, x0) ->
          let why = Printf.sprintf "its first item after %s's last is %d cycles late" (if x0 == x then "its own" else x0.x_name) late in
          if x.x_mode = L.Tours then { v with pause = v.pause + late; why = (if v.why = "" then why else v.why) }
          else { v with ok = false; why = (if v.ok then why else v.why) }
    in
    (* r3-b2 *)
    let v =
      match wake_late ?crc_wide isa x k with
      | Some late -> { v with ok = false; why = (if v.ok then Printf.sprintf "its first item after the wait for its edge is %d cycles late" late else v.why) }
      | None -> v
    in
    (* /r3-b2 *)
    let st = List.for_all (fun (ops, b) -> b = 0 || R.pass_cycles R.variant k ops <= b * max 1 x.x_p) steady in
    (v.ok && st && v.pause = 0, v)
  in
  let rec first ?alone k = if k > 8 then None else if fst (fits ?alone k) then Some k else first ?alone (k + 1) in
  let _, v1 = fits 1 in
  let why8 =
    let kw = match Sys.getenv_opt "JS_WHY_K" with Some k -> int_of_string k | None -> 8 in
    let _, va = fits ~alone:true kw and _, v8 = fits kw in
    let st = List.filter_map (fun (ops, b) -> let c = R.pass_cycles R.variant kw ops in if b > 0 && c > b * max 1 x.x_p then Some (Printf.sprintf "steady %d/%d" c (b * max 1 x.x_p)) else None) steady in
    String.concat "; " (List.filter (( <> ) "") ([ (if va.why <> "" then "alone: " ^ va.why else ""); (if v8.why <> va.why then v8.why else "") ] @ st))
  in
  let r, wb, wc = hottest evs in
  let slots = first 1 in
  { x; slots; slots_alone = (if x.x_from = [] then slots else first ~alone:true 1); ops_bit = r; win_bits = wb; win_ops = wc; why1 = v1.why; why8; pause1 = v1.pause }

(* r3-a: the lowering's start-delay check (Barrel_lower.fix_lead): the
   send without its delay [x'] fits (no miss, no pause) at every slot
   count, ISA A and B, where it fits with it [x] *)
let () =
  L.lead_free_ref :=
    fun ~crc_wide x x' ->
      List.for_all
        (fun isa ->
          let e = events ~crc_wide isa x and e' = events ~crc_wide isa x' in
          List.for_all
            (fun k ->
              let v, _ = simulate x e k and v', _ = simulate x' e' k in
              (not (v.ok && v.pause = 0)) || (v'.ok && v'.pause = 0))
            [ 1; 2; 3; 4; 5; 6; 7; 8 ])
        [ A; B ]
(* /r3-a *)

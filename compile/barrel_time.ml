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
   one, with its two ops' facts together. The port's bit FIFOs hold 32 bits each
   way (bisa.ml section 2):
   - an OUT must reach the port before its first bit is due (else a period
     or external-clock line underruns; our clock pauses instead), and
     blocks while the FIFO has no room;
   - an IN waits for its bits; it must take them before the FIFO is full
     (32 more bits arrive);
   - a timed pulse bit (DRV @T, 2 queued) must be queued before its
     symbol starts;
   - a send's IN reads the oldest captured bits (OUT cap); the receive
     split's late read takes the bits skipped after its first.
   Loops with no constant count, or long ones, are run 8 passes and must
   also hold in steady state: a pass's work fits its bits' time. *)
module L = Barrel_lower
module R = Protodsl.Barrel_model
module Bi = Js_asic.Bisa

type isa = A | B

let cost ?crc_wide isa ops = match isa with A -> List.length ops | B -> Barrel_code.b_count ?crc_wide ops

(* An op's facts for the issue rule, from its meaning (bisa.ml section 3;
   the RTL's Hz takes the same from its decode). A CRC's register pair is
   read and written whole (the poly's width is the chip's). *)
let facts (op : Bi.op) : R.facts =
  let w r = 1 lsl r in
  let pr r = w r lor w (r lxor 1) in
  let b = function Bi.R r -> w r | I _ -> 0 in
  let n = function Bi.Nr r -> w r | N _ -> 0 in
  let p = R.plain in
  let port ?(reads = 0) ?(writes = 0) () = { p with reads; writes; port_op = true; port_user = true } in
  let ctl ?(reads = 0) () = { p with reads; control = true } in
  match op with
  | Nop -> p
  | Alu { f; rd; ra; b = bb; _ } -> (
      match f with
      | CMP | CMPC -> { p with reads = w ra lor b bb }
      | MOV -> { p with reads = b bb; writes = w rd }
      | SET -> { p with writes = w rd }
      | EXT | BREV -> { p with reads = w ra; writes = w rd }
      | INS -> { p with reads = w ra lor w rd; writes = w rd }
      | _ -> { p with reads = w ra lor b bb; writes = w rd })
  | Ldi { rd; _ } -> { p with writes = w rd }
  | Crc { rd; rb; _ } -> { p with reads = pr rd lor w rb; writes = pr rd; late = true }
  | Ld { rd; _ } -> { p with writes = w rd; late = true }
  | St { rd; _ } -> { p with reads = w rd }
  | Ldx { rd; ra; _ } -> { p with reads = w ra; writes = w rd; late = true }
  | Push { rd; pair; _ } -> port ~reads:(if pair then pr rd else w rd) ()
  | Pop { rd; pair; _ } -> { (port ~writes:(if pair then pr rd else w rd) ()) with late = true }
  | Chk _ -> { p with port_user = true }
  | Out { r; n = c; _ } -> port ~reads:(w r lor n c) ()
  | In { r; n = c; _ } -> port ~reads:(n c) ~writes:(w r) ()
  | Pstart { rs; _ } -> port ~reads:(w rs) ()
  | Pcfg { r; _ } -> port ~reads:(w r) ()
  | Pstat { r; _ } -> port ~writes:(w r) ()
  | Pabort _ | Drv _ -> port ()
  | Tsmp { rd; _ } -> port ~writes:(w rd) ()
  | Rdp { rd; _ } | Evt { rd; _ } -> { p with writes = w rd; port_user = true }
  | Time { rd } -> { p with writes = w rd }
  | Sett { ra } -> ctl ~reads:(w ra) ()
  | Addt { b = bb; _ } -> ctl ~reads:(b bb) ()
  | Sflg { ra; _ } -> { p with reads = w ra; port_op = true }
  | Bi { ra; _ } -> ctl ~reads:(w ra) ()
  | B _ | Jmp _ | Call _ | Ret | Done | Fail _ | On _ | Off _ -> ctl ()
  | Wait _ -> { (ctl ()) with port_user = true }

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
            (List.concat_map (fun e -> e.ops) b, List.fold_left (fun s e -> s + e.bits) 0 b) :: inner
          else inner)
    tl

(* soft bits gather into 16-bit OUT words, each with the flush's work *)
let group_soft ~flush ?(flush_ops = []) evs =
  let out = ref [] and pb = ref 0 and pc = ref 0 and po = ref [] in
  let word bits c ops = { k = L.Ev_out; bits; c; ops } in
  List.iter
    (fun e ->
      match e.k with
      | L.Ev_soft ->
          pb := !pb + 1;
          pc := !pc + e.c;
          po := !po @ e.ops;
          if !pb = 16 then (
            out := word 16 (!pc + flush) (!po @ flush_ops) :: !out;
            pb := 0;
            pc := 0;
            po := [])
      | L.Ev_out when !pb > 0 ->
          out := { e with bits = !pb; c = e.c + !pc; ops = !po @ e.ops } :: !out;
          pb := 0;
          pc := 0;
          po := []
      | _ ->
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

let pipe = 4
let cap = 32
let start_bits = 16

(* run one transfer's events at k slots *)
let simulate (x : L.xfer) (evs : fev list) k =
  let p = max 1 x.x_p in
  let st = R.issue_start R.variant k in
  let t = ref 0 and s0 = ref None and pos = ref 0 and pause = ref 0 and bad = ref None and skipped = ref [] and capq = ref [] in
  (* the thread's newest op blocks until [v] *)
  let wait_until v = if v > !t then (t := v; R.issue_wait st v) in
  let start () = match !s0 with Some s -> s | None -> let s = !t + pipe in s0 := Some s; s in
  if x.x_recv then s0 := Some pipe;
  let last = List.length evs - 1 in
  List.iteri
    (fun i e ->
      if !bad = None then (
        List.iter (fun f -> t := R.issue st f) e.ops;
        match e.k with
        | L.Ev_cap when !s0 = None && !pos + e.bits < start_bits && i < last ->
            capq := !capq @ [ (!pos, e.bits) ];
            pos := !pos + e.bits
        | (L.Ev_out | L.Ev_soft) when !s0 = None && !pos + e.bits < start_bits && i < last ->
            (* a send starts once its FIFO holds start_bits (or at its
               last word, or when the thread reads) *)
            pos := !pos + e.bits
        | L.Ev_out | L.Ev_soft | L.Ev_cap ->
            let s = start () in
            if e.k = L.Ev_cap then capq := !capq @ [ (!pos, e.bits) ];
            (* room *)
            let shifted = if !t < s then 0 else ((!t - s) / p) + 1 in
            let occ = !pos - shifted in
            if occ + e.bits > cap then wait_until (s + ((!pos + e.bits - cap) * p));
            if !pos > 0 then (
              let due = s + (!pos * p) in
              if !t + pipe > due then
                if x.x_mode = L.Tours then (
                  let d = !t + pipe - due in
                  pause := !pause + d;
                  s0 := Some (s + d))
                else bad := Some (Printf.sprintf "word %d (%d bits) late by %d cycles" i e.bits (!t + pipe - due)));
            pos := !pos + e.bits
        | L.Ev_in ->
            let s = start () in
            (* a send's IN: the oldest captured bits (else the last sent) *)
            let take () =
              let rec go need q =
                match q with
                | [] -> (None, [])
                | (p0, n) :: more -> if n > need then (Some (p0 + need - 1), (p0 + need, n - need) :: more) else if n = need then (Some (p0 + n - 1), more) else go (need - n) more
              in
              match !capq with
              | (p0, _) :: _ ->
                  let l, q = go e.bits !capq in
                  capq := q;
                  (p0, match l with Some l -> l | None -> !pos - 1)
              | [] -> let f = max 0 (!pos - e.bits) in (f, f + e.bits - 1)
            in
            let first, last = if x.x_recv then (!pos, !pos + e.bits - 1) else take () in
            if x.x_recv && !t > s + ((first + cap) * p) + x.x_sample then
              if x.x_mode = L.Tours then (
                let d = !t - (s + ((first + cap) * p) + x.x_sample) in
                pause := !pause + d;
                s0 := Some (s + d))
              else bad := Some (Printf.sprintf "read %d (%d bits) overruns by %d cycles" i e.bits (!t - (s + ((first + cap) * p) + x.x_sample)));
            let s = match !s0 with Some s -> s | None -> s in
            let avail = s + (last * p) + x.x_sample + 3 in
            wait_until avail;
            if x.x_recv then pos := !pos + e.bits
        | L.Ev_skip ->
            (* the split: these bits stay in the RX FIFO *)
            ignore (start ());
            skipped := !skipped @ [ (!pos, e.bits) ];
            pos := !pos + e.bits
        | L.Ev_late -> (
            match !skipped with
            | [] -> bad := Some "a late read with no skipped bits"
            | (first, n) :: more ->
                skipped := more;
                let s = start () in
                if !t > s + ((first + cap) * p) + x.x_sample then bad := Some (Printf.sprintf "late read %d (%d bits) overruns" i n);
                wait_until (s + ((first + n - 1) * p) + x.x_sample + 3))
        | L.Ev_drv ->
            let s = start () in
            let due = s + (!pos * p) in
            if !pos > 0 && !t + pipe > due then bad := Some (Printf.sprintf "pulse bit %d late by %d cycles" !pos (!t + pipe - due));
            (* the queue: at most one symbol ahead *)
            wait_until (s + ((!pos - 1) * p));
            pos := !pos + e.bits))
    evs;
  match !bad with Some why -> { ok = false; pause = !pause; why } | None -> { ok = true; pause = !pause; why = "" }

(* the cycles between a thread's slots at k slots (reports) *)
let gap = R.slot_gap R.variant

type xresult = {
  x : L.xfer;
  slots : int option; (* the fewest slots with no late word (our clock: no pause); None: > 8 *)
  ops_bit : float; (* the hottest window: work per bit time *)
  win_bits : int;
  win_ops : int;
  why1 : string; (* at 1 slot *)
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

let analyse ?crc_wide isa (x : L.xfer) =
  let flush = cost ?crc_wide isa x.x_flush in
  let flush_ops = facts_of ?crc_wide isa x.x_flush in
  let evs = group_soft ~flush ~flush_ops (flat ?crc_wide isa (List.rev x.x_trace)) in
  let steady = loops ?crc_wide isa (List.rev x.x_trace) in
  let fits k =
    let v = simulate x evs k in
    let st = List.for_all (fun (ops, b) -> b = 0 || R.pass_cycles R.variant k ops <= b * max 1 x.x_p) steady in
    (v.ok && st && v.pause = 0, v)
  in
  let rec first k = if k > 8 then None else if fst (fits k) then Some k else first (k + 1) in
  let _, v1 = fits 1 in
  let r, wb, wc = hottest evs in
  { x; slots = first 1; ops_bit = r; win_bits = wb; win_ops = wc; why1 = v1.why; pause1 = v1.pause }

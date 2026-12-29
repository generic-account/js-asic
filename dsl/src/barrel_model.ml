(* The barrel engine's cost model, for the checker's barrel target
   (Proto.target := Barrel). It depends only on the IR: the compiler's own
   timing model (compile/barrel_time.ml) is checked against it by
   xcheck/xcheck.ml, which requires this model's estimates to be upper
   bounds of the compiler's real costs.

   The machine (docs/barrel-rtl.md, hw/src/tport.ml section 3):
   - 8 threads share a 4-stage pipeline through an 8-entry slot table,
     with the issue rule of the RTL (a scoreboard with forwarding:
     [separation] below; the round-3 variant C, the only one since round
     4). The compiler applies the rule op by op to its code; this model
     has op counts only and costs each op at the rule's worst separation
     ([issue_gap]: every 3 cycles rounded up to the slots). An op's effect
     reaches its port [pipe] = 4 cycles after it issues.
   - One timed port per pin. Its shift register holds the current item
     (a word of 1..16 bits, or a segment) and one item ahead. An item
     written to an idle port starts (E_change) [accept] = 2 cycles later;
     the item after it must be accepted 2 cycles before its start, and is
     accepted only once the one before has become current. A receive's
     result is valid the cycle after its word's last read, and must be
     taken by the next word's deposit (its last read); a receive word of a
     new size is a new item, queued 2 cycles before its first bit. Late, a
     port only sets a flag (under, over); the build makes that an error,
     except on a line we clock ourselves: there the clock waits (a pause).

   Costs: the ops a program issues per port word, worked out from the IR
   with the lowering's table (docs/studies/barrel-isa-ab.md section 5): a
   field word LD + OUT (IN + ST), constants merged into 16-bit words
   (LDI + OUT), a CRC op per byte, a stuffed bit a loop pass of the
   putbits / getbits subroutine (7..14), a char ~6..12, a branch its
   test + 1, a pulse bit 4 + 2 a segment. A transfer's events are the port
   words with the ops issued before each (the worst path, as the
   compiler's trace), and loops (streams, run-time skips) that run 8
   passes and must also fit in steady state. *)
open Ir

let chunks w = (w + 15) / 16
let rec tmin = function Cycles n -> Some n | Cycles_of (_, b) -> Option.bind b tmin
let members (p : pin) = match p.kind with Lanes l -> l | _ -> [ p ]
let sum f l = List.fold_left (fun s x -> s + f x) 0 l

(* ---------------- IR version 2 (docs/studies/lang-ext.md) ----------------
   The lang-ext constructs the barrel lowers, by group, as prefixes of
   [Ir.extensions]' names; [unlowered p] is the rest, which both this
   checker (Proto.Barrel.needs) and the compiler (Barrel_lower.lower)
   refuse, naming them. A construct goes into its group's list once both
   this model and the lowering handle it; until then its IR nodes reach
   [lx_refuse] here and in the lowering. *)
let lx_timing : string list = [ "~mark"; "~from"; "~at"; "~on_edge"; "pin ~min_gap" ]
let lx_alpha : string list = [ "chars ~data"; "line ~inverted"; "Timing.pulses symbols"; "sym"; "cells" ]
(* lx-data: feed and checksum (accumulators), repeat, tables and arrays
   (reads, stores, host arrays), shared vars; peek, stream ~keep and
   commit need channel hardware ([lx_asks]) *)
let lx_data : string list = [ "feed"; "checksum"; "repeat"; "table "; "shared var " ]
(* /lx-data *)
let lx_clock : string list = [ "field ~order"; "line ~de"; "Timing.clocked_by ~release_at_edge"; "Timing.clocked ~read"; "park" ]
let lowered_exts = lx_timing @ lx_alpha @ lx_data @ lx_clock

(* lx-clock: Timing.clocked_by ~preload, for the barrel only (the checker's
   [build] and Barrel_lower.lower both take the process through this; the
   interpreter keeps the original). A fresh send whose first item is a
   1-bit constant becomes: drive that bit on tx, wait for the clock's first
   change edge, then the rest as a plain clocked_by send. On the barrel a
   fresh ck-mode TX word drives its first bit at once and changes at the
   change edge after a read, so the rest's first bit is on the pin from the
   change edge on and its next change is the next change edge, as
   ~preload's second bit and on. Anything else keeps ~preload (refused,
   lx_clock_hw). *)
let lx_preload (p : process) =
  let rewrite prev = function
    | Send (({ timing = Clocked_by ({ preload = true; sample = (Rise | Fall) as sample; clock; _ } as c); tx = Some q; _ } as ln), Reserved { e = Const b; width = 1 } :: rest)
      when rest <> [] && (match prev with Some (Send _ | Receive _ | Timed _) -> false | _ -> true) ->
        let lv = if b = "1" then (if q.kind = Open_drain then Released else High) else Low in
        let edge = { e = (if sample = Rise then Falls clock else Rises clock); width = 1 } in
        Some [ Drive (q, lv); Wait (edge, None, None, []); Send ({ ln with timing = Clocked_by { c with preload = false } }, rest) ]
    | _ -> None
  in
  let rec steps prev = function
    | [] -> []
    | n :: tl -> (match rewrite prev n with Some l -> l | None -> [ n ]) @ steps (Some n) tl
  in
  { p with transactions = List.map (fun (t : transaction) -> { t with body = steps None t.body }) p.transactions }
(* /lx-clock *)

let unlowered (p : process) = List.filter (fun e -> not (List.exists (fun pre -> String.starts_with ~prefix:pre e) lowered_exts)) (Ir.extensions (lx_preload p) (* lx-clock *))

(* lx-clock: constructs the barrel refuses for lack of hardware, with the
   ask (docs/studies/lang-ext-clock.md, "Lowered (r4)"); [lx_why e] is
   the name the gate messages show *)
let lx_clock_hw =
  [ ( "Timing.clocked_by ~preload",
      "lowered only for a fresh send on a Rise/Fall line whose first item is a 1-bit constant (lx_preload); else needs hardware: tport ck mode takes a fresh TX word's first change at the change edge after a read, so a first bit from a field cannot be followed by a change at the first change edge; ask: a preload mode bit (Pm bit 13 is free) that starts a TX word in ph_cw, ~1 flop + 2 muxes" );
    ( "~sample:Both",
      "needs hardware on their clock: tport ck reads on one edge and changes on the next, so with erise|efall it moves a bit per two edges; ask: in ck mode with both edges, E_read and E_change on every edge (change at edge + a), a few gates in the edge logic, no flop; on our clock: not lowered (r4)" ) ]
let lx_why e = match List.assoc_opt e lx_clock_hw with Some why -> e ^ " (" ^ why ^ ")" | None -> e
(* /lx-clock *)

(* lx-data: the constructs the chip cannot lower without new hardware,
   with what each needs (docs/studies/lang-ext-data.md, "Lowered (r4)") *)
let lx_asks =
  [ ("peek", "hardware: a channel read at head + i without removing it (a POP flag peek with an index register, waiting for i + 1 words; bchan/ISA)");
    ("stream ~keep", "hardware: a per-channel read cursor (kept words) apart from the head, POPs of a kept stream at it (bchan/ISA)");
    ("commit", "hardware: a channel op that removes the kept words (CCOMMIT ch: head += kept; bchan/ISA)") ]

(* the unlowered constructs, each with the hardware it waits for if any *)
let unlowered_why p = List.map (fun e -> match List.assoc_opt e lx_asks with Some h -> Printf.sprintf "%s (%s)" e h | None -> lx_why e (* lx-clock *)) (unlowered p)
(* /lx-data *)

exception Lx_unmodelled of string
let lx_refuse what = raise (Lx_unmodelled ("Barrel_model: " ^ what ^ " is not modelled yet (lang-ext)"))

(* lx-alpha: alphabets (Timing.pulses symbols) on the barrel. A send on
   an alphabet line is a pulses send (the same segment items per data
   bit: Ir.Symbols' sender is Pulses'), so the lowering and this model
   take it as one: [lx_symbols] rewrites each such send's line to
   Pulses. A [sym] sent is its segments, inline; [syms ~into:v] a BNEI
   chain on v over its symbols (v past the last: the last, as the
   interpreter), the worst arm's ops and the shortest arm's bits (the
   next items' due times are then never later than on any path). Receives on alphabet lines (the ~tol reader,
   sym/syms read) are refused: [lx_symbols_refusal]. *)
let as_pulses (l : line) =
  match l.timing with Symbols { zero; one; read; tol; _ } -> { l with timing = Pulses { zero; one; read = (if tol = None then read else None) } } | _ -> l

(* Raw cells on a line with no cell coding (NRZ, a period or clocked
   line): constant wire bits that bypass CRC, framing and stuffing; outside
   those regions an expect of them (reserved without ~else_), the
   constant in the line's bit order *)
let raw_line (l : line) = l.coding = Nrz && match l.timing with Period _ | Clocked _ | Clocked_by _ -> true | _ -> false

let rec lx_raw (l : line) (n : node) : node =
  let m = List.map (lx_raw l) in
  match n with
  | Raw { cells; else_ } ->
      let b = List.map (fun c -> if c then '1' else '0') (if l.bit_order = Lsb_first then List.rev cells else cells) in
      let c = { e = Const (String.of_seq (List.to_seq b)); width = List.length cells } in
      (match else_ with Some el -> Expect (c, el) | None -> Reserved c)
  | Expect (c, el) -> Expect (c, el)
  | Monitored x -> Monitored { x with over = m x.over }
  | Arbitration x -> Arbitration { x with over = m x.over }
  | By_receiver b -> By_receiver (m b)
  | Branch (c, a, b) -> Branch (c, m a, m b)
  | n -> n (* Crc, Stuffed, Chars, Feed, Coded: kept (refused) *)

let rec lx_symbols_node (n : node) : node =
  let m = List.map lx_symbols_node in
  let mo = Option.map m in
  match n with
  | Send (l, its) when (match l.timing with Symbols _ -> true | _ -> false) -> Send (as_pulses l, its)
  | Send (l, its) when raw_line l -> Send (l, List.map (lx_raw l) its)
  | Receive (l, h, its) when raw_line l -> Receive (l, h, List.map (lx_raw l) its)
  | Send _ | Receive _ -> n
  | Branch (c, a, b) -> Branch (c, m a, m b)
  | Wait (c, t, el, s) -> Wait (c, t, el, m s)
  | Machine x -> Machine { x with states = List.map (fun (k, b) -> (k, m b)) x.states }
  | Timed x -> Timed { x with step = lx_symbols_node x.step; else_ = m x.else_ }
  | Repeat x -> Repeat { x with body = m x.body }
  | Expect (c, l) -> Expect (c, m l)
  | Stream x -> Stream { x with else_ = mo x.else_ }
  | n -> n

let lx_symbols (p : process) =
  if List.exists (fun e -> e = "Timing.pulses symbols (other levels, ~others, ~tol)" || e = "sym" || e = "cells") (Ir.extensions p) then
    { p with transactions = List.map (fun (t : transaction) -> { t with body = List.map lx_symbols_node t.body }) p.transactions }
  else p

(* the syms in items, and whether there are any *)
let rec lx_syms (l : node list) =
  List.concat_map
    (fun (i : node) ->
      match i with
      | Sym { syms; _ } -> syms
      | Expect (_, l) | By_receiver l -> lx_syms l
      | Crc { over; _ } | Arbitration { over; _ } | Feed { over; _ } -> lx_syms over
      | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> lx_syms over @ lx_syms (Option.value else_ ~default:[])
      | Monitored { over; else_ } | Coded { over; else_ } -> lx_syms over @ lx_syms else_
      | Branch (_, a, b) -> lx_syms a @ lx_syms b
      | _ -> [])
    l

let lx_has_sym l = lx_syms l <> []

(* why the barrel refuses a process's alphabet use, if it does (after [lx_symbols]) *)
let lx_symbols_refusal (p : process) =
  let found = ref None in
  let rec walk (n : node) =
    (match n with
    | Receive ({ timing = Symbols { tol; _ }; _ }, _, _) ->
        if !found = None then
          found :=
            Some
              (if tol <> None then "a receive on a Timing.pulses ~tol line (the length reader: edge stamps and a compare per segment, not lowered yet)"
               else "a receive on an alphabet line (Timing.pulses symbols: not lowered yet)")
    | Receive (ln, _, its) | Send (ln, its) ->
        let rcv = match n with Receive _ -> true | _ -> false in
        let raw_why (l : line) =
          match l.coding with
          | Cells _ -> "raw cells on a Coding.cells line (no port cell table: ask 8; the table bypass: ask 4)"
          | _ when raw_line l -> "raw cells inside a crc, stuffed, chars, feed or coded region (they bypass it: not lowered)"
          | _ -> "raw cells on this line (lowered on NRZ period and clocked lines)"
        in
        let pulses = match ln.timing with Pulses _ -> true | _ -> false in
        let say m = if !found = None then found := Some m in
        let rec items ~mon l =
          List.iter
            (fun (i : node) ->
              (match i with
              | Sym _ when rcv -> say "a sym read (only sent syms are lowered)"
              | Sym _ when not pulses -> say "a sym on a line that is not an alphabet"
              | Sym _ when mon -> say "a sym sent in a monitored or arbitration region (no readback per symbol: not lowered)"
              | Raw _ -> say (raw_why ln)
              | _ -> ());
              let mon = mon || match i with Monitored _ | Arbitration _ -> true | _ -> false in
              List.iter (items ~mon) (sub i))
            l
        and sub (i : node) = match i with
          | Expect (_, l) | By_receiver l -> [ l ]
          | Crc { over; _ } | Arbitration { over; _ } | Feed { over; _ } -> [ over ]
          | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
          | Monitored { over; else_ } | Coded { over; else_ } -> [ over; else_ ]
          | Branch (_, a, b) -> [ a; b ]
          | _ -> []
        in
        items ~mon:false its
    | _ -> ());
    match n with
    | Branch (_, a, b) -> List.iter walk a; List.iter walk b
    | Wait (_, _, _, s) -> List.iter walk s
    | Machine { states; _ } -> List.iter (fun (_, b) -> List.iter walk b) states
    | Timed { step; else_; _ } -> walk step; List.iter walk else_
    | Repeat { body; _ } -> List.iter walk body
    | _ -> ()
  in
  List.iter (fun (t : transaction) -> List.iter walk t.body) p.transactions;
  !found
(* /lx-alpha *)
(* lx-timing: F1 anchored timing (docs/studies/lang-ext-timing.md,
   "Lowered (r4)"). The lowering's constants for a start it times with
   its own AT (compile/barrel_lower.ml lx_xfer), each for an op at most
   every 8 cycles (A at 1 slot, the slowest): *)
let lx_m = 72 (* the WAIT until a + lo - lx_m (it wakes <= 9 late), then ADD, SETT, ST, AT: the AT >= 31 before T *)
let lx_margin = 40 (* the check's TIME by a + lo - lx_m - lx_margin: the WAIT issues by its T *)
let lx_d0 = 96 (* the late path: T >= its TIME + lx_d0 (8 ops to the AT): the AT >= 31 before T *)
let lx_at_bits = 30 (* the trace's Ev_at: the first item starts >= 2 + this after the op before the AT (>= 1 before it) *)
let lx_in_lag = 4 (* a receive's mark: the TIME's issue after the first IN's, at the least (A's interlock) *)

(* The time since an anchor on the worst path: [lf] fixed cycles (holds,
   bit times) + [ln] ops (each the issue gap at k slots), counted from
   the anchor ([lo] None) or from the entry of a machine state (Some its
   label, resolved at the machine's end). [lf] >= lx_unb: no bound (a
   wait for a condition, a channel, the other side). *)
type lx_av = { lo : int option; lf : int; ln : int }

let lx_unb = 1 lsl 40
let lx_gap_key (p : pin) = -1 - p.pin_id

(* the keys a process's anchors and min_gap watches use *)
let lx_keys_of (p : process) =
  let rec pins (x : expr) = match x.e with Rises q | Falls q -> if q.min_gap <> None then [ lx_gap_key q ] else [] | Op (_, l) -> List.concat_map pins l | _ -> [] in
  let rec node (n : node) =
    (match n with
    | Timed { mark = Some m; _ } -> [ m.anc_id ]
    | Wait (c, _, _, _) -> pins c
    | _ -> [])
    @ List.concat_map (List.concat_map node) (Cond_net.arms n)
  in
  List.sort_uniq compare (List.concat_map (fun (t : transaction) -> List.concat_map node t.body) p.transactions)
let lx_alt l (a : lx_av) =
  match List.partition (fun b -> b.lo = a.lo) l with
  | [], _ -> l @ [ a ]
  | b :: _, rest -> rest @ [ { a with lf = min lx_unb (max a.lf b.lf); ln = max a.ln b.ln } ]
let lx_merge x y =
  List.fold_left (fun acc (k, l) -> match List.assoc_opt k acc with None -> acc @ [ (k, l) ] | Some l0 -> List.remove_assoc k acc @ [ (k, List.fold_left lx_alt l0 l) ]) x y
(* /lx-timing *)

(* ---------------- The machine ---------------- *)


(* The issue rule (hw/src/barrel.ml's Hz; docs/barrel-rtl.md "Slots and
   hazards"), shared with the compiler's timing (compile/barrel_time.ml),
   which takes each op's facts from its compiled code. *)
type facts = {
  reads : int; (* register words read: bit k for rk *)
  writes : int; (* register words written *)
  late : bool; (* the result is made in W: LD, LDX, POP, CRC *)
  port_op : bool; (* changes port / channel state *)
  port_user : bool; (* reads port / channel / event state in X *)
  control : bool; (* branch, CALL, RET, WAIT, ON, OFF, SETT, ADDT, DONE, FAIL *)
}

let plain = { reads = 0; writes = 0; late = false; port_op = false; port_user = false; control = false }

(* an op that could be anything: the worst for whatever follows it *)
let any = { reads = 0xFF; writes = 0xFF; late = true; port_op = true; port_user = true; control = true }

(* the fewest cycles from the issue of op [j] to that of a later op [i]
   of the same thread (the D-stage check) *)
let separation (j : facts) (i : facts) =
  let raw = j.writes land i.reads <> 0 in
  List.fold_left max 1
    [ (if j.control then 3 else 1);
      (if not raw then 1 else if j.late then 2 else 1);
      (if j.port_op && i.port_user then 2 else 1) ]

(* the worst separation after any op *)
let worst_separation = separation any any

(* A thread with k slots is counted at its evenly spaced part: the
   largest power of two m <= k, one slot every 8 / m cycles (H6: k = 3
   slots can't be evenly spaced in 8, and its worst gap is not 8/3; the
   rest of its slots only make it earlier). The image's slot table
   (compile/barrel_image.ml) gives every thread m entries exactly 8 / m
   apart, so this is a bound of the real table: exact for k = 1, 2, 4, 8. *)
let even_slots k =
  if k < 1 || k > 8 then invalid_arg "slot count";
  if k >= 8 then 8 else if k >= 4 then 4 else if k >= 2 then 2 else 1

let slot_gap k = 8 / even_slots k

(* The issue cycles of a thread's ops, one after the other: each at its
   thread's first slot (every [g] cycles from [base]) at or after the
   previous op's + 1 and every older op's + its separation. Starts as if
   an op had issued at 0. *)
type issue = { g : int; mutable base : int; mutable last : (int * facts) list (* newest first *) }

let issue_start k = { g = slot_gap k; base = 0; last = [ (0, plain) ] }
let issue_now st = match st.last with (t, _) :: _ -> t | [] -> 0

let issue st f =
  let lower = List.fold_left (fun m (t, j) -> max m (t + separation j f)) (issue_now st + 1) st.last in
  let t = st.base + ((lower - st.base + st.g - 1) / st.g * st.g) in
  st.last <- (t, f) :: (match st.last with a :: b :: _ -> [ a; b ] | l -> l);
  t

(* the thread's newest op blocks until [t]: it goes then, and its slots
   are counted from there *)
let issue_wait st t =
  match st.last with
  | (t0, f) :: older when t > t0 ->
      st.base <- t;
      st.last <- (t, f) :: older
  | _ -> ()

(* the cycles a pass of a loop body takes in steady state *)
let pass_cycles k body =
  if body = [] then 0
  else
    let st = issue_start k in
    List.iter (fun f -> ignore (issue st f)) body;
    let t1 = issue_now st in
    List.iter (fun f -> ignore (issue st f)) body;
    issue_now st - t1

(* The checker has op counts, not ops: each op is costed at the worst
   separation (3), rounded up to the thread's slots: an upper bound of the
   rule for any code. *)
let issue_gap k =
  let g = slot_gap k in
  let w = worst_separation in
  (w + g - 1) / g * g

let pipe = 4
let accept = 2

(* The timing guards (hw/src/barrel.ml, tport.ml section 2; council-1
   H3-H5):
   - a timer: T at most [t_max] cycles ahead of the ADDT that sets it (T
     reached is a 16-bit compare: under 2^15, less a margin); longer
     waits are chained ([timer]);
   - AT: 5 <= T - w <= 4098 on an idle port (w its W cycle), else the
     port's flag late (a fault): the compiler's start delay is at most
     [at_max];
   - a port phase (a, b, a segment, a pulse read) is at most [phase_max]
     counts of the port's tick (tport x8): 1, 16 or 256 cycles, the
     smallest that holds every phase of the line ([tick_for]); a phase is
     then its count, rounded, times the tick ([in_ticks]). *)
let t_max = 32768 - 64
let at_max = 4096
let phase_max = 4095
let ticks = [ (0, 1); (1, 16); (2, 256) ] (* x8 value, cycles a count *)

let tick_for phases = List.find_opt (fun (_, u) -> List.for_all (fun c -> c <= phase_max * u) phases) ticks
let in_ticks u c = max 1 ((c + (u / 2)) / u)

(* a phase of c cycles on a port at the tick for [phases]: what it lasts *)
let phase_cycles phases c = match tick_for phases with Some (_, u) -> u * in_ticks u c | None -> c

(* r4-fuzz3 F1: the words of a constant skip in a send, in bits. tport
   takes a released (not tx) word on a Manchester port for a Manchester RX
   word, which waits for the line's edges, so a skip there goes out as
   released segments at the idle level instead (LDI, OUT seg: the same 2
   ops a word), each at most [phase_max] counts of the port's tick. A
   run-time bit time has no constant segment: [None]. *)
let skip_chunks (l : line) n =
  let k =
    match (l.coding, l.timing) with
    | Manchester, Period { bit = Cycles p; _ } ->
        let u = match tick_for [ p / 2; p - (p / 2) ] with Some (_, u) -> u | None -> 256 in
        Some (max 1 (min 16 (phase_max * u / p)))
    | Manchester, _ -> None
    | _ -> Some 16
  in
  Option.map (fun k -> let rec go n = if n <= 0 then [] else let c = min k n in c :: go (n - c) in go n) k
let sync = 3 (* an IN's data is seen this long after the bit's read: the compiler's figure *)
let fifo_start = 16 (* a send's first item: held until this many bits are queued (or the last) *)
let gap k = issue_gap k

(* the fewest slots at which a thread issues as fast as at 8: more do
   not help (8: the worst separation, 3, rounds up to 4 at fewer) *)
let best_slots =
  let rec first k = if issue_gap k = issue_gap 8 then k else first (k + 1) in
  first 1
let top_gap = gap 8

(* ---------------- Ops ---------------- *)

(* Ops to work an expression out into registers (ISA A: one op a word). *)
let rec ops x =
  let sub = function
    | Op (_, l) | Concat l -> l
    | Mux (s, l) | Shift (s, l) -> s :: l
    | Select (a, _, _) -> [ a ]
    | _ -> []
  in
  let operands = sum ops (sub x.e) in
  match x.e with
  | Reg _ | Const _ -> chunks x.width
  | Op (("==:" | "<:"), l) -> operands + List.fold_left (fun m (y : expr) -> max m (chunks y.width)) 1 l + 1
  | Op (("*:" | "*+"), _) -> operands + (8 * x.width)
  | Op (("&:" | "|:" | "^:" | "~:"), _) -> operands + chunks x.width
  | Op (_, _) -> operands + (2 * chunks x.width)
  | Mux (s, l) when List.length l > 2 && chunks x.width = 1 && List.for_all (fun (c : expr) -> match c.e with Const _ -> true | _ -> false) l ->
      (* a table in the data page: LDX *)
      ops s + 1
  | Mux (_, [ _; _ ]) -> (* the test, a SEL a word (an LDI for a constant) *) operands + 1 + (2 * chunks x.width)
  | Mux (_, l) -> (* CMP and a SEL a word for each case after the first *) operands + chunks x.width + (List.length l * (1 + (2 * chunks x.width)))
  | Shift (s, l) -> (
      (* by a run-time amount: SHL / SHR (two words: and the carry across) *)
      match l with b :: _ -> ops s + ops b + (5 * chunks x.width) + 2 | [] -> ops s)
  | Select (_, _, lo) ->
      (* a word inside a source word: SHR or EXT; across two: SHR, INS *)
      operands + if chunks x.width = 1 && (lo mod 16) + x.width <= 16 then 1 else 2 * chunks x.width
  | Concat l ->
      (* each piece of a part: EXT, INS (a constant: an OR); a word an LDI *)
      let off = ref 0 in
      chunks x.width
      + sum
          (fun (p : expr) ->
            let o = !off in
            off := o + p.width;
            let pieces = ((o mod 16) + p.width + 15) / 16 + if o mod 16 = 0 then 0 else 1 in
            match p.e with Const _ -> pieces | _ -> ops p + (2 * pieces))
          (List.rev l)
  | Is _ | Rises _ | Falls _ -> 2
  | Stable _ | Has_data _ | Has_room _ -> 2
  (* lx-data: LDI, CMP, SEL (the clamp to a zero pad), ADD (two-word
     elements), an LDX a word *)
  | Index (t, i) -> ops i + 4 + chunks t.elt

let rec dest_parts d = match d.e with Concat l -> List.concat_map dest_parts l | _ -> [ d ]

(* r4-fuzz3 (F2): a receive's field with a constant ~bits c below its
   width reads its first c bits in wire order (Msb_first: the top ones),
   the rest 0, as the interpreter does. Each word of the field's parts
   (dest_parts, the first the top; [rx_parts_lo]: each with its lowest
   bit in the field) reads [rx_bits_cover]: (m, sh) the m bits it takes
   (one read, the word's alignment) moved up by sh, or (0, 0): none read,
   the word 0. The lowering (barrel_lower's receive field) and the cost
   model below both use it. *)
let rx_parts_lo (parts : expr list) =
  let _, l = List.fold_right (fun (p : expr) (lo, acc) -> (lo + p.width, (p, lo) :: acc)) parts (0, []) in
  l

let rx_bits_cover ~lsb ~width ~count ~lo ~n =
  let clo, chi = if lsb then (0, count - 1) else (width - count, width - 1) in
  let a = max lo clo and b = min (lo + n - 1) chi in
  if a > b then (0, 0) else (b - a + 1, a - lo)

(* a store: ST a word, a part of a concatenation also its INS *)
let stores d = match d.e with Concat l -> sum (fun p -> (3 * chunks p.width)) (List.concat_map dest_parts l) | _ -> chunks d.width

(* ---------------- Traces ---------------- *)

type kind = Out | In | Skip | Late_read | Soft (* a bit into a software accumulator *) | Drv (* a pulse bit *) | Work (* ops only: a bit subroutine's call and the work before it *)
type ev = {
  k : kind;
  bits : int;
  c : int;
  rx : bool; (* the other side's bits, read: not a sender's readback *)
  dec : bool; (* a branch since the event before: this word waits for its test (a decision) *)
}
type tl = Ev of ev | Loop of { body : tl list; iters : int option }
type mode = Tperiod | Tours (* we clock the line *) | Ttheirs | Tpulses

(* The work between two transfers on one port (the junction check,
   [late_junction]), newest first while building: ops, a hold's least
   cycles, a wait until the port is idle (a PCFG of it: tport takes a CFG
   only while idle), a wait until the transfer's last item is current (an
   item op: the held level a send ends with) *)
type jgap = Jops of int | Jhold of int | Jidle | Jtxr
  (* r3-a: a held level (DRV) of a pin: an item after it waits until it
     is current, at the end of the transfer before (it takes the item
     ahead); Jtxr is the send's own *)
  | Jdrv of int

type xfer = {
  x_name : string;
  x_line : line;
  mode : mode;
  p : int option; (* cycles per bit time at the line's top speed (pulses: the shorter symbol); None: no ~min *)
  sample : int; (* the read point after the change *)
  recv : bool;
  segs : int list; (* pulses: the shortest segment at each position of a symbol *)
  mutable trace : tl list; (* reversed while building *)
  mutable flush : int; (* a soft writer's flush ops (every 16 bits) *)
  mutable jport : int; (* the pin of its port *)
  mutable setup : int; (* its port setup's ops that the trace does not count (timing only) *)
  mutable setup_idle : bool; (* its setup may configure the port (a PCFG: waits until it is idle) *)
  mutable split_first : bool; (* a send whose first value the lowering may send as a short word first (MSB first, wider than 16 bits, not a multiple) *)
  mutable packs_first : bool; (* a send whose first item the lowering sends as a 16-bit word (a stream of bytes, packed in twos) *)
  mutable from : (xfer * jgap list) list; (* the transfers on its port it may follow with no wait between, and the gap (in order) *)
  mutable x_in : (jsrc * jgap list) list; (* while building: [from], machine states unresolved *)
  mutable armed : int option; (* r3-a: a receive whose machine keeps its RX item (this size) armed *)
  mutable wake : int option; (* r3-b2: after a wait for its pin's edge: the cycles its first item has ([wake_budget]) *)
  mutable slack : int; (* r4-fuzz3-c1: a receive's junction slack ([rx_slack]) *)
}

and jsrc = Jx of xfer | Jl of int

type soft = { s_key : string; s_bit : int; s_flush : int; s_kind : kind; s_size : int (* the subroutine's words *); s_rx : bool (* it reads the other side's bits *) }

type st = {
  mutable acc : int; (* ops on the worst path since the last event *)
  mutable words : int; (* program words (ISA A), static *)
  mutable cur : xfer option;
  mutable last : (line * xfer) option;
  mutable xfers : xfer list;
  mutable softs : soft list;
  mutable pending : (unit -> unit) list; (* out-of-line code *)
  cn : Cond_net.t; (* the condition unit's entries (Cond_net, as the compiler builds them) *)
  mutable ons : int;
  mutable max_ons : int;
  mutable ports : int list; (* pin ids *)
  mutable clocks : int list;
  mutable issues : string list;
  mutable name : string;
  mutable dec : bool; (* a branch on bits read in this transfer since the last event *)
  mutable got : int list; (* registers holding bits read in the current transfer (or worked out from them) *)
  unpaired : int list; (* channels whose streams move one word a pass ([unpaired_channels]) *)
  (* junctions: the open gaps, the edges into machine states (label, gap),
     the ports' configurations known on this path (pin, key), labels *)
  mutable pend : (jsrc * jgap list) list;
  mutable jedges : (int * (jsrc * jgap list)) list;
  mutable known : (int * (line * bool * bool * bool * bool)) list;
  (* r3-a: the pinned ports whose run-time lengths (params only) the
     machine's start sets, with their key *)
  mutable pinned_rt : (int * (line * bool * bool * bool * bool)) list;
  (* the machine's armed ports (pin, RX item size): its receives' item
     repeats across passes, re-armed only after an abort *)
  mutable armed_pins : (int * int) list;
  (* /r3-a *)
  mutable labels : int;
  mutable jstates : (int * int) list; (* the nearest machine's states -> labels *)
  (* lx-timing: the live anchors (and min_gap watches: [lx_gap_key]) with
     the time since each; per machine state label, the anchors at its
     gotos; checks waiting for a state's entry; the slots the checks need;
     anchors that are a receive's first IN, not its start (up to 2 gaps late) *)
  mutable lx_anc : (int * lx_av list) list;
  mutable lx_gotos : (int * (int * lx_av list) list) list;
  mutable lx_defer : (int * int * lx_av * (lx_av -> unit)) list; (* label, key, the alternative, the check *)
  mutable lx_aslots : int;
  mutable lx_late : int list;
  mutable lx_keys : int list; (* every anchor's and min_gap watch's key in the process *)
  (* /lx-timing *)
  mutable conf_words : (int * (line * bool * bool * bool * bool)) list; (* lx-clock: the configurations whose words are counted (port, conf_key) *)
}

let jadd n = function Jops m :: r -> Jops (m + n) :: r | g -> Jops n :: g
let pend_ops st n = if st.cur = None && n > 0 then st.pend <- List.map (fun (s, g) -> (s, jadd n g)) st.pend

(* lx-timing *)
let lx_map st f = st.lx_anc <- List.map (fun (k, l) -> (k, List.map f l)) st.lx_anc
let lx_ops st n = if n > 0 then lx_map st (fun a -> { a with ln = a.ln + n })
let lx_fixed st d = lx_map st (fun a -> { a with lf = min lx_unb (a.lf + d) })
let lx_unbound st = lx_map st (fun a -> { a with lf = lx_unb })
(* /lx-timing *)

let op st n =
  st.acc <- st.acc + n;
  st.words <- st.words + n;
  if st.cur = None then lx_ops st n (* lx-timing *);
  pend_ops st n

(* sends under an armed ~on not through yet, on this path (their count) *)
let open_sends = ref 0

let jlen g = sum (function Jops n -> n | Jhold _ | Jidle | Jtxr | Jdrv _ -> 1) g

(* after a branch: both arms' gaps, the longer one from each start *)
let merge_pend a b =
  List.fold_left
    (fun acc (s, g) ->
      match List.partition (fun (s', _) -> s' == s) acc with
      | [], _ -> acc @ [ (s, g) ]
      | (_, g') :: _, rest -> if jlen g' >= jlen g then acc else rest @ [ (s, g) ])
    a b

let pend_jump st l =
  List.iter (fun sg -> st.jedges <- (l, sg) :: st.jedges) st.pend;
  st.pend <- []

let event ?(rx = false) st k bits =
  (match st.cur with Some x -> x.trace <- Ev { k; bits; c = st.acc; rx; dec = st.dec } :: x.trace | None -> ());
  st.dec <- false;
  st.acc <- 0

let rec cost_tl = function Ev e -> e.c | Loop { body; _ } -> sum cost_tl body

(* the worse of two arms, as the compiler's fork: more events, then more ops *)
let fork st f1 f2 =
  let acc0 = st.acc and tr0 = match st.cur with Some x -> x.trace | None -> [] in
  let pend0 = st.pend and known0 = st.known in
  let anc0 = st.lx_anc (* lx-timing *) in
  let cur = st.cur in
  let set t = match cur with Some x -> x.trace <- t | None -> () in
  f1 ();
  let acc1 = st.acc and tr1 = match cur with Some x -> x.trace | None -> [] in
  let pend1 = st.pend and known1 = st.known in
  let anc1 = st.lx_anc (* lx-timing *) in
  st.acc <- acc0;
  st.pend <- pend0;
  st.known <- known0;
  st.lx_anc <- anc0 (* lx-timing *);
  set tr0;
  f2 ();
  st.lx_anc <- lx_merge anc1 st.lx_anc (* lx-timing *);
  st.pend <- merge_pend pend1 st.pend;
  st.known <- List.filter (fun k -> List.mem k known1) st.known;
  let acc2 = st.acc and tr2 = match cur with Some x -> x.trace | None -> [] in
  let cost acc tr = (List.length tr, sum cost_tl tr + acc) in
  if cost acc1 tr1 >= cost acc2 tr2 then (st.acc <- acc1; set tr1) else (st.acc <- acc2; set tr2)

let loop st iters f =
  match st.cur with
  | None -> f ()
  | Some x ->
      let before = x.trace in
      x.trace <- [];
      f ();
      let body = List.rev x.trace in
      x.trace <- Loop { body; iters } :: before

let rec show_cond (x : expr) =
  match x.e with
  | Reg (_, n, id) -> Printf.sprintf "%s#%d" n id
  | Const b -> b
  | Op (o, l) -> o ^ "(" ^ String.concat "," (List.map show_cond l) ^ ")"
  | Is (p, l) -> Printf.sprintf "is(%d,%s)" p.pin_id (match l with Low -> "0" | High -> "1" | Released -> "z")
  | Rises p -> Printf.sprintf "rises(%d)" p.pin_id
  | Falls p -> Printf.sprintf "falls(%d)" p.pin_id
  | Stable (c, t) -> Printf.sprintf "stable(%s,%s)" (show_cond c) (match t with Cycles n -> string_of_int n | Cycles_of (e, _) -> show_cond e)
  | Has_data (c, w) -> Printf.sprintf "data(%d,%s)" c.chan_id (show_cond w)
  | Has_room (c, w) -> Printf.sprintf "room(%d,%s)" c.chan_id (show_cond w)
  | Mux (s, l) -> "mux(" ^ String.concat "," (List.map show_cond (s :: l)) ^ ")"
  | Select (a, h, l) -> Printf.sprintf "%s[%d:%d]" (show_cond a) h l
  | Concat l -> "{" ^ String.concat "," (List.map show_cond l) ^ "}"
  | Shift (a, l) -> "shift(" ^ String.concat "," (List.map show_cond (a :: l)) ^ ")"
  | Index (t, i) -> Printf.sprintf "%s[%s]" t.tbl_name (show_cond i)

let rec cond_vars (x : expr) =
  match x.e with
  | Reg ((Var | Result), _, id) -> [ id ]
  | Op (_, l) | Concat l -> List.concat_map cond_vars l
  | Mux (s, l) | Shift (s, l) -> List.concat_map cond_vars (s :: l)
  | Select (a, _, _) | Stable (a, Cycles _) -> cond_vars a
  | Stable (a, Cycles_of (e, _)) -> cond_vars a @ cond_vars e
  | Has_data (_, w) | Has_room (_, w) -> cond_vars w
  | _ -> []

(* A watched condition: entries of the condition unit (Cond_net: the
   compiler's own, built before the code by Cond_net.prescan). Its cost
   as the watching step starts: a CLR of a fired bit, and each run-time
   length's write (its ops, + 1 a word over 16 bits, + 3 each word past
   the first, + 5: clamp, - 1, PCFG). *)
let watch ?fired ?(level = false) st (x : expr) =
  match x.e with
  | Has_data _ | Has_room _ | Const _ -> ()
  | _ -> (
      match Cond_net.use ?fired st.cn x with
      | u ->
          (match u with Fired _ when not level -> op st 1 | _ -> ());
          (* r3-de: over 12 bits, the tick select (barrel_lower write_thr_ts):
             h = len - 1 and its u and thr (both ways), the ctl if ts changed, thr *)
          List.iter
            (fun (_, len) ->
              op st (if len.width > 12 then ops len + (3 * chunks len.width) + 22 else ops len + 1 + (3 * (chunks len.width - 1)) + 5))
            (Cond_net.runtime_of_use st.cn u)
          (* /r3-de *)
      | exception Cond_net.Unsupported m -> if not (List.mem m st.issues) then st.issues <- st.issues @ [ m ])

(* an edge or stable read in an expression: an entry's level (EVT) *)
let rec watch_sub st (x : expr) =
  match x.e with
  | Rises _ | Falls _ | Stable _ -> watch ~level:true st x
  | Op (_, l) | Concat l -> List.iter (watch_sub st) l
  | Mux (s, l) | Shift (s, l) -> List.iter (watch_sub st) (s :: l)
  | Select (a, _, _) -> watch_sub st a
  | _ -> ()

(* a pin level read (RDP) names the pin's chip port: one port per pin *)
let rec read_pins (x : expr) =
  match x.e with
  | Is (p, _) -> [ p ]
  | Op (_, l) | Concat l -> List.concat_map read_pins l
  | Mux (s, l) | Shift (s, l) -> List.concat_map read_pins (s :: l)
  | Select (a, _, _) | Stable (a, _) -> read_pins a
  | _ -> []

let add_port_ref : (st -> pin -> unit) ref = ref (fun _ _ -> ())
let eval st x = watch_sub st x; List.iter (!add_port_ref st) (read_pins x); ops x

let rec reg_ids (x : expr) =
  match x.e with
  | Reg (_, _, id) -> [ id ]
  | Op (_, l) | Concat l -> List.concat_map reg_ids l
  | Mux (s, l) | Shift (s, l) -> List.concat_map reg_ids (s :: l)
  | Select (a, _, _) | Stable (a, _) -> reg_ids a
  | Has_data (_, w) | Has_room (_, w) -> reg_ids w
  | _ -> []

let got st (d : expr) = st.got <- reg_ids d @ st.got
let decides st (c : expr) = if List.exists (fun i -> List.mem i st.got) (reg_ids c) then st.dec <- true
let test st c = eval st c + 2

(* a store into a var a watched condition reads: its soft flag follows
   (a constant: PCFGI SFLG; else LD, CMP, B, PCFGI, JMP, PCFGI), and a
   CLR of the held entries that read it *)
let sflag ?(x : expr option) st (d : expr) =
  List.iter
    (fun (p : expr) ->
      match p.e with
      | Reg (_, _, id) when List.mem id st.cn.flags ->
          op st (match x with Some { e = Const _; _ } -> 1 | _ -> 6);
          if Cond_net.restarted st.cn id <> [] then op st 1;
          (* r3-g: a long stable's P: its pulse in the CLR's cycle (EVT, CMP, B, CLR) *)
          op st (4 * List.length (Cond_net.restarted_fired st.cn id))
          (* /r3-g *)
      | _ -> ())
    (dest_parts d)


let add_port st (p : pin) = List.iter (fun (q : pin) -> if not (List.mem q.pin_id st.ports) then st.ports <- st.ports @ [ q.pin_id ]) (members p)
let () = add_port_ref := add_port


(* lx-clock: line ~de: a send's DE word for each port word (the lowering's de_item) *)
let de_on = ref false
(* /lx-clock *)

(* ---------------- Frames ---------------- *)

type frame = {
  line : line;
  frecv : bool; (* a receive *)
  mutable lsb : bool; (* lx-clock: mutable: a field ~order's own *)
  mutable oe : bool; (* this side drives the current items *)
  mutable pend : bool list; (* constant bits to send, wire order, last first *)
  mutable skip : int; (* bits to read and drop *)
  mutable fsoft : soft option;
  mutable chars : (int (* bits a char *) * bool (* parity *) * bool (* else *)) option;
  mutable have : int; (* data bits of the char being built *)
  mutable pieces : int;
  mutable crcs : int list; (* each CRC's ops for <= 8 bits *)
  mutable pars : int;
  nrzi : bool;
  ln : int; (* lanes *)
  mutable lost : bool;
  mutable bitwise : bool; (* r4-fuzz3 (F2): after a software hunt: reads a bit a read (port_in) *)
}

let lanes (l : line) = List.fold_left (fun m p -> max m (List.length (members p))) 1 (List.filter_map Fun.id [ l.tx; l.rx ])
(* r3-de: + 1, MSB first, the data shifted to the top of the byte (n <> 8, < 16) *)
(* lx-data: a sum accumulator's entry is -(its word's bits): per word an
   EXT / AND and at most 4 ALU ops (Add_carry under 16 bits) *)
let crc_feed st fr n =
  (* inside chars: fed per character (emit_char, get_char_bits), as the lowering's *)
  if fr.chars = None then (
  op st (sum (fun c -> if c < 0 then 5 * max 1 (n / -c) else 0) fr.crcs);
  let fr = { fr with crcs = List.filter (fun c -> c >= 0) fr.crcs } in
  op st ((List.length fr.crcs * if n <= 8 then 1 else 2) + (2 * fr.pars) + if fr.crcs <> [] && (not fr.lsb) && n <> 8 && n < 16 then 1 else 0))
(* /lx-data *)

let port_out st fr n =
  if fr.fsoft = None && fr.chars = None then (
    if fr.nrzi then op st 13;
    if fr.line.inverted then op st 1 (* lx-alpha: the XOR *);
    if !de_on && not fr.frecv then op st 1 (* lx-clock *);
    op st 1;
    event st Out (max 1 (n / fr.ln)))

(* r4-skip: a bitwise read of this many bits or more is a counted loop (barrel_lower's port_in) *)
let bit_loop_min = 8

let rec port_in st fr n =
  if fr.frecv && fr.bitwise && fr.ln = 1 then port_in_bitwise st fr n
  else port_in_word st fr n

(* r4-fuzz3 (F2): after a software hunt the lowering reads with the hunt's
   1-bit item, a bit a read (port_in's bitwise): no RX item of another
   size; 8 bits or more a loop (LDI the count and the word; a pass: IN,
   the shift in (2), DBNZ; then SHR on Lsb lines under 16 bits), else
   unrolled (IN and INS a bit, an LDI first) *)
and port_in_bitwise st fr n =
  if n >= bit_loop_min then (
    op st 2;
    if st.acc > 0 then event st Out 0;
    loop st (Some n) (fun () ->
        op st 1;
        event ~rx:true st In 1;
        op st 3;
        event st Out 0);
    if fr.lsb && n < 16 then op st 1)
  else
    for i = 0 to n - 1 do
      op st (if i = 0 then 2 else 1);
      event ~rx:true st In 1;
      op st 1
    done;
  if fr.nrzi then op st 7

and port_in_word st fr n =
  if (not fr.frecv) && not fr.oe then (
    op st (if !de_on then 3 else 2) (* lx-clock: + the DE word *);
    event st Out (max 1 (n / fr.ln)));
  (* a 1-bit read on our clock: its own item (compile/barrel_lower.ml's ours_co) *)
  if fr.frecv && n = 1 && (match fr.line.timing with Clocked _ -> true | _ -> false) then op st 1;
  op st 1;
  event ~rx:fr.frecv st In (max 1 (n / fr.ln));
  if fr.line.inverted then op st 1 (* lx-alpha: the XOR *);
  if fr.nrzi then op st 7

(* Constant bits: 16-bit words, LDI + OUT each; a block of 1..3 words
   repeated (6 words or more in all) is a loop: its words and count loaded
   first, then a pass's OUTs with its SUB and branch (as the lowering's). *)
let flush_pending st fr =
  let bits = List.rev fr.pend in
  fr.pend <- [];
  let rec take n l = if n = 0 then [] else match l with x :: r -> x :: take (n - 1) r | [] -> [] in
  let rec drop n l = if n = 0 then l else match l with _ :: r -> drop (n - 1) r | [] -> [] in
  let rec words acc l = if l = [] then List.rev acc else words (take 16 l :: acc) (drop 16 l) in
  let rec reps blk l = if List.length l >= List.length blk && take (List.length blk) l = blk then 1 + reps blk (drop (List.length blk) l) else 0 in
  let rec runs = function
    | [] -> []
    | l ->
        let m, k =
          List.fold_left
            (fun (bm, bk) m ->
              let blk = take m l in
              if List.length blk < m then (bm, bk)
              else
                let k = reps blk l in
                if k >= 2 && k * m >= 6 && k * m > bm * bk then (m, k) else (bm, bk))
            (1, 1) [ 1; 2; 3 ]
        in
        (take m l, k) :: runs (drop (m * k) l)
  in
  List.iter
    (fun (blk, k) ->
      if k >= 2 && fr.fsoft = None && fr.chars = None then (
        op st (List.length blk + 1);
        if st.acc > 0 then event st Out 0;
        loop st (Some k) (fun () ->
            st.acc <- 2;
            List.iter (fun w -> port_out st fr (List.length w)) blk);
        st.words <- st.words + 2)
      else
        for _ = 1 to k do
          List.iter (fun w -> op st 1; port_out st fr (List.length w)) blk
        done)
    (runs (words [] bits))

(* a constant's bits in wire order *)
let wire_bits fr (c : expr) =
  match c.e with
  | Const b ->
      let msb = List.init (String.length b) (fun i -> b.[i] = '1') in
      if fr.lsb then List.rev msb else msb
  | _ -> List.init c.width (fun _ -> false)

(* lx-alpha: chars ~data: the data bits a character of the Chars region
   being costed (set around it; 8 outside) *)
let char_data = ref 8

(* a construct the lowering refuses: a problem of the process *)
let lx_issue st m = let m = st.name ^ ": " ^ m in if not (List.mem m st.issues) then st.issues <- st.issues @ [ m ]
(* /lx-alpha *)

let rec soft_bits st fr (s : soft) n =
  op st 1;
  (* the work before the call (the call included): its own event, as the
     lowering's Ev_ops; then the subroutine's bits; RET *)
  if st.cur <> None && st.acc > 0 then event st Work 0;
  loop st (Some n) (fun () ->
      st.acc <- s.s_bit;
      event ~rx:(fr.frecv && s.s_rx) st s.s_kind 1);
  st.acc <- st.acc + 1

and put_word st fr n =
  if n > 0 then
    match fr.chars with
    | Some _ -> put_char_bits st fr n
    | None -> (
        match fr.fsoft with
        | Some s ->
            if n > 15 then (
              op st 1;
              put_word st fr 8;
              op st 1;
              put_word st fr (n - 8))
            else (
              op st 2;
              soft_bits st fr s n)
        | None -> port_out st fr n)

and put_char_bits st fr n =
  let d = !char_data (* lx-alpha *) in
  let take = min n (d - fr.have) in
  if fr.have = 0 && n = d then (
    fr.pieces <- 0;
    emit_char st fr)
  else (
    op st 1;
    fr.have <- fr.have + take;
    fr.pieces <- fr.pieces + 1;
    if fr.have = d then emit_char st fr;
    if take < n then (
      op st 1;
      put_char_bits st fr (n - take)))

and emit_char st fr =
  match fr.chars with
  | None -> ()
  | Some (nbits, parity, _) ->
      if fr.pieces > 0 then op st (1 + (2 * fr.pieces));
      fr.have <- 0;
      fr.pieces <- 0;
      let save = fr.chars in
      fr.chars <- None;
      crc_feed st fr !char_data (* lx-alpha *);
      fr.chars <- save;
      op st (3 + (if parity then 4 else 0) + if fr.line.inverted then 1 else 0 (* lx-alpha *));
      (* r4-fuzzfix (D4, D7): MSB first the BREV; NRZI the character's coding *)
      if not fr.lsb then op st 1;
      if fr.nrzi then op st 13;
      event st Out nbits

let get_char_bits st fr n =
  match fr.chars with
  | None -> ()
  | Some (nbits, parity, el) ->
      op st 1;
      let d = !char_data (* lx-alpha *) in
      if d <> 8 && n mod d <> 0 then lx_issue st (Printf.sprintf "chars ~data:%d: a read of %d bits is not whole characters (the lowering reads whole characters)" d n);
      for _ = 1 to (n + d - 1) / d do
        op st 2;
        event ~rx:fr.frecv st In nbits;
        op st (1 + (if el then 1 else 0) + (if parity then 7 else 0) + if fr.line.inverted then 1 else 0 (* lx-alpha *));
        op st 1;
        (if not fr.lsb then op st 1);
        if fr.nrzi then op st 7 (* r4-fuzzfix (D4, D7) *);
        let save = fr.chars in
        fr.chars <- None;
        crc_feed st fr d;
        fr.chars <- save;
        op st 2
      done

let get_word st fr n =
  match fr.chars with
  | Some _ -> get_char_bits st fr n
  | None -> (
      match fr.fsoft with
      | Some s ->
          op st 1;
          soft_bits st fr s n;
          op st 1
      | None -> port_in st fr n)

let rec skip_in st fr n =
  if n > 0 then (
    let k = min 16 n in
    (if fr.fsoft = None && fr.chars = None then port_in st fr k else get_word st fr k);
    skip_in st fr (n - k))

let flush_skip st fr =
  let n = fr.skip in
  fr.skip <- 0;
  skip_in st fr n

let const_bits (c : expr) = match c.e with Const b -> String.length b | _ -> c.width
let const_int (x : expr) = match x.e with Const b when String.length b < 62 -> Some (int_of_string ("0b" ^ b)) | _ -> None

(* Packed byte channels. A channel of at most 8 bits whose code moves
   pairs holds two values a ring word (compile/barrel_image.ml; the host
   pushes and pops it so), and its streams move two words a pass. The
   packing is the channel's, so it is right only if every word the program
   moves through the channel goes in pairs: each stream over it a known
   even count of words, and no push or pop step of it. A stream of one
   word (the default), or of an odd or a run-time count, would take or
   leave half a ring word: then none of the channel's streams pairs. A
   stream until a condition (and no count) does not pair either: the
   condition may come after an odd number of words, and only the word in
   progress is dropped (a pair pass would drop a whole word before it);
   but for one that is the first read after a 16-bit pattern hunt (the
   port's hunt word is the pattern's width: eth10's SFD), where an odd
   last byte is lost (an open item).
   The channels (ids) that may not pair: *)
let unpaired_channels (p : process) =
  let bad = Hashtbl.create 8 in
  let no (c : channel) = Hashtbl.replace bad c.chan_id () in
  (* the streams first after a hunt as wide as a pair *)
  let hunted = ref [] in
  let rec first_stream = function
    | (Crc { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: _ -> first_stream over
    | (Stream { ch; _ } as s) :: _ when ch.chan_width = 8 -> Some s
    | _ -> None
  in
  let rec scan n =
    (match n with
    | Receive (_, Some h, f) when h.pattern.width = 16 -> Option.iter (fun s -> hunted := s :: !hunted) (first_stream f)
    | _ -> ());
    List.iter (List.iter scan) (match n with
      | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
      | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
      | Stream { else_ = Some l; _ } -> [ l ]
      | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
      | Monitored { over; else_ } -> [ over; else_ ]
      | Arbitration { over; _ } -> [ over ]
      | Branch (_, a, b) -> [ a; b ]
      | Send (_, f) | Receive (_, None, f) -> [ f ]
      | Machine { states; _ } -> List.map snd states
      | _ -> [])
  in
  List.iter (fun (t : transaction) -> List.iter scan t.body) p.transactions;
  let arms = function
    | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
    | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
    | Stream { else_ = Some l; _ } -> [ l ]
    | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
    | Monitored { over; else_ } -> [ over; else_ ]
    | Arbitration { over; _ } -> [ over ]
    | Branch (_, a, b) -> [ a; b ]
    | Send (_, f) | Receive (_, None, f) -> [ f ]
    | Machine { states; _ } -> List.map snd states
    | _ -> []
  in
  let rec walk n =
    (match n with
    | Stream { ch; words; into; until; _ } as s ->
        let even = match Option.bind words const_int with Some k -> k mod 2 = 0 | None -> words = None && until <> None && List.memq s !hunted in
        if not even then (no ch; Option.iter no into)
    | Pop (ch, _) | Push (ch, _) -> no ch
    | _ -> ());
    List.iter (List.iter walk) (arms n)
  in
  List.iter (fun (t : transaction) -> List.iter walk t.body) p.transactions;
  Hashtbl.fold (fun k () acc -> k :: acc) bad []

(* a stream over [ch] (pushing a lost frame [into]) moves pairs *)
let pairable unpaired (ch : channel) (into : channel option) =
  (* bytes only: the host packs two values a word by byte (Bhost) *)
  ch.chan_width = 8 && (not (List.mem ch.chan_id unpaired)) && match into with Some c -> not (List.mem c.chan_id unpaired) | None -> true

(* a checked region's end (monitored, arbitration): its last word read
   back (keep) and an IN that waits for its last read, before the OFF *)
let drain_checked st =
  op st 1;
  event st In 1

let put_const st fr (c : expr) =
  let n = const_bits c in
  (* r4-fuzzfix (D6): inside a crc or parity each word is fed (LDI, the feed) *)
  let fed = (fr.crcs <> [] || fr.pars > 0) && fr.chars = None in
  match (fr.fsoft, fr.chars) with
  | None, None when not fed -> fr.pend <- List.rev_append (wire_bits fr c) fr.pend
  | _ ->
      if fed then flush_pending st fr;
      let wmax = if fr.fsoft = None && fr.chars = None then 16 else 15 in
      let rec go n =
        if n > 0 then (
          let k = min wmax n in
          if fed then (op st 1; crc_feed st fr k);
          put_word st fr k;
          go (n - k))
      in
      go n

(* the soft subroutines (stuffing, pulses): the worst bit's path, the flush, the code *)
let soft_tx st fr ~after ~value =
  let comp = value = None in
  (* a copy per stuffed region (the lowering's copies differ in their registers) *)
  let key = Printf.sprintf "tx %s a%d c%b n%b #%d" st.name after comp fr.nrzi (List.length st.softs) in
  let s = { s_key = key; s_bit = (if comp then 8 else 7); s_flush = (if fr.nrzi then 13 else 0) + 3; s_kind = Soft; s_size = (40 + if fr.nrzi then 13 + 25 (* r4-fuzz3: the partial flush *) else 0); s_rx = false } in
  (match st.cur with Some x -> x.flush <- s.s_flush | None -> ());
  if not (List.exists (fun t -> t.s_key = key) st.softs) then (st.softs <- s :: st.softs; st.words <- st.words + s.s_size);
  ignore after;
  s

let soft_rx st fr ~after ~value =
  let comp = value = None in
  let key = Printf.sprintf "rx %s a%d c%b n%b #%d" st.name after comp fr.nrzi (List.length st.softs) in
  let nr = if fr.nrzi then 3 else 0 in
  let s = { s_key = key; s_bit = 1 + nr + (if comp then 10 else 6); s_flush = 0; s_kind = In; s_size = 40 + nr; s_rx = true } in
  if not (List.exists (fun t -> t.s_key = key) st.softs) then (st.softs <- s :: st.softs; st.words <- st.words + s.s_size);
  ignore after;
  s

let soft_pulses ?(rx = false) st key ~bit ~size =
  let s = { s_key = key; s_bit = bit; s_flush = 0; s_kind = Drv; s_size = size; s_rx = rx } in
  if not (List.exists (fun t -> t.s_key = key) st.softs) then (st.softs <- s :: st.softs; st.words <- st.words + s.s_size);
  s

let steps_ref : (st -> node list -> unit) ref = ref (fun _ _ -> ())

(* an out-of-line handler: abort the port, run its steps (no trace) *)
(* r4-fuzz3 (F3): a receive's stream of a constant count over 2 passes
   runs its last pass after the loop (the lowering's stream), so the next
   read's RX item of another size can go before that pass's IN (rx_item):
   tport repeats a rep word whose last read has passed, so an item queued
   after it lands a word late *)
let stream_peel ~recv ~until iters = recv && (not until) && match iters with Some n -> n > 2 | None -> false

(* r4-fuzz3 (F2): a software hunt's compare is one BEQI when the pattern
   (wire order, the newest bit at bit 0) fits its 8-bit immediate (the
   lowering's hunt; the cost model's pass) *)
let shunt_bi wire = wire >= 0 && wire <= 255

(* r4-fuzz3 (F2): a software hunt's register before the first bit: w - 1
   copies of the complement of the pattern's first (oldest) bit, so a
   window with a bit from before the hunt differs in its first bit (the
   interpreter compares from the w-th bit read) *)
let shunt_init ~w wire = if w <= 1 || (wire lsr (w - 1)) land 1 = 1 then 0 else (1 lsl (w - 1)) - 1

let rev_bits w v = List.fold_left (fun a i -> if v land (1 lsl i) <> 0 then a lor (1 lsl (w - 1 - i)) else a) 0 (List.init w Fun.id)

(* r4-fuzzfix: an ~else_ block is not a timing cut: a junction goes on
   in it from the transfer the ~else_ leaves (as the lowering's else_label) *)
let handler st steps =
  st.words <- st.words + 1;
  let ons = st.ons in
  let from = st.cur and js = st.jstates in
  st.pending <-
    st.pending
    @ [ (fun () ->
          let acc = st.acc and cur = st.cur and o = st.ons and ll = st.last and js0 = st.jstates in
          if from <> None then st.jstates <- js (* r4-fuzzfix: its gotos go to the machine's states, as the lowering's *);
          st.cur <- None;
          st.ons <- ons;
          (* after the cut, no transfer goes on (as the lowering's) *)
          st.last <- None;
          (match from with Some x -> st.pend <- [ (Jx x, []) ] | None -> ()) (* r4-fuzzfix *);
          st.words <- st.words + 1;
          !steps_ref st steps;
          st.acc <- acc;
          st.cur <- cur;
          st.ons <- o;
          st.jstates <- js0;
          st.last <- ll) ]

(* A run of 4 or more branches on consecutive bits of one word with the
   same arms is one loop over a shifted copy (as the lowering's). *)
(* lx-data: items of a by_receiver that holds only reserved bits *)
let lx_rsv_only = ref false
(* /lx-data *)

let rec items st fr ~sending l =
  let bit_of = function Branch ({ e = Select (v, h, l); _ }, a, b) when h = l -> Some (v, h, a, b) | _ -> None in
  let same x y = try x = y with Invalid_argument _ -> false in
  let rec go = function
    | [] -> ()
    | n :: rest as l -> (
        match bit_of n with
        | Some (v, j0, a, b) ->
            let rec run k step = function
              | m :: r -> (
                  match bit_of m with
                  | Some (v', j, a', b') when same v v' && j = j0 + (k * step) && j / 16 = j0 / 16 && same a a' && same b b' -> run (k + 1) step r
                  | _ -> k)
              | [] -> k
            in
            let len = max (run 1 1 rest) (run 1 (-1) rest) in
            if len >= 4 then (
              flush_pending st fr;
              flush_skip st fr;
              op st (eval st v + 3);
              if st.acc > 0 then event st Out 0;
              loop st (Some len) (fun () ->
                  st.acc <- 3;
                  op st 2;
                  decides st v;
                  let pend = fr.pend in
                  fork st
                    (fun () -> items st fr ~sending a; flush_pending st fr; flush_skip st fr; op st 1)
                    (fun () -> fr.pend <- pend; items st fr ~sending b; flush_pending st fr; flush_skip st fr));
              op st 3;
              go (List.filteri (fun i _ -> i >= len) l))
            else (
              item st fr ~sending n;
              go rest)
        | None ->
            item st fr ~sending n;
            go rest)
  in
  go l

and item st fr ~sending (n : node) =
  match n with
  (* lx-clock: field ~order: its own order, its own words (the lowering's) *)
  | Field ({ order = Some o; _ } as f) when (o = Lsb_first) <> fr.lsb ->
      if fr.fsoft <> None || fr.chars <> None || fr.ln > 1 then lx_issue st "field ~order inside stuffed or chars, or on lanes: not on the barrel (their bit builders keep the line's order)";
      flush_pending st fr;
      let save = fr.lsb in
      fr.lsb <- o = Lsb_first;
      Fun.protect ~finally:(fun () -> fr.lsb <- save) (fun () ->
          item st fr ~sending (Field { f with order = None });
          flush_pending st fr)
  (* /lx-clock *)
  | Field { x; bits; into; order = _ } ->
      if sending then (
        flush_skip st fr;
        let nw = chunks x.width in
        let whole = match x.e with Reg _ -> 0 | Const _ -> 0 | _ -> eval st x in
        op st whole;
        (match bits with
        | None when (match x.e with Const _ -> true | _ -> false) && fr.fsoft = None && fr.chars = None && fr.crcs = [] && fr.pars = 0 ->
            fr.pend <- List.rev_append (wire_bits fr x) fr.pend
        | None ->
            for k = 0 to nw - 1 do
              let n = min 16 (x.width - (16 * k)) in
              match x.e with
              | _ ->
                  flush_pending st fr;
                  (match x.e with Reg _ -> op st 1 | _ -> ());
                  crc_feed st fr n;
                  put_word st fr n
            done
        | Some nb ->
            flush_pending st fr;
            if into <> None && fr.line.inverted then lx_issue st "a read-back (~into) of a run-time count on a line ~inverted" (* lx-alpha *);
            for k = 0 to nw - 1 do
              let n = min 16 (x.width - (16 * k)) in
              op st (eval st nb + (if k > 0 then 3 else 0) + 2);
              (match x.e with Reg _ -> op st 1 | _ -> ());
              op st 1;
              (match (fr.chars, fr.fsoft) with
              | Some _, _ ->
                  for _ = 1 to n / 8 do
                    op st 2;
                    fork st (fun () -> put_char_bits st fr 8) (fun () -> ())
                  done
              | None, Some s ->
                  op st 7;
                  soft_bits st fr s n
              | None, None ->
                  crc_feed st fr n;
                  op st 1;
                  if not fr.lsb then op st 4 (* r4-fuzzfix D5: MOV, down by n - c *);
                  if fr.nrzi then op st 16 (* r4-fuzzfix D9: the coding, its level at c *);
                  event st Out n)
            done);
        match into with
        | Some d ->
            got st d;
            for k = 0 to nw - 1 do
              port_in st fr (min 16 (x.width - (16 * k)));
              op st 1
            done
        | None -> ())
      else (
        flush_pending st fr;
        flush_skip st fr;
        (* r4-fuzz3 (F2): a constant ~bits below the width (rx_bits_cover) *)
        let cnt = match bits with Some nb -> (match const_int nb with Some c when c < x.width -> Some c | _ -> None) | None -> None in
        List.iter
          (fun ((p : expr), lo) ->
            for k = 0 to chunks p.width - 1 do
              let nb = min 16 (p.width - (16 * k)) in
              let m, sh = match cnt with Some c -> rx_bits_cover ~lsb:fr.lsb ~width:x.width ~count:c ~lo:(lo + (16 * k)) ~n:nb | None -> (nb, 0) in
              if m = 0 then op st 2 (* the word 0: LDI, ST *)
              else (
                get_word st fr m;
                crc_feed st fr m;
                op st (1 + if sh > 0 then 1 else 0) (* SHL by sh *))
            done;
            got st p;
            sflag st p)
          (rx_parts_lo (dest_parts x)))
  | Expect (c, else_) ->
      if sending then put_const st fr c
      else (
        flush_pending st fr;
        flush_skip st fr;
        handler st else_;
        let n = const_bits c in
        for k = 0 to chunks n - 1 do
          let nb = min 16 (n - (16 * k)) in
          get_word st fr nb;
          crc_feed st fr nb;
          op st 2
        done)
  | Reserved c ->
      if sending then put_const st fr c
      (* lx-data: in our send, receiver-driven bits nothing reads: released items (as a skip) *)
      else if !lx_rsv_only && (not fr.frecv) && (not fr.oe) && fr.crcs = [] && fr.pars = 0 && fr.fsoft = None && fr.chars = None && fr.ln = 1 then (
        flush_pending st fr;
        flush_skip st fr;
        let rec go n =
          if n > 0 then (
            let k = min 16 n in
            op st 2;
            event st Out k;
            go (n - k))
        in
        go c.width)
      (* /lx-data *)
      else if fr.crcs = [] && fr.pars = 0 && fr.fsoft = None && fr.chars = None then fr.skip <- fr.skip + c.width
      else (
        flush_skip st fr;
        let rec go n =
          if n > 0 then (
            let k = min 16 n in
            get_word st fr k;
            crc_feed st fr k;
            go (n - k))
        in
        go c.width)
  | Skip x -> (
      flush_pending st fr;
      match const_int x with
      | Some n ->
          if sending then (
            let oe = fr.oe in
            fr.oe <- false;
            (match skip_chunks fr.line n with
            | Some ks -> List.iter (fun k -> op st 2; event st Out k) ks
            | None -> lx_issue st "a skip in a send on a Manchester line with a run-time bit time");
            fr.oe <- oe)
          else fr.skip <- fr.skip + n
      | None ->
          op st (eval st x + 1);
          loop st None (fun () ->
              op st 3;
              event ~rx:fr.frecv st (if sending then Out else In) 1;
              op st 2))
  | Stream _ -> stream st fr ~sending n
  | Crc { width; over; ok; xor_out; _ } ->
      flush_pending st fr;
      flush_skip st fr;
      if width = 1 then (
        op st 1;
        fr.pars <- fr.pars + 1;
        items st fr ~sending over;
        fr.pars <- fr.pars - 1;
        flush_pending st fr;
        if xor_out land 1 = 1 then op st 1;
        if sending then put_word st fr 1
        else (
          get_word st fr 1;
          op st 3))
      else
        let wide = width > 16 in
        let regs = if wide then 2 else 1 in
        op st regs;
        fr.crcs <- 1 :: fr.crcs;
        let counted = List.exists (function Stream { count = Some _; _ } -> true | _ -> false) over in
        items st fr ~sending over;
        fr.crcs <- List.tl fr.crcs;
        flush_pending st fr;
        (* r3-de: MSB first, the MSB-aligned state comes down *)
        if (not fr.lsb) && width <> 16 && width <> 32 then op st (if wide then 4 else 1);
        let wbits k = if wide then if k = 0 then width - 16 else 16 else width in
        if sending then
          for k = 0 to regs - 1 do
            op st 2;
            put_word st fr (wbits k)
          done
        else if counted then (if ok <> None then op st (regs + 3))
        else (
          for k = 0 to regs - 1 do
            get_word st fr (wbits k);
            op st 3
          done;
          if ok <> None then op st 2);
        if not sending then Option.iter (got st) ok
  (* lx-alpha *)
  | (Stuffed _ | Monitored _ | Arbitration _) when fr.line.inverted ->
      lx_issue st "stuffed, monitored or arbitration items on a line ~inverted (the port has no invert bit: docs/studies/lang-ext.md, ask 9)"
  (* /lx-alpha *)
  | Stuffed { after; value; over; else_ } ->
      flush_pending st fr;
      flush_skip st fr;
      let value = match value with Some { e = Const b; _ } -> Some (b = "1") | Some _ -> Some true | None -> None in
      let tx = sending && fr.oe in
      let s = if tx then soft_tx st fr ~after ~value else soft_rx st fr ~after ~value in
      op st ((if tx then 1 else 0) + 1 + if value = None then 1 else 0);
      let outer = fr.fsoft in
      fr.fsoft <- Some s;
      items st fr ~sending over;
      if tx then (
        (* the bits below the sentinel: a count loop, then OUT; NRZI codes
           them (r4-fuzz2: 15 ops). r4-fuzz3: with NRZI a subroutine (the
           lowering's nrzi_partial_sub): CALL here, the same 23 ops on the
           path, then soft_init and RET; its words once per soft subroutine *)
        if fr.nrzi then (
          op st 1;
          st.acc <- st.acc + 8 + 15;
          event st Out 1;
          st.acc <- st.acc + 2)
        else (
          op st 8;
          event st Out 1;
          op st 1))
      else (match else_ with Some steps -> handler st steps; op st 1 | None -> ());
      fr.fsoft <- outer
  | Chars { parity; stop; ok; over; else_; data } ->
      flush_pending st fr;
      flush_skip st fr;
      if ok <> None && not sending then op st 1;
      let el = match else_ with Some steps when not sending -> handler st steps; true | _ -> false in
      let outer = fr.chars in
      (* lx-alpha: ~data bits a character *)
      if data < 5 || data > 9 then lx_issue st (Printf.sprintf "chars ~data:%d (5 to 9 lowered)" data);
      fr.chars <- Some (1 + data + (if parity <> None then 1 else 0) + stop, parity <> None, el);
      let outer_data = !char_data in
      char_data := data;
      Fun.protect ~finally:(fun () -> char_data := outer_data) (fun () -> items st fr ~sending over);
      (* /lx-alpha *)
      fr.chars <- outer;
      if ok <> None && not sending then (op st 1; Option.iter (got st) ok)
  | By_receiver l when (match fr.line.timing with Pulses _ -> true | _ -> false) ->
      (* r3-b2: our answer in a receive sends our symbols (the compiler's
         soft_pulses_answer: SHR, BNC, per segment LDI and OUT, a WAIT
         before the first, JMP, a wait for idle, BNE), after a PABORT of
         the RX item and before its re-arm *)
      let zl, ol = match fr.line.timing with Pulses { zero; one; _ } -> (List.length zero, List.length one) | _ -> (1, 1) in
      let s =
        if fr.frecv then soft_pulses st (Printf.sprintf "pans %s" st.name) ~bit:(6 + (2 * max zl ol)) ~size:(8 + (2 * (zl + ol)))
        else soft_pulses st (Printf.sprintf "prd %s" st.name) ~bit:9 ~size:11
      in
      let outer = fr.fsoft in
      fr.fsoft <- Some s;
      let oe = fr.oe in
      if fr.frecv then (op st 2; fr.oe <- true);
      items st fr ~sending:fr.frecv l;
      fr.oe <- oe;
      (* /r3-b2 *)
      fr.fsoft <- outer
  | By_receiver l ->
      flush_pending st fr;
      flush_skip st fr;
      let oe = fr.oe in
      if fr.frecv then (
        (* lx-data: the compiler's PABORT of the repeating RX item (timed lines) *)
        let lx_ack =
          fr.fsoft = None && fr.chars = None && fr.crcs = [] && fr.pars = 0 && fr.ln = 1
          && List.for_all (function Reserved c -> c.width <= 16 && (match c.e with Const _ -> true | _ -> false) | _ -> false) l
          && (match fr.line.timing with Period _ -> true | _ -> false)
        in
        fr.oe <- true;
        if lx_ack then (
          (* PABORT, LDI, OUT, DRV (the held level) *)
          flush_pending st fr;
          List.iter
            (function
              | Reserved c ->
                  op st 3;
                  event st Out c.width;
                  op st 1
              | _ -> ())
            l)
        else items st fr ~sending:true l
        (* /lx-data *))
      else (
        fr.oe <- false;
        (* lx-data *)
        lx_rsv_only := List.for_all (function Reserved _ -> true | _ -> false) l;
        Fun.protect ~finally:(fun () -> lx_rsv_only := false) (fun () ->
        (* /lx-data *)
        items st fr ~sending:false l));
      flush_pending st fr;
      fr.oe <- oe
  | (Monitored { over; _ } | Arbitration { over; _ }) when sending && fr.oe && (match fr.line.timing with Pulses _ -> true | _ -> false) ->
      (match n with Monitored { else_; _ } -> handler st else_ | _ -> handler st [ Fail 0 ]);
      (match n with Arbitration _ -> op st 1 | _ -> ());
      let outer = fr.fsoft in
      (match outer with
      | Some s -> fr.fsoft <- Some (soft_pulses st (s.s_key ^ " checked") ~bit:(s.s_bit + 4) ~size:(s.s_size + 8))
      | None -> ());
      items st fr ~sending over;
      fr.fsoft <- outer
  | Monitored { over; else_ } ->
      flush_pending st fr;
      if sending && fr.oe then (
        handler st else_;
        st.ons <- st.ons + 1;
        st.max_ons <- max st.max_ons st.ons;
        op st 1;
        items st fr ~sending over;
        flush_pending st fr;
        drain_checked st;
        op st 1;
        st.ons <- st.ons - 1)
      else items st fr ~sending over
  | Arbitration { over; _ } ->
      flush_pending st fr;
      if sending && fr.oe then (
        op st 2;
        fr.lost <- true;
        st.ons <- st.ons + 1;
        st.max_ons <- max st.max_ons st.ons;
        items st fr ~sending over;
        flush_pending st fr;
        drain_checked st;
        op st 2;
        st.ons <- st.ons - 1)
      else (
        op st 1;
        items st fr ~sending over)
  | Branch (c, a, b) ->
      flush_pending st fr;
      flush_skip st fr;
      op st (test st c);
      decides st c;
      let pend = fr.pend in
      fork st
        (fun () ->
          items st fr ~sending a;
          flush_pending st fr;
          flush_skip st fr;
          op st 1)
        (fun () ->
          fr.pend <- pend;
          items st fr ~sending b;
          flush_pending st fr;
          flush_skip st fr)
  (* lx-alpha: a sym sent (lx_symbols: one symbol, on a pulses line): LDI
     and OUT seg a segment, one pulse-bit event of its length in shortest
     data symbols (as the lowering's) *)
  | Sym { syms = sym0 :: _ as syms; into; _ } when sending && fr.oe -> (
      flush_pending st fr;
      match fr.line.timing with
      | Pulses { zero; one; _ } ->
          let len l = sum (fun (_, t) -> Option.value (tmin t) ~default:0) l in
          let syms = match into with Some _ -> syms | None -> [ sym0 ] in
          let k = List.length syms in
          (* the value, BNEI a candidate before the last, JMP out of an arm *)
          (match into with Some v when k > 1 -> op st (eval st v + (k - 1) + 1) | _ -> ());
          let maxl = List.fold_left (fun m s -> max m (List.length s)) 0 syms in
          op st (2 * maxl);
          (* the other arms' code: words, not on the path *)
          if k > 1 then st.words <- st.words + (k - 2) + (2 * (sum List.length syms - maxl));
          event st Drv (List.fold_left (fun m s -> min m (max 1 (len s / max 1 (min (len zero) (len one))))) max_int syms)
      | _ -> ())
  (* /lx-alpha *)
  (* lx-clock: park (compile/barrel_lower.ml's): a period send's bit as a
     driven and a released segment, both 16 cycles or more; LDI of the two
     counts, two OUTs a bit, the pair one 1-bit word *)
  | Park c ->
      let ok =
        match (fr.line.timing, st.cur) with
        | Period { resync = None; bit = Cycles _; sample = None | Some (Cycles _); _ }, Some x ->
            sending && fr.oe && fr.fsoft = None && fr.chars = None && fr.crcs = [] && fr.pars = 0 && fr.ln = 1 && fr.line.coding = Nrz && (not !de_on)
            && (match x.p with Some p -> x.sample >= 16 && p - x.sample >= 16 | None -> false)
        | _ -> false
      in
      if not ok then
        lx_issue st "park: on the barrel only in a period line's send (no reads, codes, stuffing, chars, CRC, ~de), the read point and the rest of the bit 16 cycles or more; on our clock a segment does not clock, on their clock the release at the sample edge needs an item that starts at E_read (hardware)";
      flush_pending st fr;
      flush_skip st fr;
      op st 2;
      for _ = 1 to const_bits c do
        op st 2;
        event st Out 1
      done
  (* /lx-clock *)
  (* lx-data: an accumulator's state into a register for the feed (LD or
     MOV a word; MSB first, shifted to the top: 1, a pair 4) and back
     after it (as much again) *)
  | Feed { acc; over } ->
      flush_pending st fr;
      flush_skip st fr;
      (match acc.akind with
      | Crc_acc { width; _ } ->
          op st (if width > 16 then 6 else 2);
          fr.crcs <- 1 :: fr.crcs;
          items st fr ~sending over;
          fr.crcs <- List.tl fr.crcs
      | Sum_acc { unit; _ } ->
          op st 1;
          fr.crcs <- -unit :: fr.crcs;
          items st fr ~sending over;
          fr.crcs <- List.tl fr.crcs);
      flush_pending st fr;
      op st (match acc.akind with Crc_acc { width; _ } when width > 16 -> 6 | _ -> 2)
  (* the value a word (a CRC's high word first): LD, XOR, BREV, then sent
     (fed to the other accumulators); read: IN, fed, BREV, LD, XOR, CMP;
     then ok (SET, ST) or else_ (B) *)
  | Acc_check { acc; ok; else_ } ->
      flush_pending st fr;
      flush_skip st fr;
      let width = match acc.akind with Crc_acc { width; _ } | Sum_acc { width; _ } -> width in
      let wbits k = if width > 16 then if k = 0 then width - 16 else 16 else width in
      for k = 0 to chunks width - 1 do
        if sending then (
          op st 3;
          crc_feed st fr (wbits k);
          put_word st fr (wbits k))
        else (
          get_word st fr (wbits k);
          crc_feed st fr (wbits k);
          op st 4)
      done;
      if not sending then (
        if ok <> None then op st 2;
        (match else_ with Some steps -> handler st steps; op st 1 | None -> ());
        Option.iter (fun o -> got st o; sflag st o) ok)
  (* /lx-data *)
  | _ -> ()

and stream st fr ~sending (s : node) =
  match s with
  | Stream { ch; words; until; count; into; else_; keep = _ (* lx-data: stream ~keep *) } ->
      flush_pending st fr;
      flush_skip st fr;
      let w = ch.chan_width in
      let pair = pairable st.unpaired ch into && fr.fsoft = None && fr.chars = None in
      let el = match else_ with Some steps -> handler st steps; true | None -> false in
      let iters, cnt =
        match words with
        | None when until = None -> (Some 1, false)
        | Some x when const_int x <> None -> (const_int x, false)
        | Some x -> op st (eval st x); (None, true)
        | None -> (None, false)
      in
      if count <> None then op st 1;
      Option.iter (watch st) until;
      (* pairs: a known even count (unpaired_channels) *)
      let unit_bits = if pair then 2 * w else w in
      let iters = match iters with Some n when pair -> Some (n / 2) | i -> i in
      let one_pass () =
        if sending && fr.oe then (
          op st (1 + if el then 1 else 0);
          (* a word over 16 bits: its rest only if its first entry was
             there (the lowering's LDI 0s and B P, without ~else_: TV bug D) *)
          if unit_bits > 16 && not el then op st (chunks w);
          crc_feed st fr (min 16 unit_bits);
          put_word st fr (min 16 unit_bits);
          if unit_bits > 16 then
            for _ = 1 to chunks w - 1 do
              op st 1;
              put_word st fr 16
            done)
        else (
          get_word st fr (min 16 unit_bits);
          if until <> None then op st 1;
          crc_feed st fr (min 16 unit_bits);
          op st (1 + (if el then 1 else 0) + if count <> None then 1 else 0))
      in
      (match (iters, cnt) with
      | Some 1, false -> one_pass ()
      | Some n, false when n <= 2 -> for _ = 1 to n do one_pass () done
      | _ ->
          let peel = (not cnt) && stream_peel ~recv:(not sending) ~until:(until <> None) iters in
          (* r4-fuzz3: a constant count: LDI, no zero test *)
          op st (if cnt then 1 else match iters with Some n when n > 0 -> 1 | Some _ -> 2 | None -> 0);
          loop st (if peel then Option.map (fun n -> n - 1) iters else iters) (fun () ->
              one_pass ();
              op st (if cnt || iters <> None then 2 else 1));
          if peel then one_pass ());
      if count <> None then op st 1
  | _ -> ()

(* ---------------- Transfers and steps ---------------- *)

let first_diff zero one =
  let len l = sum (fun (_, t) -> Option.value (tmin t) ~default:1) l in
  let at l t =
    let rec go acc = function [] -> None | (lv, d) :: r -> let d = Option.value (tmin d) ~default:1 in if t < acc + d then Some lv else go (acc + d) r in
    go 0 l
  in
  let n = min (len zero) (len one) in
  let rec find t = if t >= n then n / 2 else if at zero t <> at one t then t else find (t + 1) in
  find 0

(* the line's port phases at its tick ([phase_cycles]: a constant phase
   over 4095 cycles counts 16 or 256 at a time, rounded), as the compiler
   sets them; run-time lengths stay in cycles *)
let line_mode (l : line) =
  match l.timing with
  | Period { bit; sample; _ } ->
      let p = tmin bit in
      let s = match sample with Some s -> Option.value (tmin s) ~default:0 | None -> ( match p with Some p -> Ir.read_point l.coding p | None -> 0) in
      let const = (match bit with Cycles _ -> true | _ -> false) && match sample with Some (Cycles_of _) -> false | _ -> true in
      (match p with
      | Some p when const ->
          let a = max 1 s and b = max 1 (p - s) in
          let ph = phase_cycles [ a; b ] in
          (Tperiod, Some (ph a + ph b), ph a, [])
      | _ -> (Tperiod, p, s, []))
  | Clocked { t_low; t_high; _ } -> (
      match (tmin t_low, tmin t_high) with Some a, Some b -> (Tours, Some (a + b), a, []) | _ -> (Tours, None, 0, []))
  | Clocked_by { min_period; _ } -> (Ttheirs, tmin min_period, Option.value (tmin min_period) ~default:0 / 2, [])
  | Pulses { zero; one; read } ->
      let len l = List.fold_left (fun a (_, t) -> match (a, tmin t) with Some a, Some d -> Some (a + d) | _ -> None) (Some 0) l in
      let p = match (len zero, len one) with Some a, Some b -> Some (min a b) | _ -> None in
      let r = match read with Some r -> Option.value (tmin r) ~default:0 | None -> first_diff zero one in
      let seg i l = match List.nth_opt l i with Some (_, t) -> tmin t | None -> None in
      let n = max (List.length zero) (List.length one) in
      let segs = List.init n (fun i -> match (seg i zero, seg i one) with Some a, Some b -> min a b | Some a, None | None, Some a -> a | None, None -> 1) in
      let ph = phase_cycles (r :: List.filter_map (fun (_, t) -> tmin t) (zero @ one)) in
      (Tpulses, Option.map (fun p -> max p 1) p, ph r, List.map ph segs)
  | Symbols _ -> lx_refuse "Timing.pulses symbols"

let same_line (a : line) (b : line) =
  let wires = Option.map (fun p -> List.map (fun (q : pin) -> q.pin_id) (members p)) in
  wires a.tx = wires b.tx && wires a.rx = wires b.rx && a.timing = b.timing && a.idle = b.idle && a.bit_order = b.bit_order && a.coding = b.coding
  && a.inverted = b.inverted (* lx-alpha *)

let timing_times = function
  | Period { bit; sample; resync } -> bit :: (Option.to_list sample @ Option.to_list resync)
  | Clocked { t_low; t_high; t_hold; _ } -> [ t_low; t_high; t_hold ]
  | Clocked_by { t_hold; _ } -> [ t_hold ]
  | Pulses { zero; one; read } -> Option.to_list read @ List.map snd (zero @ one)
  | Symbols { zero; one; others; read; _ } -> Option.to_list read @ List.map snd (zero @ one @ List.concat others)

let rec first_item = function
  | (Crc { over; _ } | Stuffed { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: _ -> first_item over
  | x :: _ -> Some x
  | [] -> None

let mk_frame line ~recv =
  { line; frecv = recv; lsb = line.bit_order = Lsb_first; oe = not recv; pend = []; skip = 0; fsoft = None; chars = None; have = 0; pieces = 0; crcs = []; pars = 0;
    nrzi = line.coding = Nrzi; ln = lanes line; lost = false; bitwise = false }

(* the port's hunt serves a receive whose first read takes at least the
   pattern's width (compile/barrel_lower.ml's hw_hunt_ok, rule for rule):
   a constant pattern of 1..16 bits, no NRZI, one lane, a bit time the
   port's timer holds; the first item a field (or stream of words) that
   wide, in every arm of a first branch *)
let hw_hunt_ok (line : line) (h : hunt) its =
  let w = h.pattern.width in
  let rec first = function
    | (Crc { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: _ -> first over
    | x :: _ -> Some x
    | [] -> None
  in
  w >= 1 && w <= 16 && (match h.pattern.e with Const _ -> true | _ -> false) && line.coding <> Nrzi && lanes line = 1
  && (match line.timing with Period { bit; _ } -> (match tmin bit with Some b -> b <= 4095 | None -> false) | Clocked _ | Clocked_by _ -> true | Pulses _ | Symbols _ -> false)
  &&
  let rec ok its =
    match first its with
    | Some (Field { x; bits = None; _ }) -> x.width >= w
    | Some (Reserved e) | Some (Expect (e, _)) -> e.width >= w
    | Some (Stream { ch; _ }) ->
        let cw = ch.chan_width in
        (if cw <= 8 then 2 * cw else min 16 cw) = w
    | Some (Branch (_, a, b)) -> ok a && ok b
    | _ -> false
  in
  ok its

(* compile/barrel_lower.ml's reads_back: a send that reads its words back *)
let rec reads_back (l : node list) =
  List.exists
    (function
      (* (round3 merge, lin since r3-g lowers it) a monitored region reads
         back, as the lowering's (its rnet: a net entry in 0-3) *)
      | Field { into = Some _; _ } | By_receiver _ | Arbitration _ | Monitored _ -> true
      | Stream { into = Some _; _ } -> true
      | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } -> reads_back over
      | Branch (_, a, b) -> reads_back a || reads_back b
      | _ -> false)
    l

(* the pin of a line's port (compile/barrel_lower.ml's line_pin) *)
let line_pin (l : line) ~recv =
  let lead (p : pin) = match p.kind with Lanes (_ :: _ as ms) -> (List.nth ms (List.length ms - 1)).pin_id | _ -> p.pin_id in
  match (recv, l.tx, l.rx) with true, _, Some p -> lead p | _, Some p, _ -> lead p | _, None, Some p -> lead p | _ -> -1

(* a transfer's port configuration, as far as the lowering's depends on
   the IR: the line, the direction, characters, a hunt, a readback *)
let conf_key (line : line) ~recv (hunt : hunt option) its =
  let chars = recv && match first_item its with Some (Chars _) -> true | _ -> false in
  (* r4-fuzz3-c1: a send's readback configures the port differently only
     where rx is another pin (the lowering's line_conf: its rnet); on one
     pin (PECI's client bytes) it is the plain send's configuration *)
  let other_rx = match (line.tx, line.rx) with Some t, Some r -> t.pin_id <> r.pin_id | _ -> false in
  (line, recv, chars, hunt <> None, (not recv) && reads_back its && other_rx)

(* r3-b2: a receive right after a wait for an edge of its own pin (wait
   (falls rx); receive l ..., no hunt, no characters, a constant period
   line on an input pin): the lowering configures its port before the
   wait, and its first item must be in the port [d] cycles after the edge
   is seen, counted as 1 (the condition unit) + the wait's leaving to the
   item's issue + the pipe: a Manchester word before the bit's middle
   (half a bit later), any other before its read point leaves the bit
   (p - read point). The budget [d], if this is such a pair. *)
(* r4-fuzz2 (dshot_bidir): also a wait with a timeout (its else
   leaves; the port is configured on both ways), on a pin the line also
   sends on (the configuration waits for the send's end, as the wait does),
   and a resync line: its first item is the release segment
   ([resync_seg] cycles at a tick of 1), the bit's grid from its end. *)
let resync_seg = 8

(* r4-fuzz3-c1 (held-out set 4, gap C1: POCSAG's hunt, LocoNet, BACnet):
   a receive's bit is due at its read (proto.mli Lines: Due), not at its
   start: a port item that starts [d] cycles into the bit still reads it,
   [d] past its read point, and every later bit of the item as far past
   theirs (the item times its own grid). The junction into a receive on
   a period line with no resync and no line code (NRZ, NRZI) whose words
   are timed by the port (not a character item, whose RX item waits for
   the start bit's fall: armed late, it misses it) may be late by up to
   [read_slack] (as a wake's budget, wake_budget: the read stays in the
   bit). The checker's late_junction and the compiler's Barrel_time
   junction take it. *)
let read_slack ~p ~sample = max 0 (p - sample - 1)

let rx_slack (line : line) (its : node list) ~p ~sample =
  match line.timing with
  | Period { resync = None; _ } when line.coding <> Manchester && lanes line = 1 && line.rx <> None -> (
      match first_item its with Some (Chars _) | None -> 0 | Some _ -> read_slack ~p ~sample)
  | _ -> 0

let wake_budget (c : expr) (line : line) (its : node list) =
  match (line.rx, line.timing, c.e) with
  | Some p, Period { bit = Cycles pb; sample = None | Some (Cycles _); resync }, (Falls q | Rises q)
    when p.pin_id = q.pin_id && p.kind <> Output && lanes line = 1 && (match first_item its with Some (Chars _) | None -> false | Some _ -> true) ->
      let sample = match line.timing with Period { sample = Some (Cycles s); _ } -> s | _ -> if line.coding = Manchester then 3 * pb / 4 else pb / 2 in
      let seg = if resync = None then 0 else resync_seg in
      Some ((if line.coding = Manchester then (pb / 2) - 1 else read_slack ~p:pb ~sample) - seg)
  | _ -> None

let wake_next : int option ref = ref None
(* /r3-b2 *)
let lead_next : int option ref = ref None (* r4-fuzz3: a send's lead budget, for its xfer *)
let lead_pre = ref 0 (* r4-fuzz3-c1: the ops after the run's last wait or hold (lead_run), in the send's lead *)

(* r4-fuzz3-c1: the machine's states armed ahead (state_arms), while it is modelled *)
let arm_states : (int * (int * int * line * bool) list) list ref = ref []

(* an arm's ops (the lowering's rearm): PABORT, PCFG mode, a, b, the
   run-time lengths' (each: the value's, clamp, PCFG), OUT *)
let arm_ops eval (line : line) =
  3 + 2 + List.fold_left (fun a t -> match t with Cycles_of (e, _) -> a + eval e + 5 | Cycles _ -> a) 0 (timing_times line.timing)

(* r4-fuzz3 (fuzz s1_99, s1_147, s1_64, F11): a fresh send right after
   a wait, a hold or a drive (no else steps, no ~elapsed) on a constant
   period line: the interpreter starts it as the step ends (proto.mli
   Grid: at once). The lowering moves the send's plain work (fields, NRZI
   coding, CRC init, its port's configuration where the port is idle)
   before the step (barrel_lower hoist_lead); what is left (the first
   item's op, a bit subroutine's first word, a POP) is its lead. Its
   first item must be in the port [lead_budget] cycles after the step's
   end, counted as the wake's (1 + the cycles to the item's write + the
   pipe): its first bit then starts within 3 bit times of the step's end
   (at least 64 cycles), the frame's shift the target allows (the e2e's
   start slack, Trace.tolerances, is the same 3 bit times). After a send
   on the same port a hold or a wait's timeout is the junction's (D1),
   not this. *)
let lead_budget (line : line) (_its : node list) =
  match (line.tx, line.timing) with
  | Some _, Period { bit = Cycles p; _ } when lanes line = 1 -> Some (max 64 (3 * p) - 2 (* accept *))
  | _ -> None

(* r4-fuzz3-c1 (fuzz f6_drive_then_send): a [drive] of a send's own tx
   pin right before that send (a fresh one: proto.mli Grid), on an NRZ
   period line, whose first bit is ours: the interpreter commits the
   drive as the send starts (timed_begin), in the cycle its first bit's
   change sets the pin, so the drive never shows on the wire. Its DRV
   (a 1-cycle segment the first item queued behind) only made the
   frame late: the lowering emits none (barrel_lower steps), the checker
   counts none. [first_ours]: the frame's first bit is one this side
   sends (not a skip or the other side's). *)
let rec first_ours (its : node list) =
  match its with
  | (Reserved x | Field { x; bits = None; _ }) :: _ -> x.width > 0
  | Chars _ :: _ -> true
  | (Crc { over; _ } | Coded { over; _ } | Feed { over; _ }) :: _ -> first_ours over
  | _ -> false

let drive_superseded (p : pin) (line : line) (its : node list) =
  match (line.tx, line.timing) with
  | Some tx, Period _ -> tx.pin_id = p.pin_id && line.coding = Nrz && lanes line = 1 && first_ours its
  | _ -> false

(* r4-fuzz3-c1 (held-out set 4 C1; fuzz s14_297, s13_132): the steps
   between a transfer and a fresh send (proto.mli Grid: the send starts
   as the last of them ends) are a run, not one step: waits (no ~elapsed,
   a constant timeout or none, else steps only assignments), holds,
   drives and assignments, at least one a wait, a hold or a drive. The
   lowering moves the send's plain work before the whole run (hoist_lead
   across all of their code); its lead is from the last wait's or hold's
   end, the ops after that (a timeout's else steps, a later drive or
   assignment: [lead_pre]) in it. [lead_run l]: the run before such a
   send at l's head (a drive of the send's own pin it supersedes left
   out), the send and the rest. *)
let between_step = function
  | Wait (_, (None | Some (Cycles _)), None, els) -> List.for_all (function Assign _ -> true | _ -> false) els
  | Hold (Cycles _) | Drive _ | Assign _ -> true
  | _ -> false

let timed_step = function Wait _ | Hold _ -> true | _ -> false

let lead_run (l : node list) =
  let rec go acc = function
    | s :: rest when between_step s -> go (s :: acc) rest
    | (Send (line, its) as s) :: tail when lead_budget line its <> None ->
        let acc = match acc with Drive (p, _) :: r when drive_superseded p line its -> r | a -> a in
        if List.exists (function Assign _ -> false | _ -> true) acc then Some (List.rev acc, s, tail) else None
    | _ -> None
  in
  go [] l

(* compile/barrel_lower.ml's machine_pins: the ports every transfer of a
   machine configures one way (no pulses, no hunt, no clock port, no
   run-time lengths: here no line we clock), known at each state's entry *)

let rec time_exprs = function Cycles _ -> [] | Cycles_of (x, b) -> x :: Option.fold ~none:[] ~some:time_exprs b

(* r4-fuzz3-c1 (held-out set 4, PECI): a run-time length fixed while a
   machine runs: params, and vars or results no step of the machine
   writes (their value at its start, where the pinned port's setup works
   it out). PECI's line timed by [qm], set before its machine: every
   frame of a state re-ran its port setup, and the PCFGs waited for the
   port's idle, so the frames that continue the grid across a goto were
   late at every bit time (set 4 gap C1). The lowering's machine_pins and
   the checker's take it. [None] from [var_ids]: a construct not
   followed (a table element). *)
let rec var_ids (x : expr) =
  let all l = List.fold_left (fun a y -> match (a, var_ids y) with Some a, Some b -> Some (a @ b) | _ -> None) (Some []) l in
  match x.e with
  | Reg ((Var | Result), _, id) -> Some [ id ]
  | Reg (Param, _, _) | Const _ -> Some []
  | Op (_, l) | Concat l -> all l
  | Mux (s, l) | Shift (s, l) -> all (s :: l)
  | Select (a, _, _) -> all [ a ]
  | _ -> None (* a shared var, a pin, a FIFO's state, a table element *)

(* the regs the steps may write (assignments, pops, a receive's fields,
   ~into, ~ok, ~elapsed, counts, the arbitration's won), every arm *)
let written_ids (body : node list) =
  let acc = ref [] in
  let w (x : expr) = acc := reg_ids x @ !acc in
  let rec node ~recv (n : node) =
    let all ?(r = recv) l = List.iter (node ~recv:r) l in
    match n with
    | Assign (d, _) | Pop (_, d) | Peek (_, d, _) -> w d
    | Wait (_, _, el, l) -> Option.iter w el; all l
    | Field { x; into; _ } -> if recv then w x; Option.iter w into
    | Expect (_, l) -> all l
    | By_receiver l -> all ~r:(not recv) l
    | Chars { ok; over; else_; _ } -> Option.iter w ok; all over; Option.iter all else_
    | Crc { ok; over; _ } -> Option.iter w ok; all over
    | Acc_check { ok; else_; _ } -> Option.iter w ok; Option.iter all else_
    | Stream { count; else_; _ } -> Option.iter w count; Option.iter all else_
    | Sym { into; else_; _ } -> Option.iter w into; Option.iter all else_
    | Stuffed { over; else_; _ } -> all over; Option.iter all else_
    | Monitored { over; else_ } | Coded { over; else_ } -> all over; all else_
    | Arbitration { won; over } -> w won; all over
    | Feed { over; _ } -> all over
    | Raw { else_; _ } -> Option.iter all else_
    | Branch (_, a, b) -> all a; all b
    | Send (_, its) -> all ~r:false its
    | Receive (_, h, its) -> all ~r:true its; Option.iter (fun (h : hunt) -> all ~r:false h.else_) h
    | Machine { states; _ } -> List.iter (fun (_, b) -> all ~r:false b) states
    | Timed { step; else_; _ } -> node ~recv:false step; all ~r:false else_
    | _ -> ()
  in
  List.iter (node ~recv:false) body;
  !acc

let rt_stable (body : node list) (x : expr) =
  match var_ids x with Some [] -> true | Some ids -> let wr = written_ids body in not (List.exists (fun i -> List.mem i wr) ids) | None -> false

(* the lowering pins pulse lines, our clock lines and lines whose
   run-time lengths come from params only (set at the machine's start) *)
(* /r3-a *)

let machine_pins (body : node list) =
  let seen = Hashtbl.create 8 in
  let rec walk (n : node) =
    (match n with
    | Send (line, its) | Receive (line, _, its) ->
        let recv, hunt = match n with Receive (_, h, _) -> (true, h) | _ -> (false, None) in
        let pin = line_pin line ~recv in
        let rt = List.exists (function Cycles_of _ -> true | Cycles _ -> false) (timing_times line.timing) in
        (* r3-a *)
        let bad =
          hunt <> None
          || rt && ((match line.timing with Pulses _ -> true | _ -> false) || not (List.for_all (rt_stable body) (List.concat_map time_exprs (timing_times line.timing)))) (* r4-fuzz3-c1: was param_only *)
          || ((not recv) && lx_has_sym its) (* lx-alpha: the lowering does not pin a send with syms *)
        in
        (* /r3-a *)
        let k = conf_key line ~recv hunt its in
        (match line.timing with
        | Pulses _ (* r3-a: the other pin *) -> List.iter (fun (p : pin) -> if p.pin_id <> pin then Hashtbl.replace seen p.pin_id None) (Option.to_list line.tx @ Option.to_list line.rx)
        | _ -> ());
        (match (bad, Hashtbl.find_opt seen pin) with
        | true, _ -> Hashtbl.replace seen pin None
        | false, None -> Hashtbl.replace seen pin (Some k)
        | false, Some (Some k') when k' = k -> ()
        | false, Some _ -> Hashtbl.replace seen pin None)
    | _ -> ());
    let arms =
      match n with
      | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
      | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
      | Stream { else_ = Some l; _ } -> [ l ]
      | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
      | Monitored { over; else_ } -> [ over; else_ ]
      | Arbitration { over; _ } -> [ over ]
      | Branch (_, a, b) -> [ a; b ]
      | Send (_, f) | Receive (_, None, f) -> [ f ]
      | Machine { states; _ } -> List.map snd states
      | _ -> []
    in
    List.iter (List.iter walk) arms
  in
  List.iter walk body;
  Hashtbl.fold (fun p k acc -> match k with Some k -> (p, k) :: acc | None -> acc) seen []

(* r3-a: the lowering's armed receives (compile/barrel_lower.ml's
   machine_armed): in a machine with no ~on, waits, holds or inner
   machine, a pinned port all of whose receives are one plain word or
   character of the same size (no hunt) and that no send uses keeps its
   RX item (rep) across passes: no item before each receive's first IN *)
let armed_size (line : line) (its : node list) =
  match line.timing with
  | Pulses _ -> None
  | _ when line.coding <> Nrz || lanes line > 1 -> None
  | _ -> (
      match its with
      | [ Chars { parity; stop; data = 8; over = [ Field { x; bits = None; into = None; order = None } ]; _ } ] when x.width = 8 || x.width = 16 -> Some (1 + 8 + (if parity <> None then 1 else 0) + stop)
      | [ Field { x; bits = None; into = None; order = None } ] when x.width <= 16 -> Some x.width
      | _ -> None)

(* r4-fuzz3-c1 (held-out set 4, gap C1: POCSAG, ISO 7816): a receive's
   RX item armed ahead across a machine's states. A receive at a state's
   start (after plain steps only) whose words share one repeating RX
   item ([arm_size]: armed_size's, a field or a constant expect of a
   multiple of 16 bits, 16-bit words) is entered past its item where the
   jump finds that item running (the receive before, on its port, left
   it): the next receive's first item is the running one, queued since
   the receive before ended, so the run between (POCSAG's codeword decode,
   ISO 7816's character dispatch) has the next word's bits, not the one
   bit time back to back. Elsewhere the jump arms it (compile/barrel_lower
   rearm) and the state's entry arms it. [state_arms] gives, per state of
   a machine with no ~on, the pins it is armed on: (pin, item size, the
   receive's line (arm_line), a character item); a character receive's item (mode es: it waits for the
   start bit's fall, the reference's reader resyncs to it, Interp
   exec_bit) also through states that do not use the pin (ISO's Got, Next)
   and constant holds (ISO's Rx: hold 1). A field item reads every bit: it
   is armed only at a receive with no hold before it. The pins [skip]
   rejects (pinned ones: the machine-wide armed ports, r4-arm's
   self-armed states) are left out. Only pins some state goes from to a
   state armed on it. *)
let arm_size (line : line) (its : node list) =
  match line.timing with
  | Clocked _ | Pulses _ -> None
  | _ when line.coding <> Nrz || lanes line > 1 -> None
  | _ -> (
      match (armed_size line its, its) with
      | Some n, _ -> Some n
      | None, [ Field { x; bits = None; into = None; order = None } ] when x.width mod 16 = 0 -> Some 16
      | None, [ Expect ({ e = Const _; width }, _) ] when width mod 16 = 0 -> Some 16
      | _ -> None)

let arm_line (l : line) = { l with bit_order = Lsb_first } (* the RX item's: the bit order is the INs' *)

let state_arms ~(skip : int -> bool) (states : (int * node list) list) =
  let pins = ref [] in
  let rec collect (n : node) =
    (match n with Receive (l, None, its) when arm_size l its <> None -> let p = line_pin l ~recv:true in if not (List.mem p !pins || skip p) then pins := p :: !pins | _ -> ());
    match n with Branch (_, a, b) -> List.iter collect a; List.iter collect b | _ -> ()
  in
  List.iter (fun (_, b) -> List.iter collect b) states;
  let uses p (n : node) =
    match n with
    | Send (l, _) | Receive (l, _, _) -> List.exists (fun (q : pin) -> q.pin_id = p) (Option.to_list l.tx @ Option.to_list l.rx)
    | Drive (q, _) -> q.pin_id = p
    | _ -> false
  in
  (* a state's start for pin p: `Found (n, line, es, held) | `Through | `Ends | `Bad *)
  let classify p body =
    let rec steps held = function
      | [] -> `Through
      | n :: rest -> (
          match n with
          | Assign _ | Push _ -> steps held rest
          | Drive _ when not (uses p n) -> steps held rest
          | Hold (Cycles _) -> steps true rest
          | Goto _ | Fail _ -> `Ends
          | Receive (l, None, its) when uses p n -> (
              match arm_size l its with Some k -> `Found (k, arm_line l, (match its with [ Chars _ ] -> true | _ -> false), held) | None -> `Bad)
          | Branch (_, a, b) -> (
              match (steps held a, steps held b) with
              | `Bad, _ | _, `Bad -> `Bad
              | `Ends, `Ends -> `Ends
              | (`Ends | `Through), (`Ends | `Through) -> steps held rest
              | `Found f, (`Found g) when f = g -> `Found f
              | `Found f, `Ends | `Ends, `Found f -> `Found f
              | _ -> `Bad)
          | _ -> `Bad)
    in
    match steps false body with
    | `Found (k, l, es, held) -> if held && not es then `Bad else `Found (k, l, es)
    | `Through -> `Bad (* falls off the state's end *)
    | `Ends -> `Through
    | `Bad -> `Bad
  in
  let rec gotos acc (n : node) =
    match n with Goto s -> s :: acc | Branch (_, a, b) -> List.fold_left gotos (List.fold_left gotos acc a) b | _ -> acc
  in
  let targets body = List.fold_left gotos [] body in
  let per_pin p =
    let cls = List.map (fun (s, b) -> (s, classify p b)) states in
    let shapes = List.sort_uniq compare (List.filter_map (function _, `Found f -> Some f | _ -> None) cls) in
    match shapes with
    | [ ((_, _, es) as f) ] ->
        let recv = List.filter_map (fun (s, c) -> if c = `Found f then Some s else None) cls in
        (* a character item also through the states a member goes to that do not use the pin *)
        let members = ref recv in
        if es then (
          let changed = ref true in
          while !changed do
            changed := false;
            List.iter
              (fun (s, c) ->
                if c = `Through && (not (List.mem s !members)) && List.exists (fun (u, b) -> List.mem u !members && List.mem s (targets b)) states then (
                  members := s :: !members;
                  changed := true))
              cls
          done);
        let useful = List.exists (fun (u, b) -> List.mem u !members && List.exists (fun t -> List.mem t recv) (targets b)) states in
        if useful then List.map (fun s -> (s, f)) !members else []
    | _ -> []
  in
  let per = List.concat_map (fun p -> List.map (fun (s, (k, l, es)) -> (s, (p, k, l, es))) (per_pin p)) !pins in
  List.map (fun (s, _) -> (s, List.filter_map (fun (s', a) -> if s' = s then Some a else None) per)) states |> List.filter (fun (_, l) -> l <> [])

let machine_armed pinned (body : node list) =
  let seen = Hashtbl.create 4 and ok = ref true in
  let rec walk (n : node) =
    (match n with
    | Wait _ | Hold _ | Machine _ -> ok := false
    | Send (line, _) -> List.iter (fun (q : pin) -> Hashtbl.replace seen q.pin_id None) (Option.to_list line.tx @ Option.to_list line.rx)
    | Receive (line, h, its) -> (
        let p = line_pin line ~recv:true in
        let n = if h = None then armed_size line its else None in
        match (Hashtbl.find_opt seen p, n) with
        | None, Some n -> Hashtbl.replace seen p (Some n)
        | Some (Some m), Some n when m = n -> ()
        | _ -> Hashtbl.replace seen p None)
    | _ -> ());
    let arms =
      match n with
      | Expect (_, l) | By_receiver l | Wait (_, _, _, l) | Crc { over = l; _ } -> [ l ]
      | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> over :: Option.to_list else_
      | Stream { else_ = Some l; _ } -> [ l ]
      | Receive (_, Some { else_; _ }, f) -> [ f; else_ ]
      | Monitored { over; else_ } -> [ over; else_ ]
      | Arbitration { over; _ } -> [ over ]
      | Branch (_, a, b) -> [ a; b ]
      | Send (_, f) | Receive (_, None, f) -> [ f ]
      | Machine { states; _ } -> List.map snd states
      | _ -> []
    in
    List.iter (List.iter walk) arms
  in
  List.iter walk body;
  if not !ok then [] else Hashtbl.fold (fun p n acc -> match n with Some n when List.mem_assoc p pinned -> (p, n) :: acc | _ -> acc) seen []
(* /r3-a *)

(* r3-a: a send the lowering ends with its last item marked last (no held
   level, DRV), as far as the IR shows it: its last item is plain (a field
   of a fixed width, constant bits, a constant skip, a stream of one word,
   a CRC or character frame of those), not in a stuffed region, an
   arbitration or a branch; on a pulse line, both symbols end at the
   line's idle level *)
let no_held (line : line) (its : node list) =
  let rec plain = function
    | [] -> false
    | l -> (
        match List.nth l (List.length l - 1) with
        | Field { bits = None; into = None; _ } | Reserved _ | Expect _ -> true
        | Skip x -> const_int x <> None
        | Stream { words = None | Some { e = Const "1"; _ }; until = None; count = None; into = None; _ } -> true
        | Crc _ -> true
        | Chars { over; _ } -> plain over
        | _ -> false)
  in
  match line.timing with
  | Pulses { zero; one; _ } ->
      let rest = match line.tx with Some { kind = Open_drain; _ } -> [ Released; High ] | _ -> [ line.idle ] in
      let ends l = match List.rev l with (lv, _) :: _ -> List.mem lv rest | [] -> false in
      ends zero && ends one && plain its
  | _ -> plain its
(* /r3-a *)

(* r4-h3fix: a fresh transfer on another port, or a drive of another
   pin, right after a send waits for the send's end (one PCFG; once per
   send, barrel_lower wait_send_end): its op, counted here *)
let send_waited : xfer option ref = ref None

let after_send st jport =
  match st.last with
  | Some (_, x0) when (not x0.recv) && x0.jport >= 0 && x0.jport <> jport && not (match !send_waited with Some x -> x == x0 | None -> false) ->
      send_waited := Some x0;
      1
  | _ -> 0
(* /r4-h3fix *)

let transfer st (line : line) ~recv (hunt : hunt option) (its : node list) =
  (* a port phase must fit 4095 counts of the coarsest tick (256 cycles) *)
  let consts = List.filter_map (function Cycles n -> Some n | Cycles_of _ -> None) (timing_times line.timing @ List.map snd (List.concat (lx_syms its)) (* lx-alpha *)) in
  if tick_for consts = None then (
    let m = Printf.sprintf "%s: a phase of the line is over %d x 256 cycles (the port's timer at its slowest tick)" st.name phase_max in
    if not (List.mem m st.issues) then st.issues <- st.issues @ [ m ]);
  let mode, p, sample, segs = line_mode line in
  (* lx-alpha: line ~inverted, as the lowering's (inverted_ok) *)
  if line.inverted then (
    let no what = lx_issue st (Printf.sprintf "line ~inverted with %s: the port has no invert bit (docs/studies/lang-ext.md, ask 9); lowered on NRZ period lines only" what) in
    (match line.timing with Period { resync = None; _ } -> () | Period _ -> no "~resync" | _ -> no "this timing");
    if line.coding <> Nrz then no "a line coding";
    if lanes line > 1 then no "lanes";
    if hunt <> None then no "a hunt (the port matches wire bits)");
  (* /lx-alpha *)
  let continuing = match st.last with Some (l, x) when same_line l line && x.mode = mode -> Some x | _ -> None in
  let jport = line_pin line ~recv in
  let x =
    match continuing with
    | Some x -> x
    | None ->
        st.acc <- 0;
        st.got <- [];
        st.dec <- false;
        (* r4-fuzz2: a receive left running on another port is stopped (PABORT) *)
        (match st.last with Some (_, x) when x.recv && x.jport <> jport -> op st 1 | _ -> ());
        (* its setup, as the lowering's: the port's configuration (mode, a,
           b, an extended register) unless this path set it the same way
           (not across a machine state's entry), a clock port's, the
           run-time lengths (clamp, split, PCFG a and b); a PCFG waits
           for the port to be idle *)
        let key = conf_key line ~recv hunt its in
        let rt = List.filter (function Cycles_of _ -> true | Cycles _ -> false) (timing_times line.timing) in
        let known = List.mem (jport, key) st.known in
        let clocked = match line.timing with Clocked _ -> true | _ -> false in
        (* lx-clock: the configuration's program words (the lowering's
           configure: PCFG mode, a, b; an extended register: rnet, co or a
           clock port's three, the tick select's LDI + PCFG); the setup
           above is its cycles only. The process's first only (the other
           overcounts cover the rest: every fresh one would push onewire's
           estimate over the SRAM); a small send had no slack for them
           (xcheck_ext o_tx: 9 < 10) *)
        (if (not known) && st.conf_words = [] then
           let () = st.conf_words <- (jport, key) :: st.conf_words in
           let rnet = match (line.tx, line.rx) with Some t, Some r -> (not recv) && t.pin_id <> r.pin_id && reads_back its | _ -> false in
           let tick = List.exists (fun n -> n > 4095) (List.filter_map (function Cycles n -> Some n | Cycles_of _ -> None) (timing_times line.timing)) in
           st.words <- st.words + 3 + (if rnet then 1 else 0) + (if clocked then 3 else 0) + if tick then 2 else 0);
        (* /lx-clock *)
        (* r3-a: the machine's start set the run-time lengths *)
        let rt = if known && List.mem (jport, key) st.pinned_rt then [] else rt in
        (* /r3-a *)
        (* r4-fuzz3-c1: armed ahead (state_arms): its item runs, configured *)
        let ahead = recv && hunt = None && List.exists (fun (_, l) -> List.exists (fun (p, n, _, _) -> p = jport && arm_size line its = Some n) l) !arm_states && List.mem_assoc jport st.armed_pins in
        let known = known || ahead and rt = if ahead then [] else rt in
        let setup = 1 + (if known then 0 else 5) + (if clocked then 5 else 0) + (5 * List.length rt) in
        (* r4-h3fix: after a send on another port, a wait for its end (barrel_lower wait_send_end) *)
        let setup = let w = after_send st jport in st.words <- st.words + w; setup + w in
        (* /r4-h3fix *)
        (* lx-alpha, lx-timing: the setup's words too (PCFG mode, a, b, an extended
           register): a one-character send (c9_a) has no other slack *)
        if not known then st.words <- st.words + 5;
        let x =
          { x_name = st.name; x_line = line; mode; p; sample; recv; segs; trace = []; flush = 0; jport; setup; setup_idle = (not known) || rt <> [] || clocked;
            split_first =
              line.bit_order = Msb_first
              && (match first_item its with
                 | Some (Field { x = e; _ } | Reserved e | Expect (e, _)) -> e.width > 16 && e.width mod 16 <> 0
                 | Some (Stream { ch; _ }) -> ch.chan_width > 16 && ch.chan_width mod 16 <> 0
                 | _ -> true);
            packs_first = (match first_item its with Some (Stream { ch; _ }) -> ch.chan_width = 8 | _ -> false);
            from = []; x_in = List.map (fun (s, g) -> (s, List.rev g)) st.pend; armed = None (* r3-a *); wake = None (* r3-b2 *); slack = (if recv then rx_slack line its ~p:(Option.value p ~default:1) ~sample else 0) (* r4-fuzz3-c1 *) }
        in
        (* r3-b2: configured before the wait (no setup here) *)
        (match !wake_next with Some d when recv -> x.wake <- Some d; x.setup <- 0 | _ -> ());
        wake_next := None;
        (match !lead_next with Some d when not recv -> x.wake <- Some d; x.setup <- x.setup + !lead_pre (* r4-fuzz3-c1 *) | _ -> ());
        lead_next := None;
        (* /r3-b2 *)
        st.known <- (jport, key) :: List.filter (fun (q, _) -> q <> jport) st.known;
        (* r3-a *)
        if recv && hunt = None then x.armed <- (match List.assoc_opt jport st.armed_pins with Some n when armed_size line its = Some n || (ahead && arm_size line its = Some n) -> Some n | _ -> None);
        (* /r3-a *)
        st.xfers <- x :: st.xfers;
        x
  in
  st.pend <- [];
  st.cur <- Some x;
  List.iter (Option.iter (add_port st)) [ line.tx; line.rx ];
  (match line.timing with
  | Clocked { clock; _ } ->
      add_port st clock;
      if not (List.mem clock.pin_id st.clocks) then st.clocks <- st.clocks @ [ clock.pin_id ]
  | Clocked_by { clock; _ } -> add_port st clock
  | _ -> ());
  (* the nets (condition entries) the port may read: a clock pin, a
     separate rx pin a send reads back (the lowering's rnet: line_conf) *)
  (match line.timing with Clocked { clock; _ } | Clocked_by { clock; _ } -> ignore (Cond_net.net st.cn clock) | _ -> ());
  (match (line.tx, line.rx) with Some t, Some r when t.pin_id <> r.pin_id && (not recv) && reads_back its -> ignore (Cond_net.net st.cn r) | _ -> ());
  (match line.timing with
  | Pulses { zero; one; _ } ->
      let fr = mk_frame line ~recv in
      op st 1;
      let nseg = max (List.length zero) (List.length one) in
      let s =
        if recv then (
          soft_pulses ~rx:true st (Printf.sprintf "prx %s" st.name) ~bit:6 ~size:8)
        else soft_pulses st (Printf.sprintf "ptx %s" st.name) ~bit:(4 + (2 * nseg)) ~size:(6 + (2 * (List.length zero + List.length one)))
      in
      fr.fsoft <- Some s;
      items st fr ~sending:(not recv) its
  | _ ->
      let fr = mk_frame line ~recv in
      (* lx-clock: clocked ~read (compile/barrel_lower.ml's line_conf): a
         receive of one port word through the clock port; the data port
         reads the data pin's net (a chip net). Its words: the data port's
         PCFGs (mode, a, b, rnet), the clock port's (3), the clock word's
         LDI and OUT (the v1 accounting has none of them); refused as the
         lowering refuses *)
      (match line.timing with
      | Clocked { read = Some t; clock; sample; t_low; t_high; _ } when recv ->
          let rt = function Cycles_of _ -> true | Cycles _ -> false in
          let bits = function
            | Field { x; bits = None; into = None; _ } | Reserved x | Expect (x, []) -> Some x.width
            | _ -> None
          in
          let one = match its with [ i ] -> (match bits i with Some w -> w <= 16 | None -> false) | _ -> false in
          let per = (match t_low with Cycles n -> n | Cycles_of _ -> 0) + match t_high with Cycles n -> n | Cycles_of _ -> 0 in
          let t = match t with Cycles n -> n | Cycles_of _ -> max_int in
          if rt t_low || rt t_high || clock.kind = Open_drain || sample = Both || t + 3 >= per || continuing <> None || hunt <> None || not one then lx_issue st "clocked ~read: on the barrel only a fresh receive of one straight port word, constant phases, not open drain or ~sample:Both, the read inside the bit";
          (match line.rx with Some r -> ignore (Cond_net.net st.cn r) | None -> ());
          op st 1;
          st.words <- st.words + 8
      | Clocked { read = Some _; _ } when reads_back its -> lx_issue st "clocked ~read: a send that reads (into, by_receiver, monitored) is not on the barrel (its reads would be at the sample edge)"
      | _ -> ());
      (* /lx-clock *)
      (* lx-clock: line ~de (compile/barrel_lower.ml's de_port): a send's
         DE port, configured (3), its AT in the lead (1), its registers
         (LDI ones, zeros when it reads); a word per port word (port_out) *)
      (match line.de with
      | None -> ()
      | Some _ when recv ->
          let rec drives = function
            | By_receiver _ :: _ -> true
            | (Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } | Feed { over; _ } | Coded { over; _ }) :: r -> drives over || drives r
            | Branch (_, a, b) :: r -> drives a || drives b || drives r
            | _ :: r -> drives r
            | [] -> false
          in
          if drives its then lx_issue st "line ~de: a receive with bits this side drives (by_receiver) is not on the barrel (the DE port would have to follow the receive's words)"
      | Some dp ->
          let rec bad = function
            | (Stuffed _ | Arbitration _ | Raw _ | Sym _ | Coded _) :: _ -> true
            | (Crc { over; _ } | Chars { over; _ } | Monitored { over; _ } | Feed { over; _ } | By_receiver over) :: r -> bad over || bad r
            | Branch (_, a, b) :: r -> bad a || bad b || bad r
            | _ :: r -> bad r
            | [] -> false
          in
          let rt = List.exists (function Cycles_of _ -> true | Cycles _ -> false) (timing_times line.timing) in
          (match line.timing with
          | Period _ when not rt -> ()
          | _ -> lx_issue st "line ~de on a line not timed by a constant period is not on the barrel (the DE port mirrors the data port's words on its own timer: period lines only)");
          if bad its || fr.ln > 1 || line.coding <> Nrz then
            lx_issue st "line ~de with stuffing, arbitration, cells, symbols, a line code or lanes is not on the barrel (their words are not the port items the DE port mirrors)";
          add_port st dp;
          op st (4 + if reads_back its then 2 else 1);
          de_on := true);
      (* /lx-clock *)
      (* r3-a: not when the machine's start set them *)
      let hoisted = List.mem (jport, conf_key line ~recv hunt its) st.pinned_rt && List.mem (jport, conf_key line ~recv hunt its) st.known in
      if continuing = None && not hoisted then List.iter (function Cycles_of (e, _) -> op st (eval st e + 3) | Cycles _ -> ()) (timing_times line.timing);
      (* /r3-a *)
      (* r3-de: a fresh receive reads its level (RDP, SHR, SUBC) *)
      if fr.nrzi then op st (if recv && continuing = None then 3 else 1);
      (* r3-de: a fresh receive with resync: its release segment before the first RX item (LDI, OUT) *)
      (match line.timing with Period { resync = Some _; _ } when recv && continuing = None && hunt = None -> op st 2 | _ -> ());
      if recv && continuing = None then (
        match (hunt, first_item its) with
        | Some h, _ when hw_hunt_ok line h its ->
            (* the port's hunt (tport mode hs: every class that reads a pin,
               ui, uio, lead): LDI the pattern, OUT its RX item (rep); the
               next read's item; ~within: a timer on rxv, PABORT, the else *)
            op st 3;
            (match h.within with
            | Some wx ->
                if const_int wx = None then op st (eval st wx + 14) else op st 7;
                handler st h.else_
            | None -> ())
        | Some h, _ ->
            (match h.within with Some wx when const_int wx = None -> op st (eval st wx + 1) | _ -> ());
            (* a software hunt (barrel_lower's hunt): its 1-bit RX item and
               the pattern register's LDI; then a pass a bit: IN, NRZI's
               decode (XOR, SHR, SUBC, AND), the compare (a 1-bit
               pattern: BI; else ADD, OR, AND below 16 bits, CMP, B), the
               loop's branch (JMP; ~within: DBNZ). r4-fuzz3 (F2): a bit a
               pass, the work after the IN the pass's own (a zero-bit
               event, as the lowering), not a 16-bit word with its work
               once *)
            let w = h.pattern.width in
            let wire = match const_int h.pattern with Some v -> if fr.lsb then rev_bits w v else v | None -> 0 in
            let wire = if fr.nrzi then lnot wire land ((1 lsl w) - 1) else wire in
            op st (if w > 1 then 2 else 1);
            if st.acc > 0 then event st Out 0;
            loop st None (fun () ->
                op st 1;
                event ~rx:true st In 1;
                let clk = match line.timing with Clocked _ -> 1 | _ -> 0 (* our clock without clock-out: a clock bit a pass *) in
                op st (clk + (if fr.nrzi then 4 else 0) + (if w = 1 then 1 else 2 + (if w < 16 then 1 else 0) + if shunt_bi wire then 1 else 2) + 1);
                event st Out 0);
            (* r4-slots: the compiler then reads the frame a bit a read with
               the hunt's item (IN, INS, a clock word on our clock without
               clock-out), and decodes NRZI and sends clocks in the hunt:
               r4-fuzz3 (F2): the reads costed so (port_in_bitwise), the
               clocks in program words *)
            fr.bitwise <- true;
            (let rec bits l =
               List.fold_left
                 (fun a (n : node) ->
                   a
                   + match n with
                     | Field { x; _ } -> x.width
                     | Reserved e | Expect (e, _) -> e.width
                     | Crc { over; _ } | Monitored { over; _ } -> bits over
                     | Branch (_, a, b) -> bits a + bits b
                     | _ -> 0)
                 0 l
             in
             if match line.timing with Clocked _ -> true | _ -> false then st.words <- st.words + bits its + 8);
            if h.within <> None then (
              handler st h.else_;
              op st 1;
              event ~rx:true st In 1;
              op st 1)
        | None, Some (Chars _) -> ()
        | None, _ -> op st 1);
      items st fr ~sending:(not recv) its;
      flush_pending st fr;
      flush_skip st fr;
      (* r4-fuzz2: the Nrzi level kept for a transfer that continues the grid (ST) *)
      if fr.nrzi then op st 1;
      if fr.lost then (
        st.words <- st.words + 1;
        let save = st.acc and cur = st.cur in
        st.cur <- None;
        let fr2 = { (mk_frame line ~recv:true) with oe = false } in
        items st fr2 ~sending:false its;
        flush_skip st fr2;
        st.acc <- save;
        st.cur <- cur);
      if not recv then op st 1;
      de_on := false (* lx-clock *));
  (* a send under an armed ~on: the next state change waits for its end
     (compile/barrel_lower.ml's open_sends) *)
  open_sends := if (not recv) && st.ons > 0 && (match line.timing with Pulses _ -> false | _ -> true) then !open_sends + 1 else 0;
  st.cur <- None;
  st.last <- Some (line, x);
  (* a gap starts: the ops since the last event; a send ends with a held
     level (an item: it waits for the last item to be current) *)
  (* r3-a: no held level where the lowering marks the last item last (a
     pulse send's last word through its subroutine's last-word variant) *)
  let held = (not recv) && not (no_held line its) in
  (match line.timing with
  | Pulses { zero; one; _ } when (not recv) && not held ->
      let key = Printf.sprintf "ptx last %s" st.name in
      if not (List.exists (fun t -> t.s_key = key) st.softs) then (
        st.softs <- { s_key = key; s_bit = 0; s_flush = 0; s_kind = Drv; s_size = 0; s_rx = false } :: st.softs;
        st.words <- st.words + 2 + sum (fun l -> (2 * List.length l) + 5) [ zero; one ])
  | _ -> ());
  let tail = st.acc + match (line.timing, recv) with Pulses _, false when held -> 1 | _ -> 0 in
  st.pend <- [ (Jx x, if not held then [ Jops tail ] else [ Jtxr; Jops tail ]) ];
  (* lx-clock: ~release_at_edge (compile/barrel_lower.ml's rae_wait): a
     driven last bit; the next step that is not a transfer on the line
     waits for the port's idle (a PCFG). The gap stays as it is (strict:
     a transfer that goes on with the line has no wait) *)
  (match line.timing with
  | Clocked_by { release_at_edge = true; _ } when (match List.rev its with By_receiver _ :: _ -> recv | _ :: _ -> not recv | [] -> false) -> op st 1
  | _ -> ())
  (* /lx-clock *)
  (* /r3-a *)

(* a timer of n cycles: ADDT, WAIT; over [t_max] a loop of chunks (LDI,
   ADDT, WAIT, B, SUB, B; r3-b1: + the remainder's ADDT) *)
let timer n = if n <= t_max then 2 else 7

(* A branch on the first wire bit can queue a reply before reading
   the suffix. Only match a directly adjacent, single-register field. *)
let rec steps st = function
  | (Receive (line, None, [Field {x = {e = Reg (_, _, id); width}; bits = None; into = None; order = None}]) as rx)
    :: Branch ({e = Select ({e = Reg (_, _, rid); _}, h, l); _}, a, b) :: tail
    when id = rid && width > 3 && width <= 16 && h = l && h = width - 1
      && line.bit_order = Msb_first && line.coding = Nrz && lanes line = 1
      && (match line.timing with Clocked_by _ -> true | _ -> false) ->
      step st rx;
      let _, x = Option.get st.last in
      let saved = st.last in
      (match x.trace with
       | Ev ({k = In; bits; _} as e) :: rest when bits = width ->
           (* r3-b1: the first word is 3 bits (compile/barrel_lower.ml's
              split_first: a 1-bit keep word blocks the item behind it) *)
           x.trace <- Ev {e with k = Skip; bits = width - 3; c = 0; rx = false}
                      :: Ev {e with bits = 3} :: rest
       | _ -> assert false);
      st.acc <- 0;
      op st 1;
      let arm body =
        st.last <- saved;
        st.dec <- true;
        let tail = match body with
          | (Send (l, [Stream { words = None | Some { e = Const "1"; _ };
                                 until = None; count = None; into = None; else_ = None; _ }]) as tx) :: tail
            when same_line l line -> step st tx; tail
          | _ -> body in
        st.cur <- Some x;
        op st 1;
        event st Late_read 0;
        st.cur <- None;
        op st 2;
        steps st tail
      in
      st.cur <- Some x;
      fork st (fun () -> arm a; op st 1) (fun () -> arm b);
      st.cur <- None;
      steps st tail
  (* r3-b2: a wait for the edge that starts a receive: the port is
     configured before the wait (the lowering's), the receive timed from it *)
  | (Wait (c, _, None, _) as w) :: (Receive (line, None, its) as rx) :: tail when wake_budget c line its <> None ->
      let key = conf_key line ~recv:true None its and jport = line_pin line ~recv:true in
      if not (List.mem (jport, key) st.known) then (
        op st 5;
        st.known <- (jport, key) :: List.filter (fun (q, _) -> q <> jport) st.known);
      step st w;
      wake_next := wake_budget c line its;
      step st rx;
      wake_next := None;
      steps st tail
  (* /r3-b2 *)
  (* r4-fuzz3: a fresh send right after a wait, a hold or a drive (the
     lowering's lead pattern): the send's lead from the step's end
     ([lead_budget], as a receive's wake); a wait's timeout before it is
     a hold for the junction (the lowering's wait_as_hold) *)
  (* r4-fuzz3-c1: a drive the send right after it supersedes: no DRV *)
  (* r4-fuzz3-c1: the run of steps between (lead_run), not one step; the
     ops after its last wait or hold (a timeout's else steps too) in the
     lead (lead_pre: the send's setup) *)
  | Drive (p, _) :: (Send (line, its) :: _ as rest) when drive_superseded p line its -> steps st rest
  | l when lead_run l <> None ->
      let run, s, tail = Option.get (lead_run l) in
      let line, its = match s with Send (line, its) -> (line, its) | _ -> assert false in
      let last_timed = List.fold_left (fun a w -> if timed_step w then Some w else a) None run in
      let is_last w = match last_timed with Some l -> l == w | None -> false in
      let pre = ref 0 in
      let after = ref false in
      List.iter
        (fun w ->
          let p0 = st.pend in
          let w0 = st.words in
          (match w with
          | Wait (c, t, el, (_ :: _ as els)) when is_last w ->
              step st (Wait (c, t, el, []));
              let w1 = st.words in
              op st 1;
              fork st (fun () -> steps st els) (fun () -> ());
              pre := !pre + st.words - w1
          | _ -> step st w);
          if !after then pre := !pre + st.words - w0;
          if is_last w then after := true;
          (* a wait's timeout: as a hold (the step above: its least cycles) *)
          match w with Wait (_, Some (Cycles n), _, _) -> st.pend <- List.map (fun (s, g) -> (s, Jhold n :: Jops 2 :: g)) p0 | _ -> ())
        run;
      (* drives alone: the plain work moves, its lead is not bounded here *)
      if last_timed <> None then (lead_next := lead_budget line its; lead_pre := !pre);
      step st s;
      lead_next := None;
      lead_pre := 0;
      steps st tail
  (* /r4-fuzz3 *)
  | n :: tail -> step st n; steps st tail
  | [] -> ()

and step st (n : node) =
  (match n with
  | Assign _ | Push _ | Pop _ ->
      (* a wait for each such send's port (PCFG to no register) *)
      if !open_sends > 0 then (
        op st !open_sends;
        st.pend <- List.map (fun (s, g) -> (s, Jidle :: g)) st.pend)
  | Branch _ -> ()
  | _ -> open_sends := 0);
  match n with
  | Send (line, its) -> transfer st line ~recv:false None its; lx_after_xfer st line ~recv:false its ~theirs:false (* lx-timing *)
  | Receive (line, h, its) ->
      transfer st line ~recv:true h its;
      lx_after_xfer st line ~recv:true its ~theirs:(lx_theirs line ~recv:true its ~on_edge:false || h <> None) (* lx-timing *)
  | Drive (p, _) ->
      add_port st p;
      op st (after_send st p.pin_id) (* r4-h3fix *);
      (* r3-a: a DRV: an item of the pin after it waits until it is current *)
      st.pend <- List.map (fun (s, g) -> (s, Jdrv p.pin_id :: g)) st.pend;
      (* /r3-a *)
      op st 1
  | Assign (d, x) ->
      op st (eval st x + stores d);
      if List.exists (fun i -> List.mem i st.got) (reg_ids x) then got st d;
      sflag ~x st d
  | Hold t ->
      st.last <- None;
      (* a 16-bit run-time count waits in two halves (+4: SHR, SUB, ADDT, WAIT) *)
      (match t with Cycles n -> op st (timer n) | Cycles_of (x, _) -> op st (eval st x + 4 + if x.width >= 16 then 4 else 0));
      (* timed from the transfer before: its least cycles *)
      let d = match t with Cycles n -> n | Cycles_of (_, b) -> Option.value (Option.bind b tmin) ~default:0 in
      (match t with Cycles n -> lx_fixed st (n + 2) | Cycles_of _ -> lx_unbound st) (* lx-timing *);
      st.pend <- List.map (fun (s, g) -> (s, Jhold d :: g)) st.pend
  (* r3-g: a long stable alone, counted in software (barrel_lower
     soft_stable): over vars, the test of c, WAIT, the reads (5), rem (6)
     and the chunks' setup and WAIT (17); over pins, the reads, both
     paths and the rem (29), the chunks (17); after the last WAIT the
     check (2, pins: EVT, BEQI) and the count (2) *)
  | Wait (c, None, None, _) when Cond_net.long_of st.cn c <> None ->
      st.last <- None;
      let pin = match Cond_net.long_of st.cn c with Some (Lpin _) -> true | _ -> false in
      (match c.e with Stable (x, _) when not pin -> op st (test st x + 1 + 5 + 6 + 17) | _ -> op st (29 + 17));
      lx_unbound st (* lx-timing *);
      st.pend <- [];
      op st ((if pin then 2 else 0) + 2)
  (* /r3-g *)
  | Wait (c, t, el, else_) ->
      st.last <- None;
      lx_gap_wait st c (* lx-timing *);
      if el <> None then op st 1;
      Option.iter (watch st) (Cond_net.wait_cond c);
      Option.iter (fun x -> if Cond_net.level_first x then op st 2) (Cond_net.wait_cond c) (* r4-fuzzfix D8 *);
      (* r4-fuzzfix D10: the WAIT's sources (Cond_net's limit, as the compiler) *)
      (match c.e with
      | Const _ -> ()
      | _ -> (
          let timer = t <> None || match el with Some x -> x.width > 16 | None -> false in
          try Cond_net.check_wait ~timer c with Cond_net.Unsupported m -> if not (List.mem m st.issues) then st.issues <- st.issues @ [ m ]));
      (match t with None -> op st 1 | Some (Cycles n) -> op st (timer n) | Some (Cycles_of (x, _)) -> op st (eval st x + 2 + if x.width >= 16 then 4 else 0));
      if el <> None then op st 6;
      (* lx-timing: the condition: no bound; a timeout: its length *)
      (match t with Some (Cycles n) -> lx_fixed st (n + 2) | _ -> if c.e <> Const "1" || t <> None then lx_unbound st);
      lx_gap_mark st c;
      (* /lx-timing *)
      if t <> None && else_ <> [] then (
        op st 1;
        fork st (fun () -> steps st else_) (fun () -> ()));
      (* timed from the condition, not from a transfer *)
      st.pend <- []
  | Fail _ ->
      (* the FAIL and a PABORT of each receive left running (at most every port) *)
      op st (1 + List.length st.ports);
      st.pend <- []
  | Goto s ->
      op st 1;
      (* r4-fuzz3-c1: into a state armed ahead: its arm here, unless its item runs (counted) *)
      (match List.assoc_opt s !arm_states with Some arms -> List.iter (fun (_, _, line, _) -> op st (arm_ops (eval st) line)) arms | None -> ());
      (* lx-timing *)
      (match List.assoc_opt s st.jstates with
      | Some l -> st.lx_gotos <- (match List.assoc_opt l st.lx_gotos with Some a -> List.remove_assoc l st.lx_gotos @ [ (l, lx_merge a st.lx_anc) ] | None -> st.lx_gotos @ [ (l, st.lx_anc) ])
      | None -> ());
      (* /lx-timing *)
      (match List.assoc_opt s st.jstates with Some l -> pend_jump st l | None -> st.pend <- [])
  | Machine { start; states; on } ->
      st.last <- None;
      let e0 = st.ons in
      (* each ~on: (a CLR,) ON; a level that holds now: EVT, CMP, B to its handler *)
      List.iter (fun (c, _) -> watch ~fired:true st c; op st 4) on;
      st.ons <- e0 + List.length on;
      st.max_ons <- max st.max_ons st.ons;
      op st 1;
      let outer = st.jstates in
      st.jstates <- List.map (fun (s, _) -> st.labels <- st.labels + 1; (s, st.labels)) states;
      (* r3-a: after the pinned ports' setup (below) *)
      let exits = ref [] in
      let pinned = machine_pins (List.concat_map snd states) in
      (* r3-a: the pinned ports' setup at the machine's start: their
         configuration (a PCFG waits for the port's idle), the run-time
         lengths from params *)
      let outer_rt = st.pinned_rt in
      let rt_of ((line, _, _, _, _) : line * bool * bool * bool * bool) = List.filter (function Cycles_of _ -> true | Cycles _ -> false) (timing_times line.timing) in
      st.pinned_rt <- List.filter (fun (_, k) -> rt_of k <> []) pinned;
      let outer_armed = st.armed_pins in
      st.armed_pins <- (if on = [] then machine_armed pinned (List.concat_map snd states) else []);
      (* r4-fuzz3-c1: the states armed ahead *)
      let outer_arms = !arm_states in
      arm_states := (if on = [] then state_arms ~skip:(fun p -> List.mem_assoc p pinned) states else []);
      (* the armed ports' RX items at the start *)
      op st (List.length st.armed_pins);
      List.iter
        (fun ((_, ((line, _, _, _, _) as k)) as pk) ->
          if not (List.mem pk st.known) then (
            st.pend <- List.map (fun (s, g) -> (s, Jidle :: g)) st.pend;
            op st 5);
          if rt_of k <> [] then (
            List.iter (function Cycles_of (e, _) -> op st (eval st e + 3) | Cycles _ -> ()) (timing_times line.timing);
            op st (5 * List.length (rt_of k))))
        pinned;
      (match List.assoc_opt start st.jstates with Some l -> pend_jump st l | None -> st.pend <- []);
      (* /r3-a *)
      let lx_a0 = st.lx_anc and lx_exits = ref [] (* lx-timing *) in
      List.iter
        (fun (s, body) ->
          (* lx-timing: a state's entry *)
          let l = List.assoc s st.jstates in
          st.lx_anc <- List.map (fun k -> (k, [ { lo = Some l; lf = 0; ln = 0 } ])) (List.sort_uniq compare (List.map fst lx_a0 @ st.lx_keys));
          (* /lx-timing *)
          st.last <- None;
          (* a state is entered from anywhere: only the pinned ports' configuration known *)
          st.known <- pinned;
          st.pend <- [ (Jl (List.assoc s st.jstates), []) ];
          open_sends := 0;
          (* r4-fuzz3-c1: armed ahead: its entry arms (from elsewhere), then the label past it *)
          let ap0 = st.armed_pins in
          (match List.assoc_opt s !arm_states with
          | Some arms ->
              List.iter (fun (_, _, line, _) -> op st (arm_ops (eval st) line)) arms;
              st.armed_pins <- List.map (fun (p, n, _, _) -> (p, n)) arms @ ap0
          | None -> ());
          steps st body;
          st.armed_pins <- ap0;
          op st 1;
          lx_exits := st.lx_anc :: !lx_exits (* lx-timing *);
          exits := merge_pend !exits st.pend;
          st.pend <- [])
        states;
      st.pend <- !exits;
      lx_machine_end st (List.map snd st.jstates) lx_a0 !lx_exits (* lx-timing *);
      open_sends := 0;
      st.known <- [];
      st.pinned_rt <- outer_rt (* r3-a *);
      st.armed_pins <- outer_armed (* r3-a *);
      arm_states := outer_arms (* r4-fuzz3-c1 *);
      st.jstates <- outer;
      (* each ~on's handler: CLR its fired bit, re-arm, abort the ports, go to its state *)
      st.words <- st.words + (List.length on * (3 + List.length st.ports));
      if on <> [] then op st 1;
      st.ons <- e0
  | Pop (ch, x) ->
      st.last <- None;
      lx_unbound st (* lx-timing: it waits for the host *);
      let parts = dest_parts x in
      for _ = 1 to chunks ch.chan_width do
        op st (1 + sum (fun (p : expr) -> 4 * chunks p.width) parts)
      done;
      List.iter (sflag st) parts
  | Push (_, x) -> op st (eval st x + chunks x.width); lx_unbound st (* lx-timing: it may wait for room *)
  | Branch (c, a, b) ->
      op st (test st c);
      decides st c;
      let ll = st.last in
      (* as the lowering's branch_arms: after it, a next send continues
         the line only if every arm that falls through leaves the same
         transfer open *)
      let ends = ref [] in
      let terminal l = match List.rev l with (Goto _ | Fail _) :: _ -> true | _ -> false in
      fork st
        (fun () ->
          steps st a;
          if not (terminal a) then ends := st.last :: !ends;
          op st 1)
        (fun () ->
          st.last <- ll;
          steps st b;
          if not (terminal b) then ends := st.last :: !ends);
      let same a b = match (a, b) with Some (_, x), Some (_, y) -> x == y | None, None -> true | _ -> false in
      st.last <- (match !ends with [] -> None | e :: more -> if List.for_all (same e) more then e else None)
  | Timed { step = inner; mark; from; at; on_edge; else_ } -> lx_step st inner ~mark ~from ~at ~on_edge ~else_ (* lx-timing *)
  (* lx-data: a counted loop (barrel_lower's): the count into a register
     (LDI, LD or MOV), BEQI on 0, the index to all ones, a pass's body,
     the index + 1, DBNZ. Its words once; its time each pass the count
     allows, on the path and in the open gaps *)
  | Repeat { count; index; body } ->
      let passes = match const_int count with Some k -> k | None -> (1 lsl count.width) - 1 in
      if passes > 0xFFFF then lx_issue st (Printf.sprintf "loop %s: a count over 16 bits (DBNZ counts a register)" (show_cond count));
      let st_i = match index with Some i -> stores i | None -> 0 in
      op st (eval st count + 1 + (match index with Some _ -> 1 + st_i | None -> 0));
      (match index with Some i -> sflag st i | None -> ());
      let acc0 = st.acc and pend0 = st.pend in
      let jops g = sum (function Jops n -> n | _ -> 0) g in
      steps st body;
      (match index with Some i -> op st (2 + chunks i.width + st_i); sflag st i | None -> ());
      op st 1;
      let more = max 0 (passes - 1) in
      st.acc <- st.acc + (more * (st.acc - acc0));
      if st.cur = None then
        st.pend <-
          List.map
            (fun (s, g) -> match List.find_opt (fun (s', _) -> s' == s) pend0 with Some (_, g0) -> (s, jadd (more * (jops g - jops g0)) g) | None -> (s, g))
            st.pend
  (* a store: the index's clamp to the trash element (LDI, CMP, SEL), ADD
     (two-word elements), an STX a word *)
  | Store (t, i, v) ->
      if i.width > 16 then lx_issue st (Printf.sprintf "%s: an index over 16 bits" t.tbl_name);
      op st (eval st i + eval st v + 4 + chunks t.elt)
  (* /lx-data *)
  | _ -> ()

(* lx-timing *)
(* A requirement at k slots (the issue gap g at k): the fewest slots that
   meet it go into lx_aslots; none: a problem. *)
and lx_need st what ok =
  let rec first k = if k > 8 then None else if ok k then Some k else first (k + 1) in
  match first 1 with
  | Some k ->
      st.lx_aslots <- max st.lx_aslots k
  | None ->
      st.lx_aslots <- 9;
      if not (List.mem what st.issues) then st.issues <- st.issues @ [ what ]

(* a check of the time since anchor [key]: now on the alternatives from
   the anchor, at the machine's end on those from a state's entry; a
   bound over lx_unb is no check (the run waits for something: as the
   reference, a late step is the run's) *)
and lx_check st key (f : lx_av -> unit) =
  List.iter
    (fun (a : lx_av) ->
      match a.lo with
      | None -> if a.lf < lx_unb then f a
      | Some l -> st.lx_defer <- st.lx_defer @ [ (l, key, a, f) ])
    (Option.value (List.assoc_opt key st.lx_anc) ~default:[])

and lx_g k = gap k
and lx_at (a : lx_av) k = a.lf + (a.ln * lx_g k)
and lx_set st key v = st.lx_anc <- List.remove_assoc key st.lx_anc @ [ (key, [ v ]) ]

(* a transfer just modelled ([st.last]): its frame's bits (total, the last
   item's), None if a loop has no count *)
and lx_frame (x : xfer) =
  let rec go (tot, last) = function
    | [] -> Some (tot, last)
    | Ev e :: r -> (match e.k with Out | In | Skip | Drv when e.bits > 0 -> go (tot + e.bits, e.bits) r | _ -> go (tot, last) r)
    | Loop { body; iters = Some n } :: r -> (match go (0, 0) body with Some (b, l) -> go (tot + (n * b), if b > 0 then l else last) r | None -> None)
    | Loop { iters = None; _ } :: _ -> None
  in
  go (0, 0) (List.rev x.trace)

and lx_first_ops (x : xfer) = match List.rev x.trace with Ev e :: _ -> e.c | _ -> 0
and lx_pmax (l : line) = match l.timing with Period { bit = Cycles n; _ } -> Some n | _ -> None
and lx_theirs (l : line) ~recv its ~on_edge = recv && (on_edge || (match first_item its with Some (Chars _) -> true | _ -> false) || l.coding = Manchester)

(* after a transfer: each anchor's time passes its start and its frame (a
   send: to its last item, then the thread goes on; a receive: to its
   last read + sync); the other side's start has no bound *)
and lx_after_xfer st (line : line) ~recv _its ~theirs =
  match st.last with
  | None -> ()
  | Some (_, x) -> (
      let trailing = st.acc in
      match (lx_frame x, lx_pmax line) with
      | Some (tot, last), Some p when not theirs ->
          let c1 = x.setup + lx_first_ops x in
          let lead = if recv then 0 else ((c1 + 2) * 8) + 8 + accept in
          let body = if recv then ((tot - 1) * p) + x.sample + sync + 8 else (tot - last) * p in
          lx_fixed st (lead + body);
          lx_ops st (c1 + trailing)
      | _ -> lx_unbound st)

and lx_step st inner ~mark ~from ~at ~on_edge ~else_ =
  let key (a : anchor) = a.anc_id in
  let name = Option.fold ~none:"previous" ~some:(fun (a : anchor) -> a.anc_name) from in
  let late what limit = Printf.sprintf "%s: %s ~from:%s: the run since the anchor may pass %s at any slot count (barrel costs: an op every %d cycles at the most, and the holds and bit times between); move work out of it or widen it" st.name what name limit (lx_g 8) in
  match inner with
  | Hold _ | Wait _ ->
      let t = match inner with Hold (Cycles t) | Wait (_, Some (Cycles t), _, _) -> Some t | _ -> None in
      (match (from, t) with
      | Some a, Some t when a.anc_id <> 0 ->
          if t > t_max then st.issues <- st.issues @ [ Printf.sprintf "%s: ~from:%s %d cycles: an anchor is 16 bits (at most %d)" st.name a.anc_name t t_max ];
          (* LD, ADD, SETT (for ADDT): its T set before a + t *)
          st.words <- st.words + 2;
          lx_check st (key a) (fun v -> lx_need st (late (match inner with Hold _ -> "hold" | _ -> "wait ~timeout") (Printf.sprintf "its end (%d)" t)) (fun k -> lx_at v k + (3 * lx_g k) + 1 < t))
      | _ -> ());
      (match mark with
      | Some m ->
          st.words <- st.words + 2 (* TIME, ST *);
          lx_set st (key m) { lo = None; lf = 0; ln = 2 };
          st.lx_late <- List.filter (( <> ) (key m)) st.lx_late
      | None -> ());
      step st inner;
      (match (from, t) with Some a, Some t when a.anc_id <> 0 && Some a <> mark -> lx_set st (key a) { lo = None; lf = t + 2; ln = 0 } | _ -> ())
  | Send (line, its) | Receive (line, _, its) ->
      let recv = match inner with Receive _ -> true | _ -> false in
      (* the lowering's refusals (barrel_lower lx_xfer), the checker's too *)
      let no m = if not (List.mem m st.issues) then st.issues <- st.issues @ [ m ] in
      let what = Printf.sprintf "%s: %s anchored (lx-timing)" st.name (if recv then "a receive" else "a send") in
      (match line.timing with Period { bit = Cycles _; _ } -> () | Period _ -> no (what ^ ": a run-time bit time") | _ -> no (what ^ ": on a line that is not Timing.period"));
      if line.inverted then no (what ^ ": on an inverted line");
      (match inner with Receive (_, Some _, _) -> no (what ^ ": with ~hunt") | _ -> ());
      (match st.last with Some (l, x) when same_line l line && (let m, _, _, _ = line_mode line in x.mode = m) -> no (what ^ ": the transfer continues the grid of the one before") | _ -> ());
      let theirs = lx_theirs line ~recv its ~on_edge:(on_edge <> None) in
      let snap = st.lx_anc in
      (if theirs then (
         (match at with
         | Some _ when line.coding = Manchester ->
             st.issues <- st.issues @ [ Printf.sprintf "%s: receive ~at on a Manchester line: its start is its first transition, either way (needs a port start event: hardware ask 6)" st.name ]
         | Some _ ->
             (* the window's WAITs (LD ADD SETT WAIT twice), the CLR, its
                start's watch; the ~else_ block (PABORT, its steps, JMP) *)
             st.words <- st.words + 9;
             (match line.rx with
             | Some rx -> watch ~fired:true st { e = (match on_edge with Some c -> c.e | None -> if line.idle = Low then Rises rx else Falls rx); width = 1 }
             | None -> ());
             handler st else_;
             st.words <- st.words + 1
         | None -> ());
         if mark <> None then st.words <- st.words + 3 (* TIME SUB ST *);
         step st inner;
         lx_unbound st (* the other side's start *))
       else (
         st.words <- st.words + (match at with Some _ -> 22 | None -> 6);
         step st inner;
         (* the start's checks: its TIME 4 ops into the setup's end *)
         match (at, from, st.last) with
         | Some (lo, hi), Some a, Some (_, x) when a.anc_id <> 0 -> (
             match (tmin lo, tmin hi) with
             | Some lo, Some hi ->
                 if hi > t_max then st.issues <- st.issues @ [ Printf.sprintf "%s: ~at ~from:%s up to %d cycles: an anchor is 16 bits (at most %d)" st.name a.anc_name hi t_max ];
                 let c1 = x.setup + lx_first_ops x in
                 let inexact = List.mem (key a) st.lx_late in
                 if inexact && lo = hi then
                   st.issues <-
                     st.issues
                     @ [ Printf.sprintf "%s: %s ~at:(exactly %d) ~from:%s: %s marks a receive whose start is the other side's; the barrel's anchor is its first read's time, up to 2 op gaps late (an exact start needs the port's start stamp: hardware ask 6)" st.name (if recv then "receive" else "send") lo a.anc_name a.anc_name ];
                 let ok v k =
                   let b = lx_at v k + ((c1 + 4) * lx_g k) in
                   let err = if inexact then 2 * lx_g k else 0 in
                   let exact = b <= lo - lx_m - lx_margin && lo + err <= hi in
                   let late = max (lo + err) (b + (4 * lx_g k) + lx_d0) <= hi in
                   exact || ((lo < hi) && late)
                 in
                 st.lx_anc <- snap;
                 lx_check st (key a) (fun v -> lx_need st (late (if recv then "receive ~at" else "send ~at") (Printf.sprintf "its start's set-up (%d cycles before its window, %d)" (lx_m + lx_margin) lo)) (ok v));
                 (* the others: as the transfer, from a start up to lo later *)
                 st.lx_anc <- snap;
                 lx_after_xfer st line ~recv its ~theirs:false;
                 lx_fixed st (lo + lx_d0)
             | _ -> ())
         | _ -> ()));
      (* the mark: the first bit's change; the thread then passes its frame *)
      (match (mark, st.last) with
      | Some m, Some (_, x) -> (
          let trailing = st.acc in
          st.lx_late <- List.filter (( <> ) (key m)) st.lx_late;
          match (lx_frame x, lx_pmax line) with
          | Some (tot, last), Some p ->
              let body = if recv then ((tot - 1) * p) + x.sample + sync + 8 else (tot - last) * p in
              lx_set st (key m) { lo = None; lf = body; ln = trailing + if theirs then 3 else 0 };
              if theirs then st.lx_late <- key m :: st.lx_late
          | _ -> st.lx_anc <- List.remove_assoc (key m) st.lx_anc)
      | _ -> ())
  | _ -> step st inner

(* min_gap (rule 3): from a wait that takes an edge of a pin with a
   ~min_gap to the next wait on its edges (its CLR): the edge after may
   come min_gap after the one taken, which the wait saw <= 3 + g later *)
and lx_gap_wait st (c : expr) =
  let rec edge_pins (x : expr) = match x.e with Rises p | Falls p -> [ p ] | Op (_, l) -> List.concat_map edge_pins l | _ -> [] in
  List.iter
    (fun (p : pin) ->
      match p.min_gap with
      | None -> ()
      | Some g ->
          let what = Printf.sprintf "%s: wait on an edge of %s (~min_gap %d cycles): the loop back to the next wait on its edges may take longer at any slot count (an op every %d cycles at the most); the next edge may come first" st.name p.pin_name g (lx_g 8) in
          lx_check st (lx_gap_key p) (fun v -> lx_need st what (fun k -> 2 + lx_at v k + (2 * lx_g k) < g)))
    (List.sort_uniq compare (edge_pins c))

and lx_gap_mark st (c : expr) =
  let rec edge_pins (x : expr) = match x.e with Rises p | Falls p -> [ p ] | Op (_, l) -> List.concat_map edge_pins l | _ -> [] in
  List.iter (fun (p : pin) -> if p.min_gap <> None then lx_set st (lx_gap_key p) { lo = None; lf = 0; ln = 0 }) (edge_pins c)

(* a machine's end: each state's entry (the anchors as the machine
   starts, and at the gotos to it, to a fixpoint), the waiting checks *)
and lx_machine_end st labels a0 exits =
  let ent = Hashtbl.create 8 in
  List.iter (fun l -> Hashtbl.replace ent l a0) labels;
  let subst (k : int) (v : lx_av) =
    match v.lo with
    | Some l when List.mem l labels -> List.map (fun (e : lx_av) -> { e with lf = min lx_unb (e.lf + v.lf); ln = e.ln + v.ln }) (Option.value (List.assoc_opt k (Hashtbl.find ent l)) ~default:[])
    | _ -> [ v ]
  in
  let resolve anc = List.map (fun (k, alts) -> (k, List.fold_left lx_alt [] (List.concat_map (subst k) alts))) anc in
  let gotos = List.filter (fun (l, _) -> List.mem l labels) st.lx_gotos in
  let rec fix n =
    let changed = ref false in
    List.iter
      (fun (l, anc) ->
        let old = Hashtbl.find ent l in
        let nw = lx_merge old (resolve anc) in
        if nw <> old then (changed := true; Hashtbl.replace ent l nw))
      gotos;
    if !changed then
      if n > 16 then List.iter (fun l -> Hashtbl.replace ent l (List.map (fun (k, alts) -> (k, List.map (fun a -> { a with lf = lx_unb }) alts)) (Hashtbl.find ent l))) labels
      else fix (n + 1)
  in
  fix 0;
  st.lx_gotos <- List.filter (fun (l, _) -> not (List.mem l labels)) st.lx_gotos;
  let mine, rest = List.partition (fun (l, _, _, _) -> List.mem l labels) st.lx_defer in
  st.lx_defer <- rest;
  List.iter
    (fun (_, k, v, f) ->
      List.iter
        (fun (e : lx_av) ->
          match e.lo with
          | None -> if e.lf < lx_unb then f e
          | Some l' -> st.lx_defer <- st.lx_defer @ [ (l', k, e, f) ])
        (subst k v))
    mine;
  st.lx_anc <- List.fold_left (fun acc a -> lx_merge acc (resolve a)) [] exits
(* /lx-timing *)

let () = steps_ref := steps

(* ---------------- Timing ---------------- *)

type fev = { fk : kind; fbits : int; fc : int; frx : bool; fdec : bool }

let unroll_max = 64

let rec flat (tl : tl list) =
  List.concat_map
    (function
      | Ev e -> [ { fk = e.k; fbits = e.bits; fc = e.c; frx = e.rx; fdec = e.dec } ]
      | Loop { body; iters } ->
          let n = match iters with Some n when n <= unroll_max -> n | _ -> 8 in
          let b = flat body in
          List.concat (List.init n (fun _ -> b)))
    tl

(* steady state: (work, bits) of a pass of each loop that runs long *)
let rec loops (tl : tl list) =
  List.concat_map
    (function
      | Ev _ -> []
      | Loop { body; iters } ->
          let inner = loops body in
          let long = match iters with Some n -> n > unroll_max | None -> true in
          if long then
            let b = flat body in
            (sum (fun e -> e.fc) b, sum (fun e -> e.fbits) b) :: inner
          else inner)
    tl

(* soft bits gather into 16-bit OUT words, each with the flush's ops *)
let group_soft ~flush evs =
  let out = ref [] and pb = ref 0 and pc = ref 0 in
  let push e = out := e :: !out in
  let word bits c = { fk = Out; fbits = bits; fc = c; frx = false; fdec = false } in
  List.iter
    (fun e ->
      match e.fk with
      | Soft ->
          incr pb;
          pc := !pc + e.fc;
          if !pb = 16 then (push (word 16 (!pc + flush)); pb := 0; pc := 0)
      | Work when !pb > 0 -> pc := !pc + e.fc
      | Out when !pb > 0 ->
          push { e with fbits = !pb; fc = e.fc + !pc };
          pb := 0;
          pc := 0
      | _ ->
          if !pb > 0 then (push (word !pb (!pc + flush)); pb := 0; pc := 0);
          push e)
    evs;
  if !pb > 0 then push (word !pb (!pc + flush));
  List.rev !out

type verdict = {
  ok : bool;
  pause : int; (* our clock: cycles paused *)
  why : string; (* the first miss *)
  slack : int; (* the tightest check's slack, cycles (negative: missed) *)
  tight : string; (* what that check is *)
  decision : (int * int) option; (* a miss right after a read: the ops after it, the cycles from the data to the due *)
  fin : int option * int * int; (* the end of its last bit time, the start of its last item, its last op's issue (the junction check) *)
}

(* The real port (tport.ml section 3).
   - A send item (a word of up to 16 bits, bits x P cycles; a pulse bit's
     symbol) is written by its op [pipe] after the op issues, once the item
     before it is current, and must be accepted [accept] before its start.
     The first starts [accept] after it is written; as the compiler does, a
     send holds its first items until 16 bits are ready (or its last word,
     or a read), so the port does not start on a short word.
   - A receive word: its data [sync] after its last read; the result must
     be taken by the next word's deposit (its last read). A word of a new
     size (or the first after this side's bits) is a new RX item, due
     [accept] before its first bit: queued by an op just after the port
     event before it, unless a branch on bits this transfer read comes
     between (a decision): then after that branch.
   - On a line we clock, the data port drives the clock itself (tport
     clock-out, on every class that drives: no clock port item), and a
     late item pauses the clock instead of failing.
   - A receive with a hunt: the port hunts (mode hs, on every class that
     reads a pin) when hw_hunt_ok holds, else a software hunt.
   - The line-code table (uio and lead only) depends on the placement,
     which the checker (a process, unplaced) does not have: pulses are
     costed as segment items, which bounds the table's cost too.
   - Pulse bits (pulses lines) are sends of one symbol each; for a receive,
     1-bit words started on the symbol's edge. *)
let sim_tport (x : xfer) (evs : fev list) g =
  let suffix = ref None in
  let p = max 1 (Option.value x.p ~default:1) in
  let a = Array.of_list evs in
  let n = Array.length a in
  (* our clock: the data port drives it (clock-out, every driving class):
     no clock port item per word *)
  let clock = 0 in
  let t = ref 0 and s0 = ref None and pos = ref 0 and pause = ref 0 and bad = ref None in
  let slack = ref max_int and tight = ref "" and decision = ref None in
  let last_start = ref min_int in (* the start of the item written last *)
  let prev_in = ref None in (* Some 0: after this side's bits; Some b: after b-bit receive words *)
  let t_prev = ref 0 in (* the issue of the port event before *)
  let held = ref [] in (* a send's first items, held: (pos, bits) *)
  let after_read = ref None in (* the data time of the last read, if no port word since *)
  let note what s = if s < !slack then (slack := s; tight := what) in
  let miss what late =
    if x.mode = Tours then (
      pause := !pause + late;
      s0 := Option.map (fun s -> s + late) !s0)
    else if !bad = None then bad := Some what
  in
  let next_in i =
    let rec go j = if j >= n then None else if a.(j).frx then Some a.(j).fbits else if a.(j).fk = In || a.(j).fk = Work then go (j + 1) else None in
    go (i + 1)
  in
  (* write an item due to start at [pos'] bits in *)
  let t_in = ref None in (* r4-fuzzfix D2: the issue of the last 1-bit receive word's IN *)
  let write ?after_in ~early ~ops pos' what =
    let s = Option.get !s0 in
    let start = s + (pos' * p) in
    let w0 = match after_in with Some ti -> ti + g + pipe | None -> if early then !t_prev + g + pipe else !t + pipe in
    let w = max w0 (!last_start + 1) in
    if not early then t := max !t (w - pipe);
    let due = start - accept in
    let sl = due - w in
    note what sl;
    (match !after_read with Some d when sl < 0 && !decision = None && not early -> decision := Some (ops, due - pipe - d) | _ -> ());
    if sl < 0 then miss (Printf.sprintf "%s is %d cycles late (an item is due %d cycles before its first bit)" what (-sl) accept) (-sl);
    last_start := Option.get !s0 + (pos' * p)
  in
  if x.recv then s0 := Some (pipe + accept);
  (match (x.mode, x.recv) with
  | Tpulses, false -> (
      match x.segs with
      | _ :: (_ :: _ as rest) ->
          let m = List.fold_left min max_int rest in
          note "a pulse symbol's later segment" (m - g);
          if m < g then bad := Some (Printf.sprintf "a pulse segment of %d cycles is shorter than an op's issue spacing (%d)" m g)
      | _ -> ())
  | _ -> ());
  Array.iteri
    (fun i e ->
      if !bad = None then (
        let c = e.fc + if (e.fk <> In || e.frx) && e.fbits > 0 then clock else 0 in
        t := !t + (c * g);
        match e.fk with
        | Work -> ()
        | Skip ->
            suffix := Some (!pos, e.fbits);
            pos := !pos + e.fbits
        | Late_read ->
            let first, bits = Option.get !suffix in
            let s = Option.get !s0 in
            suffix := None;
            t := max !t (s + ((first + bits - 1) * p) + x.sample + sync)
        | Out when e.fbits = 0 -> () (* work before a loop: no port item *)
        | Out | Soft | Drv when not e.frx ->
            let what = if e.fk = Drv then Printf.sprintf "pulse bit %d" !pos else Printf.sprintf "word %d (%d bits)" i e.fbits in
            (match !s0 with
            | None ->
                let next_reads = i + 1 < n && a.(i + 1).fk = In in
                (* lx-alpha: not a pulse bit (Drv): its segment items go one
                   ahead each, the lowering holds none (pr_a/p_sender) *)
                if e.fk <> Drv && !pos + e.fbits < fifo_start && i < n - 1 && not next_reads then held := (!pos, e.fbits, what) :: !held
                else (
                  s0 := Some (!t + pipe + accept);
                  match List.rev ((!pos, e.fbits, what) :: !held) with
                  | (_, _, _) :: rest ->
                      last_start := Option.get !s0;
                      List.iter (fun (q, _, w) -> write ~early:false ~ops:c q w) rest;
                      held := []
                  | [] -> ())
            | Some s when !pos = 0 -> last_start := max s (!t + pipe + accept)
            | Some _ -> write ~early:false ~ops:c !pos what);
            after_read := None;
            prev_in := Some 0;
            t_prev := !t;
            pos := !pos + e.fbits
        | In | Drv | Out | Soft ->
            let s = match !s0 with Some s -> s | None -> let s = !t + pipe + accept in s0 := Some s; s in
            let first = if e.frx then !pos else max 0 (!pos - e.fbits) in
            let lst = first + e.fbits - 1 in
            if e.frx then (
              (match !prev_in with
              | Some b when b <> e.fbits ->
                  let what =
                    if b = 0 then Printf.sprintf "receive word %d (%d bits, after this side's bits): its RX item" i e.fbits
                    else Printf.sprintf "receive word %d (%d bits, after %d-bit words): its RX item" i e.fbits b
                  in
                  (* r4-fuzzfix (fuzz D2): after a 1-bit word (its item
                     repeats) the lowering queues the item after that
                     word's IN, not before it (rx_item) *)
                  let after_in = match !t_in with Some ti when b = 1 && not e.fdec -> Some ti | _ -> None in
                  write ?after_in ~early:(not e.fdec) ~ops:c first what
              | _ -> ());
              prev_in := Some e.fbits;
              match next_in i with
              | Some nb ->
                  let s = Option.get !s0 in
                  let dl = s + ((lst + nb) * p) + x.sample + 1 in
                  let sl = dl - (!t + pipe) in
                  let what = Printf.sprintf "read %d (%d bits) before the next word (%d bits)" i e.fbits nb in
                  note what sl;
                  if sl < 0 then miss (Printf.sprintf "%s overruns by %d cycles" what (-sl)) (-sl)
              | None -> ());
            ignore s;
            let s = Option.get !s0 in
            let d = s + (lst * p) + x.sample + sync in
            t_prev := !t;
            t := max !t d;
            if e.frx then t_in := (if e.fbits = 1 then Some !t else None) (* r4-fuzzfix D2: the IN takes the word here *);
            after_read := Some d;
            if e.frx then pos := !pos + e.fbits))
    a;
  (* a send of fewer than 16 bits that never started: nothing is late *)
  match !bad with
  | Some why -> { ok = false; pause = !pause; why; slack = !slack; tight = !tight; decision = !decision; fin = (None, 0, 0) }
  | None ->
      let fin = (Option.map (fun s -> s + (!pos * p)) !s0, !last_start, !t) in
      { ok = true; pause = !pause; why = ""; slack = !slack; tight = !tight; decision = !decision; fin }

let simulate x evs g = sim_tport x evs g

type xresult = {
  x : xfer;
  slots : int option; (* the fewest slots with no miss (our clock: no pause); None: none does *)
  at_top : verdict; (* at the most slots *)
  steady : (int * int) option; (* a loop pass whose work does not fit its bits at the most slots: ops, bits *)
  max_p : int option; (* failing at top speed: the shortest bit time (cycles) that fits at the most slots *)
}

let events (x : xfer) = group_soft ~flush:x.flush (flat (List.rev x.trace))

(* The cycles from a transfer's start to its first item's write, at an
   issue gap of [g]: its setup's ops the trace leaves out and its events'
   ops up to the first item; a send (not pulses) may start on a delay
   (the lowering's fix_lead, when its first 16 bits are several items:
   ADDT, AT, a delay of 8 cycles an op of those items, and 3 ops more),
   its first item then. *)
let head ?(to_delay = false) (x : xfer) g =
  let evs = events x in
  let item e = e.fbits > 0 && match e.fk with Out | Soft -> not e.frx | Drv -> true | In -> e.frx | Skip | Late_read | Work -> false in
  let rec pre c = function [] -> (c, []) | e :: r -> if item e then (c, e :: r) else pre (c + e.fc) r in
  (* r4-fuzz3: after a wait, a hold or a drive (lead_budget) the lowering
     moves the send's plain work before the step: its setup's plain op
     (the port's configuration stays: it may not be idle) and the first
     item's work; its op is left *)
  (* (not a soft writer's first word: its bits' work runs in the bit
     subroutine, after the step) *)
  let soft = match List.find_opt (fun e -> e.fbits > 0) (flat (List.rev x.trace)) with Some e -> e.fk = Soft | None -> false in
  let lead = x.wake <> None && (not x.recv) && not soft in
  let s0 = if lead then x.setup - 1 else x.setup in
  let c0, rest = pre s0 evs in
  let rest = match rest with e :: r when lead && e.fk = Out && c0 = s0 -> { e with fc = min e.fc 1 } :: r | r -> r in
  match rest with
  | [] -> None
  | e :: _ when x.recv || x.mode = Tpulses -> Some ((c0 + e.fc) * g)
  (* r4-fuzz3: up to the start delay's ADDT/AT if the lowering has one
     (the lead: Barrel_time.wake_late's [upto], the same op) *)
  | e :: _ when to_delay -> Some ((c0 + e.fc) * g)
  | e :: _ as rest ->
      (* none if its first word is 16 bits and the lowering's is too (it
         may split an MSB-first value wider than 16 bits short word
         first); the delay's ops: up to 32 bits here *)
      let rec walk ops bits = function
        | e :: r -> let ops = ops + e.fc and bits = bits + e.fbits in if bits >= 32 then ops else walk ops bits r
        | [] -> ops
      in
      let ops = walk 0 0 rest in
      if (e.fbits >= 16 && not x.split_first) || x.packs_first || List.for_all (fun e' -> e'.fbits = 0) (List.tl rest) then Some ((c0 + e.fc) * g)
      else Some (max ((c0 + e.fc) * g) ((c0 * g) + 2 + (((ops + 2) * 8) + 8) + (3 * g)))

(* The junctions into [x] at an issue gap of [g] (compile/barrel_time.ml's
   [junction], in op counts): from each transfer [x0] it may follow on its
   port with no wait between, x0's last op (its simulation), the gap
   ([jgap]: a hold resumes its least cycles later and moves the due as
   much), x's setup (after a wait for the port to be idle if it may
   configure it) and its ops to its first item must get that item to the
   port [accept] before x0's end: the latest such lateness, if any is
   late. x0 missing at this gap counts as late. *)
let late_junction (x : xfer) g =
  List.fold_left
    (fun acc ((x0 : xfer), gl) ->
      let v0 = simulate x0 (events x0) g in
      let late =
        match (v0.fin, head x g) with
        | _ when not v0.ok -> Some max_int
        | (None, _, _), _ | _, None -> None
        (* r3-a: an armed receive (compile/barrel_time.ml's
           armed_junction): its first IN takes the word after x0's, held
           until the next word's last read *)
        | (Some t_end, _, t_last), Some h when x.armed <> None && x0.recv && x0.jport = x.jport ->
            if List.mem Jidle gl then None
            else
              let n = Option.get x.armed and p = max 1 (Option.value x.p ~default:1) in
              let bits = match List.find_opt (fun e -> e.fbits > 0 && e.fk = In && e.frx) (events x) with Some e -> e.fbits | None -> 1 in
              let t = ref t_last in
              List.iter (function Jops n -> t := !t + (n * g) | Jhold d -> t := !t + 2 + d | Jtxr | Jdrv _ | Jidle -> ()) gl;
              Some (!t + h + pipe - (t_end - p + x.sample + ((bits + n) * p) + 1))
        (* /r3-a *)
        | (Some t_end, last_start, t_last), Some h ->
            let cur = match (x0.mode, x0.recv, List.rev x0.segs) with Tpulses, false, s :: _ -> t_end - s | _ -> last_start in
            (* r3-a: a pulse bit's last segment OUT waits until the bit has
               started (its segments are items, one ahead each) *)
            let t_last = match (x0.mode, x0.recv) with Tpulses, false -> max t_last (last_start + 1 - pipe) | _ -> t_last in
            (* /r3-a *)
            let t = ref t_last and dead = ref t_end in
            let drv = ref false (* r3-a *) in
            List.iter
              (function
                | Jops n -> t := !t + (n * g)
                | Jtxr -> t := max !t (cur - pipe); drv := true
                (* r3-a *)
                | Jdrv pin -> if pin = x0.jport then (t := max !t (cur - pipe); drv := true)
                (* /r3-a *)
                | Jidle -> t := max !t (t_end + 1 - pipe)
                | Jhold d ->
                    t := !t + 2 + d;
                    dead := !dead + d)
              gl;
            if x.setup_idle then t := max !t (t_end + 1 - pipe);
            (* r3-a: after a held level, the first item is accepted once the
               DRV is current (x0's end) *)
            Some (max (!t + h + pipe) (if !drv then t_end + 1 else min_int) + accept - !dead - x.slack (* r4-fuzz3-c1 *))
            (* /r3-a *)
      in
      match (late, acc) with Some l, None when l > 0 -> Some l | Some l, Some a when l > a -> Some l | _ -> acc)
    None x.from

let fits x evs steady k =
  let g = gap k in
  let v = simulate x evs g in
  let v =
    match late_junction x g with
    | None -> v
    | Some late ->
        let what = "the first item after the transfer before on its port" in
        if x.mode = Tours && late < max_int then { v with pause = v.pause + late; why = (if v.why = "" then what ^ " (a pause)" else v.why) }
        else { v with ok = false; why = (if v.ok then Printf.sprintf "%s is %s late" what (if late = max_int then "(that one misses)" else string_of_int late ^ " cycles") else v.why); slack = min v.slack (if late = max_int then min_int else -late); tight = (if -late < v.slack then what else v.tight) }
  in
  (* r3-b2: after the wait for its edge: 1 + the cycles to its first item's write + the pipe *)
  let v =
    match (x.wake, head ~to_delay:true x g) with
    | Some d, Some h when 1 + h + pipe > d ->
        let late = 1 + h + pipe - d in
        let what = if x.recv then "its first item after the wait for its edge" else "its first item after the wait, hold or drive before it (the send starts as that step ends: within 3 bit times, at least 64 cycles)" in
        { v with ok = false; why = (if v.ok then Printf.sprintf "%s is %d cycles late" what late else v.why); slack = min v.slack (-late); tight = (if -late < v.slack then what else v.tight) }
    | _ -> v
  in
  (* /r3-b2 *)
  let p = max 1 (Option.value x.p ~default:1) in
  let bad_loop = List.find_opt (fun (c, b) -> b > 0 && c * g > b * p) steady in
  (v.ok && bad_loop = None && v.pause = 0, v, bad_loop)

(* the line at a longer bit time [p'] (the read point scaled with it) *)
let slower (x : xfer) p' =
  let p = max 1 (Option.value x.p ~default:1) in
  let scale (y : xfer) = match y.p with Some q -> { y with p = Some (q * p' / p); sample = y.sample * p' / p; segs = List.map (fun s -> s * p' / p) y.segs; from = [] } | None -> y in
  { x with p = Some p'; sample = x.sample * p' / p; segs = List.map (fun s -> s * p' / p) x.segs; from = List.map (fun (y, g) -> (scale y, g)) x.from }

let analyse (x : xfer) =
  let evs = events x in
  let steady = loops (List.rev x.trace) in
  let rec first k = if k > 8 then None else let ok, _, _ = fits x evs steady k in if ok then Some k else first (k + 1) in
  let slots = if x.p = None && evs <> [] then None else first 1 in
  let _, at_top, bad_loop = fits x evs steady 8 in
  let max_p =
    match (slots, x.p) with
    | None, Some p ->
        let ok p' = let o, _, _ = fits (slower x p') evs steady 8 in o in
        let hi = ref (2 * p) in
        while (not (ok !hi)) && !hi < 1 lsl 20 do hi := 2 * !hi done;
        if not (ok !hi) then None
        else
          let lo = ref p in
          (* ok hi, not ok lo *)
          while !hi - !lo > 1 do
            let mid = (!lo + !hi) / 2 in
            if ok mid then hi := mid else lo := mid
          done;
          Some !hi
    | _ -> None
  in
  { x; slots; at_top; steady = bad_loop; max_p }

(* ---------------- A process ---------------- *)

(* each transfer's [from]: its x_in with the machine states' entries
   followed back to the transfers before them (each state once), kept to
   the transfers on its port, the longest gap from each *)
let resolve_junctions st =
  let rec reach l seen =
    List.concat_map
      (fun (l', (src, g)) ->
        if l' <> l then []
        else
          let g = List.rev g in
          match src with
          | Jx x0 -> [ (x0, g) ]
          | Jl l2 -> if List.mem l2 seen then [] else List.map (fun (x0, g0) -> (x0, g0 @ g)) (reach l2 (l2 :: seen)))
      st.jedges
  in
  List.iter
    (fun x ->
      let all = List.concat_map (fun (src, g) -> match src with Jx x0 -> [ (x0, g) ] | Jl l -> List.map (fun (x0, g0) -> (x0, g0 @ g)) (reach l [ l ])) x.x_in in
      x.from <-
        List.fold_left
          (fun acc (x0, g) ->
            if x0.jport <> x.jport || x.jport < 0 then acc
            else
              match List.partition (fun (y, _) -> y == x0) acc with
              | [], _ -> acc @ [ (x0, g) ]
              | (_, g') :: _, rest -> if jlen g' >= jlen g then acc else rest @ [ (x0, g) ])
          [] all;
      x.x_in <- [])
    st.xfers

(* a condition entry as the image builder takes it (Barrel_layout.cond):
   [c_low] needs entries 0-3; [c_owned] its thread clears its fired bit
   or counter or writes its thr (never shared) *)
type centry = { ce : Cond_net.entry; c_low : bool; c_owned : bool }

type built = {
  b_xfers : xfer list;
  b_words : int; (* program words, ISA A *)
  b_ports : int; (* pins: one port each *)
  b_clocks : int; (* clocks we drive *)
  b_watches : int; (* condition entries (Cond_net) *)
  b_low : int; (* of those, with a counter or a net: entries 0-3 *)
  b_sflags : int;
  b_ons : int; (* ~on entries armed at once, at most *)
  b_issues : string list; (* the timing guards' rules a line breaks; conditions the condition unit cannot watch *)
  b_conds : centry list; (* the condition entries, Cond_net's order *)
  b_aslots : int; (* lx-timing: the slots the anchors' and min_gap checks need *)
}

(* The image builder's sharing of condition entries over a board's
   threads (compile/barrel_image.ml, cond_pos): an entry no thread owns is
   shared by threads whose entries have the same sources (a pin by its
   placement, [phys]; a soft flag is its thread's own; an entry source by
   where that entry went), LUT, mode, thr and tick. Gives the chip's
   entries and, of those, the ones needing 0-3. *)
let shared_conds (threads : ((int -> string) * centry list) list) =
  let all = ref [] (* (key option: None when owned, low) *) in
  List.iteri
    (fun ti (phys, cs) ->
      let emap = Array.make (List.length cs) 0 in
      List.iteri
        (fun k c ->
          let src = function
            | Cond_net.Pin (p : pin) -> "p" ^ phys p.pin_id
            | Flag v -> Printf.sprintf "f%d.%d" ti v
            | Ent j -> Printf.sprintf "e%d" (if j < k then emap.(j) else -1 - j)
            | Zero -> "z"
          in
          let e = c.ce in
          let key =
            if c.c_owned then None
            else Some (src e.a, src e.b, e.lut, e.mode = Cond_net.Held, (match e.thr with Static n -> n | Runtime _ -> -1), e.tick)
          in
          let rec find i = function [] -> None | (k', _) :: r -> if key <> None && k' = key then Some i else find (i + 1) r in
          match find 0 !all with
          | Some i ->
              all := List.mapi (fun j (k', l) -> if j = i then (k', l || c.c_low) else (k', l)) !all;
              emap.(k) <- i
          | None ->
              all := !all @ [ (key, c.c_low) ];
              emap.(k) <- List.length !all - 1)
        cs)
    threads;
  (List.length !all, List.length (List.filter snd !all))

let build name (p : process) =
  (* lx-alpha *)
  let p = lx_preload p (* lx-clock *) in
  let p = lx_symbols p in
  let refusal = lx_symbols_refusal p in
  (* /lx-alpha *)
  let st =
    { acc = 0; words = 0; cur = None; last = None; xfers = []; softs = []; pending = []; cn = Cond_net.create (); ons = 0; max_ons = 0; ports = []; clocks = [];
      issues = []; name; dec = false; got = []; unpaired = unpaired_channels p; pend = []; jedges = []; known = []; pinned_rt = []; armed_pins = [] (* r3-a *); labels = 0; jstates = [];
      lx_anc = []; lx_gotos = []; lx_defer = []; lx_aslots = 1; lx_late = []; lx_keys = lx_keys_of p (* lx-timing *); conf_words = [] (* lx-clock *) }
  in
  (try Cond_net.prescan st.cn p with Cond_net.Unsupported m -> st.issues <- st.issues @ [ m ]);
  Option.iter (fun m -> st.issues <- st.issues @ [ name ^ ": " ^ m ]) refusal (* lx-alpha *);
  List.iter
    (fun (t : transaction) ->
      st.last <- None;
      st.pend <- [];
      st.known <- [];
      open_sends := 0;
      steps st t.body;
      (* the DONE, after a PABORT of each receive left running *)
      st.words <- st.words + 1 + List.length st.ports;
      st.pend <- [])
    p.transactions;
  let rec drain () = match st.pending with [] -> () | f :: rest -> st.pending <- rest; st.pend <- []; st.lx_anc <- [] (* lx-timing *); f (); st.pend <- []; drain () in
  drain ();
  resolve_junctions st;
  { b_xfers = List.rev st.xfers; b_words = st.words; b_ports = List.length st.ports; b_clocks = List.length st.clocks; b_watches = Cond_net.size st.cn;
    b_aslots = st.lx_aslots (* lx-timing *);
    b_low = List.length (Cond_net.lows st.cn); b_sflags = List.length st.cn.flags; b_ons = st.max_ons; b_issues = st.issues;
    b_conds =
      List.mapi
        (fun k (e : Cond_net.entry) ->
          { ce = e; c_low = Cond_net.low st.cn k; c_owned = List.mem k st.cn.fired || e.restarts <> [] || (match e.thr with Runtime _ -> true | Static _ -> false) })
        st.cn.es }

let mode_name = function Tperiod -> "period" | Tours -> "our clock" | Ttheirs -> "their clock" | Tpulses -> "pulses"

(* the ops after a read, the cycles from its data to the due: the slots
   that would make it (a gap of g), if any *)
let slots_for ~ops ~room =
  if ops <= 0 then None
  else
    let g = room / ops in
    let rec first k = if k > 8 then None else if issue_gap k <= g then Some k else first (k + 1) in
    first 1

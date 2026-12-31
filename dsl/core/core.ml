(* The core: what a protocol program is (docs/arch.md section 2). Types
   here; the semantics is executable and has one definition each:

   - expressions: [Core_eval.Make (C : Comb.S)]: 16-bit words, the ALU's
     operators (hw/src/bisa_sem.ml's), used over Bits by the interpreter,
     over Smt_comb by the validator;
   - a port (one pin under a coder): [Port_spec.Make (C)] (hw/src/port_spec.ml),
     the timed port's contract (hw/src/tport.ml sections 2-3): its rules
     and timer (the proofs' ghost and the ISA provers use them) and a
     pure next-state function:
     the item queue, the timer (a, b, tick), the clock in / out, the coder
     step ([Linecoder.Step], hw/coder), the flags, the pin. The RTL port
     is proved to refine it (formal); the interpreter steps it over Bits;
   - a condition entry: [Cond_spec.Make (C)] (hw/src/cond.ml's contract);
   - a thread (the statements below) and the chip (threads, ports, conds,
     channels, host): [Core_interp], cycle by cycle; its thread rules are
     [Core_interp.Make (D)], over a domain that owns the blocking
     statements (the validator's symbolic one too);
   - the timing freedom the target has: [Window] (this file, below): the
     one definition the interpreter (it takes the earliest point), the
     certifying validator (it proves the target lands inside) and the e2e
     comparator (it checks the RTL's pins against it) all use.

   ==== Semantics ====

   Time is in chip cycles (60 MHz). Each thread runs its statements in
   ZERO time, except the blocking ones, which end in the cycle their event
   happens: Put on a port whose queue is full, Get with no result, Wait,
   Pop on an empty / Push on a full channel, Config on a busy port; a Get
   ends (takes its result) anywhere in Window.take from the cycle it may.
   [now] is the cycle the last blocking statement ended.

   Pins change only through ports, and are seen only through ports and
   condition entries, with the chip's fixed pin delays (Port_spec: an
   event in cycle c is on the pad at c + 1; a read in cycle r sees the pad
   at r - 2). A port is a queue of items (one running, one queued) on one
   pin under its coder (Config). Each item starts:
   - [queue]: at the end of the item before it, if that one has not ended
     when this one is put. An item queued behind a repeating read word
     with an [until] end starts at that end (the gated-segment rule).
   - from idle: at the window [now + 3, +inf) (Window.start); exactly at
     t with [Put ... (Some t)]; or at the coder's start event ([start_on]
     edge, [hunt] pattern) after it.
   - [start_on] acts on every read word the port runs, not only one from
     idle: each repeat, and a read word queued behind another item, waits
     for its edge too (Port_spec: after a read word from the cycle after
     its last read; after a sent word or a Seg from that item's end).
   - on a [Clock_out] line, an item that comes after the one before it
     ended (not [last]) pauses the clock: it starts in
     [end, end + stretch] (Window.paused); [stretch = None] is unbounded.
     On any other line that is an underrun (flag under), unless [last].
   A Word ends after its n bits (and the constant cells its code adds); a
   repeating Word ([rep]) at its [until] end or when something is queued;
   a Seg after [len] cycles ([len = 0]: when the next item starts; its
   level holds). A read Word's bits are the port's result; Get takes
   results in order; one not taken (the Get's end, Window.take) before
   the next is deposited is an overrun (flag over; the new one is dropped). Port flags: under, over,
   mis (readback, or a code violation), lost (arbitration lost: the word
   goes on as a read, the queued item is dropped), late (an [At] the port
   could not meet). End does not reset ports: their last levels hold.

   Condition entries are configured with the program (like code): two
   sources (pin, another entry, a soft flag) and their previous values
   through a LUT, then a mode (plain, held for t cycles, count, count to
   n). [Fired c] is its rise, sticky until [Abort (Cond c)]; [Level c] its
   value. A [Held t] past 4095 cycles counts in the entry's tick (16 or
   256): a t that is not a multiple of it never fires, and nothing
   refuses it today (W9, S.BUS).

   Wait blocks until one of its events holds (the first listed that holds wins); a deadline ends it on the
   timeout path: [Within d] is the window [now + d, +inf), [At_t r] the
   exact cycle in r (mod 2^16) within [now, now + 2^15) (Window.at_t:
   the RTL's signed compare; a T past or further ahead is reached at
   once). On arms preemption (at most the package's
   [on_entries]; [On []] disarms): when an armed event happens (or already holds
   as it is armed: it acts at once, before the next statement; fuzz.md
   F4), the entry disarms (a level fires once), the running statement is cut off in that cycle (items already
   put stay, unless the handler aborts them; a result already deposited
   stays for the handler's Get) and control goes to the label. Goto is the
   only loop; each loop passes a blocking statement. End ends the
   transaction (Done, or Fail e).

   Time values are 16 bits, mod 2^16 ([Stamp], [At_t]). [Stamp r] is a
   cycle >= now (a window: the target takes its own; what is timed from
   it with [At_t] is exact). Exact times of edges the chip sees come from
   a port in [Edges] timing: its results are the edges' cycles.

   Rules settled by the prototype (r5-interp, r5-lower):
   - an item's start is its first level on the pad: from idle the window
     is [now + 3, +inf) (E_change at now + 2, Port_spec); [At t] puts it
     there exactly, and needs t - now in Window.at (5..4098; else flag
     late);
   - a pin is at its line's idle level from load: the first Config of a
     pin, before any blocking statement of the entry block, is the
     image's (load time: [Load], below), and every Config puts the pin
     at its idle level in the next cycle;
   - a hunting word's pattern [v] is in the word's own bit order (as a
     sent word: first on the wire per [msb]); its result is the cells
     read after the pattern, not the pattern;
   - [Crc] is the barrel's CRC op (Bisa_sem): one definition; the
     register holds its form (msb: top-aligned; lsb: reflected low); a
     width over 16 takes a register pair (lo, Some hi), the op's 32-bit
     state hi : lo, and no other width does;
   - a port has one edge selection: [start_on], [resync] and [Edges]
     must agree; Clock_in samples one edge;
   - a Rate phase is exact up to 4095 cycles, or a multiple of 16 up
     to 65520, or of 256 up to 1048320 (the port's tick); others are
     refused, not rounded. A Seg length is exact up to 65535 (the
     compiler chains segments of at most 4095); a run-time one is
     bounded by its range (its registers' widths, its constants), which
     must lie within 0..4095;
   - a coder starts each item from idle with its line's idle level
     (coder.idle; Released is High, the pull-up), as tport does; an
     inverted code (Linecoder.inverted) does not complement the idle:
     the pin idles at coder.idle as given;
   - blocks fall through to the next; in one cycle a Wait's event wins
     over its deadline; port flags clear only by Abort;
   - a port holds 2 items and 1 result, uncoupled: a Put never waits on
     an unread result (F8, docs/arch.md 7b; Port_spec [f8], the
     interpreter's and tport 5's: its result register);
   - until count (fit.md until_odd): a repeating read word ended by its
     [until] after k >= 1 of its n bits deposits a result: the word
     whose bits after the k-th (in wire order) are 1, 0, 0, ... So a Get
     of n bits shows k: LSB first, the k bits are the top k and the 1 is
     bit n - 1 - k; MSB first, the k bits are the low k and the 1 is bit
     k (a word that had all n bits deposits them, with the 1 just past
     its n bits when n < 16). k = 0 deposits nothing. No field: the port's
     accumulator starts each word of an until line as 1 0 0 ...;
   - lanes (a coder's [lanes], 3 more pins): a cell is 4 bits, the pin
     its bit 0 and the lanes bits 1..3; words go most significant nibble
     first ([msb], n a multiple of 4: the value's top nibble first; a
     result's n bits as read, first at the top); NRZ, plain or Clock_out
     timing; no od, hunt, until, start_on, resync, check or raw.
   - a second rate pair (Rate's [alt], version 2; tport 7, Port_spec.pair):
     a Word with [alt] runs at (a2, b2), the others at (a, b). An item's
     pair is fixed when it becomes the running item: behind the item
     before (at its last read) it is its [alt] and, with [on_one]: behind
     an alt Word that Word's pair, behind any other only if that last
     read read a 1 (CAN FD's BRS: a receiver learns the switch at that
     bit; a frame without BRS stays at (a, b)); from idle its [alt] (not
     with [on_one]). The phase from the item before's last
     read to the new item's first change is already the new pair's b: the
     switch is at that read's sample point. A resync re-times with the
     running item's a. An alt Word needs a Rate with [alt];
   - an idle that follows (a coder's [follow], version 2; tport 7 ifol):
     while no item runs (none queued, none running, not in a Seg) the pin
     is driven at the entry's level, as a Seg Follow's: its LUT output
     each cycle, a cycle later on the pad (Core.net_ok: a Plain entry;
     the chip's net 3, one follow entry a process). The idle must be Low
     or High (driven). From a load-time Config (Core.Load) the pin
     follows from load: a copy with no thread spent;
   - a shadow word (version 2; tport 7): a Word with [drive = false] and
     [check = Mon] (no rep, not on a hunt): the coder runs it as a sent
     word (its cells, stuff bits included, are the expected levels), the
     pin is not driven, each read sets mis if the line differs from the
     expected level, and with [read] its reads are its result (as a
     sent word's readback). TDC by composition: on the rx pin's port of
     a tx / rx pair, re-timed by its resync, its sample point is the
     secondary one.

   What is NOT in the semantics: costs, slots, registers, ISA, which port
   a pin uses. The target's only freedom is the windows (Window); the
   validator proves the compiled program lands inside them. *)

type level = Low | High | Released
type edge = Rise | Fall | Both

type reg = { r_name : string; r_id : int; r_width : int (* 1..16 *); r_kind : [ `Var | `Param | `Result | `Flag ] (* Flag: 1 bit, also a cond source *) }
type chan = { c_name : string; c_id : int; to_host : bool; depth : int (* 16-bit words *) }
type pin = { p_name : string; p_id : int }
type table = { t_name : string; t_id : int; t_len : int; t_init : int array option }

(* ---- condition entries ---- *)
type src = Spin of pin | Sentry of int | Sflag of reg
(* the entry's contract (hw/src/cond_spec.ml), and its modes *)
module Cond_spec = Js_asic.Cond_spec

type cmode = Cond_spec.cmode = Plain | Held of int (* cycles high before it is *) | Count (* rises counted *) | Count_to of int
type cond = { k : int; a : src; b : src option; lut : int (* 16 bits over b' b a' a *); mode : cmode }

type event =
  | Fired of cond (* its rise (sticky) *)
  | Level of cond (* it is high *)
  | Taken of pin (* the port took the queued item: there is room *)
  | Result of pin (* the port holds a result *)
  | Flag of pin (* a sticky port flag is set *)
  | Data of chan
  | Room of chan

(* ---- expressions: 16-bit words ---- *)
type op2 = Add | Sub | And | Or | Xor | Andn | Shl | Shr | Eq | Ne | Ltu | Geu

type expr =
  | K of int
  | R of reg
  | Op of op2 * expr * expr
  | Ext of expr * int * int (* value, lsb, length *)
  | Par of expr (* xor of the bits *)
  | Rev of expr * int (* the low n bits reversed *)
  | Idx of table * expr
  | Pin of pin (* its level as a port reads it *)
  | Ev of event (* an event's level now *)

(* ---- the coder: a port's configuration ---- *)
(* the second pair (rules settled, above): a Word with [alt] runs at it;
   [on_one]: behind a Word without, only after a 1 read (CAN FD's BRS) *)
type rate_alt = { a2 : expr; b2 : expr; on_one : bool }

type timing =
  | Rate of { a : expr; b : expr; alt : rate_alt option } (* a bit: change, read a later, the next change b later *)
  | Clock_in of { clock : pin; sample : edge; hold : int (* the change comes hold after the other edge *) }
  | Clock_out of { clock : pin; a : expr; b : expr (* as Rate's: the phase from a change to the read, the read to the next change *); cpol : bool; cpha : bool; od_clock : bool; stretch : int option (* the most a pause may add; None: any *) }
  | Edges of edge (* no items: each selected edge's cycle is a result *)

type coder = {
  timing : timing;
  code : Linecoder.t; (* the bits' cells and back (hw/coder): nrz, manchester, usb, can, ... *)
  od : bool;
  idle : level;
  msb : bool; (* words go MSB first *)
  start_on : edge option; (* every read word (each repeat, one queued behind another item, one from idle) starts at this edge *)
  resync : edge option; (* these edges re-time the bit *)
  hunt : bool; (* a read word from idle first finds its own value; its result is the cells after it *)
  read_from : pin option; (* reads sample this pin (a tx / rx pair in lockstep) *)
  until : cond option; (* a repeating read word ends when the entry is high (a Plain entry: [net_ok]) *)
  lanes : pin list; (* [] or 3 more pins: 4 bits a cell (rules settled, above) *)
  follow : cond option; (* the idle level follows this entry (rules settled, above; version 2) *)
}

(* an entry a port reads as its net (a coder's [until], a Seg [Follow]):
   the chip's nets are the entries' LUT outputs, before their modes
   (bchip.ml), so a net is the entry's level only when it is Plain; a
   held or counting entry is refused there (Core_interp, core_lower) *)
let net_ok (c : cond) = c.mode = Plain

(* ---- port items ---- *)
type item =
  | Word of {
      v : expr; (* sent; a hunting read word's pattern *)
      n : expr; (* 1..16 bits *)
      drive : bool;
      read : bool;
      check : [ `No | `Mon | `Arb ];
      rep : bool;
      last : bool; (* the port may go idle after it *)
      raw : bool; (* cells, not bits: the code is bypassed (flags, violations) *)
      alt : bool; (* at the coder's second rate pair (Rate's [alt]) *)
    }
  | Seg of { level : [ `Low | `High | `Released | `Follow of cond ]; len : expr (* 0: until the next item *) }

type time = At_t of reg | Within of int
type label = string

type stmt =
  | Set of reg * expr
  | Store of table * expr * expr
  | Crc of reg * reg option * crc * expr * int
    (* reg := the CRC step over the low n bits; width > 16: Some hi, the
       state's high half (hi : reg, a register pair: the barrel's wide CRC,
       C11) *)
  | If of expr * stmt list * stmt list
  | Goto of label
  | Config of pin * coder (* blocks while the port is busy *)
  | Put of pin * item * reg option (* Some t: starts exactly at t *)
  | Get of pin * reg * int (* the oldest result, an n-bit read *)
  | Abort of [ `Port of pin | `Cond of cond ] (* a port: drops its items, result and flags *)
  | Wait of (event * label option) list * (time * label option) option
  | On of (event * label) list
  | Push of chan * expr
  | Pop of chan * reg
  | Stamp of reg (* a cycle >= now *)
  | End of int option

and crc = { width : int; poly : int; lsb : bool }

type block = { name : label; body : stmt list }
type transaction = { tr_name : string; blocks : block list (* the first is the entry *) }

type process = {
  pr_name : string;
  regs : reg list;
  chans : chan list;
  pins : (pin * [ `In | `Out | `Od | `Io ]) list;
  conds : cond list;
  tables : table list;
  transactions : transaction list;
}

(* 2 (r5 W3d): Rate's [alt] (a second rate pair), Word's [alt]; the
   shadow word (drive false, check Mon) has its meaning; a coder's
   [follow] (tport 7) *)
let version = 2

(* ==== Window: the target's timing freedom (the one definition) ==== *)
module Window = struct
  (* where an item put at [now] on an idle port may start (its first level on the pad) *)
  let start_lat = Chip_pkg.Pkg.port_start (* 3: the first level on the pad *)
  let start ~now = (now + start_lat, max_int)

  (* the T a [Put ... (Some t)] may name: exact there if t - now is in
     this window (Pkg.at_min..at_max, 5..4098; else the port's flag late).
     The reference's now is the Put's; the target's is its AT's write (W),
     later by the code between its TIME and its AT: the schedule check
     (core_time.ml) holds that code to this same window from the TIME's
     own cycle, so a margin the chip cannot meet at the slots it has is a
     refusal, not a late item *)
  let at ~now = (now + Chip_pkg.Pkg.at_min, now + Chip_pkg.Pkg.at_max)

  (* where a Get may end (its take of the result), the earliest cycle it
     may being [now] (the result valid, or the Get's now if later): up to
     [lag] later (the target's IN behind the code the reference runs in
     zero time): the image's, the longest the schedule check finds at its
     slot count (compile/core/core_time.ml, Issue_rule's grid; at most
     Pkg.take_lag, the chip-wide bound and the default). The take is the
     overrun's reference point: a deposit before the take overruns, so one
     inside the window may or may not. The interpreter takes at [now]
     (CORE_TAKE=late: at the window's end) *)
  let take ?(lag = Chip_pkg.Pkg.take_lag) ~now () = (now, now + lag)

  (* a paused clock's next item, the one before ended at [fin] *)
  let paused ~fin ~stretch = (fin, match stretch with None -> max_int | Some m -> fin + m)

  (* where an [Abort (`Port p)] that cuts a running item driving the pin
     (a tx word, a segment) takes effect on the pin: the reference at now;
     the target's STOP when its PABORT is written. At the earliest that is
     the op right behind the WAIT that ended at now: the WAIT's wake (a
     control op holds the thread's next issue: Issue_rule's separation
     after it, 3) plus the PABORT's port pipe (Pkg.port_pipe, 4), so the
     least slack is [abort_slack] = 7, met by a PABORT right after its
     WAIT at 8 slots (the lowering puts a block's leading Abort right
     after the WAIT that jumps there). Code the reference runs in zero
     time between the event and the Abort (a decision on a Get's word,
     an error count: can, modbus, lin) delays it more: as for
     Window.take, the window is [lag] long, the image's (the longest the
     schedule check finds at its slot count, compile/core/core_time.ml
     [abort_cut]; at least abort_slack, at most Pkg.take_lag, the bound
     and the default). The validator holds the STOP to it (its
     obligation), the e2e comparator takes it as the edge tolerance of a
     pin the instance aborts (e2e/rules/e2e_rules.ml). A read's STOP is
     not seen: its results and flags are dropped on both sides *)
  let wake = Chip_pkg.Issue_rule.(Int.separation { Track.plain with control = true } Track.plain)
  let abort_slack = wake + Chip_pkg.Pkg.port_pipe
  let abort ?(lag = abort_slack) ~now () = (now, now + max abort_slack lag)

  (* an exact deadline [At_t r] armed at [now]: T is reached in the
     first cycle from now where the ISA's compare holds
     (Bisa_sem.t_reached: time - T as a signed 16-bit difference >= 0;
     the one definition, imported over Ibits): at now + d, d = (r - now)
     mod 2^16, when d <= 2^15, else at once (a T already past). [at_t_ok]
     says whether r is in [now, now + 2^15) (Core_interp flags one
     outside, the schedule check refuses a T that can be: at_t_span) *)
  let at_t_span = 0x8000
  module Tr = Js_asic.Bisa_sem.Make (Ibits)
  let reached ~time r = Ibits.to_bool (Tr.t_reached ~time:(Ibits.of_int ~width:16 time) ~t:(Ibits.of_int ~width:16 r))
  let at_t_ok ~now r = (r - now) land 0xFFFF < at_t_span
  let at_t ~now r = if reached ~time:now r then now else now + ((r - now) land 0xFFFF)

  (* a deadline [Within d] *)
  let within ~now d = (now + d, max_int)
  let inside (lo, hi) t = lo <= t && t <= hi

  (* the e2e check of a clock we drive: each interval of the RTL [got]
     against the reference [want] may only stretch, by at most [stretch]
     ([edge] cycles of slack either way); the stretch is returned *)
  let interval ~edge ~stretch ~want ~got =
    let s = got - want in
    if s < -edge then Error (Printf.sprintf "interval %d < %d" got want)
    else match stretch with Some m when s > m + edge -> Error (Printf.sprintf "stretch %d > %d" s m) | _ -> Ok (max 0 s)
end

(* ==== Load: the load-time Configs (the one definition) ====
   The rule "a pin is at its line's idle level from load": the first
   Config of a pin before any blocking statement of a transaction's entry
   block is the image's. [prefix b]: the entry block's leading statements
   that cannot block (Set, Store, Crc, Stamp, Abort, On, an If whose
   branches are such statements, and Config, which cannot block at load:
   every port is idle). [configs pr]: per pin, the first such Config, the
   transactions in order (the first transaction's wins: the image has one
   load). Only the coder's idle level and drive (idle, od) are load time:
   its timing is evaluated when the Config runs (params are written after
   the load). *)
module Load = struct
  let rec quiet = function
    | Set _ | Store _ | Crc _ | Stamp _ | Abort _ | On _ -> true
    | If (_, a, b) -> List.for_all quiet_nc a && List.for_all quiet_nc b
    | Config _ -> true
    | Goto _ | Put _ | Get _ | Wait _ | Push _ | Pop _ | End _ -> false

  and quiet_nc s = (match s with Config _ -> false | _ -> true) && quiet s

  let prefix (b : block) =
    let rec go acc = function s :: rest when quiet s -> go (s :: acc) rest | _ -> List.rev acc in
    go [] b.body

  let configs (pr : process) =
    List.fold_left
      (fun acc (t : transaction) ->
        match t.blocks with
        | [] -> acc
        | b :: _ ->
            List.fold_left
              (fun acc s -> match s with Config (p, c) when not (List.exists (fun ((q : pin), _) -> q.p_id = p.p_id) acc) -> acc @ [ (p, c) ] | _ -> acc)
              acc (prefix b))
      [] pr.transactions
end

(* ==== Host: wide host values (the one definition) ====
   Registers are 16 bits; a host value of more (a 32-bit param, result)
   is several registers, word k (bits 16k up) named [name#k] (k >= 1),
   word 0 [name]: the host writes and reads the value whole, the words
   are where the image's page has them (the old process's reg, word k).
   A channel element wider than 16 bits is that many words in the ring,
   low word first, as the host pushes and pops them. *)
module Host = struct
  (* a register's host name and word *)
  let word name =
    match String.rindex_opt name '#' with
    | Some i -> (match int_of_string_opt (String.sub name (i + 1) (String.length name - i - 1)) with Some k when k >= 1 -> (String.sub name 0 i, k) | _ -> (name, 0))
    | None -> (name, 0)

  let name base k = if k = 0 then base else Printf.sprintf "%s#%d" base k
  let words width = (width + 15) / 16
end

(* ==== Wiring: one driver a pin (the one definition) ====
   A chip pin is one port (bchip: no pin_share), so at most one instance
   of a program may drive it: two instances placing a pin with a driving
   direction (Out, Od, Io) are refused, whatever their programs do (W7e's
   push_pull). Several may read it (In). A bus of two nodes is two pins
   tied on the board (a wired-AND outside the chip). [placed] is each
   instance's name, its process and where it places a pin (a chip pin's
   key). [shared_drive]: the first pin two of them drive, and those
   instances; [driver]: a pin's one driver. *)
module Wiring = struct
  let drives = function `In -> false | `Out | `Od | `Io -> true

  (* each chip pin (key) [uses] names: its instances (in [placed]'s order) *)
  let users uses (placed : (string * process * (pin -> 'k option)) list) =
    let tbl = Hashtbl.create 16 in
    List.iter
      (fun (name, pr, at) ->
        List.iter
          (fun p -> match at p with Some k -> (match Hashtbl.find_opt tbl k with Some l when List.mem name l -> () | l -> Hashtbl.replace tbl k (name :: Option.value ~default:[] l)) | None -> ())
          (uses pr))
      placed;
    tbl

  (* the first chip pin that two instances' [uses] name, and those instances *)
  let shared uses placed =
    Hashtbl.fold (fun k names acc -> match (acc, names) with None, _ :: _ :: _ -> Some (k, List.rev names) | _ -> acc) (users uses placed) None

  let drive_pins pr = List.filter_map (fun (p, dir) -> if drives dir then Some p else None) pr.pins
  let shared_drive placed = shared drive_pins placed

  (* a pin's one driver (what the pin shows: Core_interp's outputs), None
     when no instance drives it *)
  let driver placed = let tbl = users drive_pins placed in fun k -> match Hashtbl.find_opt tbl k with Some [ n ] -> Some n | _ -> None

  (* One port user a pin (W5d, from dali): a chip pin is one port, so at
     most one instance may use it as a port (Config, Put, Get, Abort of
     the port; a Clock_out's clock pin; a coder's lanes). Two such users
     would share its items, results and aborts on the chip (dali's
     controller and monitor on dali_rx). Readers through condition
     entries ([Spin]), a coder's [read_from] and [Pin] are not port users:
     several may read a pin. *)
  let port_pins pr =
    let acc = ref [] in
    let add p = if not (List.memq p !acc) && not (List.exists (fun q -> q.p_id = p.p_id) !acc) then acc := p :: !acc in
    let coder (c : coder) = List.iter add c.lanes; match c.timing with Clock_out { clock; _ } -> add clock | _ -> () in
    let rec stmt = function
      | Config (p, c) -> add p; coder c
      | Put (p, _, _) | Get (p, _, _) | Abort (`Port p) -> add p
      | If (_, a, b) -> List.iter stmt a; List.iter stmt b
      | _ -> ()
    in
    List.iter (fun t -> List.iter (fun b -> List.iter stmt b.body) t.blocks) pr.transactions;
    List.rev !acc

  let shared_port placed = shared port_pins placed
end

(* IR (dsl/src/ir.ml) into barrel ops (hw/src/bisa.ml), one instance.

   Storage: params, results and most vars live in the thread's data page
   (one 16-bit word per 16 bits; a 1-bit value is a word of 0 or 1); the
   most used var words are promoted to registers, the rest of r0..r7 are
   temps and the state of the frame being lowered (Barrel.instance retries
   with fewer promoted words when the temps run out).

   Ports (hw/src/tport.ml, the spec of record; bisa.ml section 2): one
   port per pin, chip numbering (Bisa.port_of_pin). A port holds one item
   (a word of <= 16 bits or a segment) and one ahead:
   - a send: one TX item (OUT tx) per word; bits the line reads in a send
     (into, by_receiver, the early clock) are keep items on the same port
     (on a line with separate tx and rx pins the tx port reads the rx pin
     through a chip net: extended config register 0, rnet);
   - a receive: RX items (OUT keep rep) of the word size; a word of a new
     size is a new item, written before the IN of the word before it;
     the receive ends with PABORT unless the line goes on;
   - our clock: the data port drives its clock pin itself (clock-out,
     extended register 1) or, with clock-out off (JS_BARREL_CO=0), a
     clock port on the clock pin sends one Manchester word per data word
     and the data port is clocked by the clock pin's net;
   - each port is configured (PCFG mode, a, b, extended) before a
     transfer that needs another configuration than it has on every path.
   Frames: a frame's bits go through the port as OUT/IN words of <= 16
   bits (constants merged); per-bit work the port does not do is software:
   - stuffed regions: putbits / getbits subroutines, one bit a loop pass,
     a sentinel bit in the accumulators;
   - NRZI: per port word (a prefix xor); per bit inside getbits;
   - chars: start, parity and stop built or checked per character; the
     RX item repeats and re-arms on each start bit (mode es);
   - hunt: 1-bit RX words, shifted and compared in software;
   - pulses: a segment item (LDI, OUT seg) per segment; a receive reads a
     1-bit word started on the symbol's edge (mode es).
   CRC: CRC ops on the data before stuffing, framing and coding.

   Timing: every op is also appended to the worst path since the last
   port event; each port event records it (Barrel_time checks the slots). *)
open Protodsl
open Ir
module B = Js_asic.Bisa
module C = Barrel_code
module T = Target

exception Out_of_regs of string

let unsupported = T.unsupported

(* IR version 2 (docs/studies/lang-ext.md): a construct not lowered yet.
   [lower] refuses a process with any construct outside
   Barrel_model.lowered_exts first (Barrel_model.unlowered); these are the
   nodes' places in the lowering, each group's to fill. *)
let lx_refuse what = unsupported "barrel: %s is not lowered yet (docs/studies/lang-ext.md)" what

(* ---------------- Timing trace ---------------- *)

type ev_kind =
  | Ev_out
  | Ev_in
  | Ev_soft (* a bit into a software accumulator *)
  | Ev_drv (* a timed pulse bit *)
  | Ev_skip (* the receive split: [bits] left in the RX FIFO, read later *)
  | Ev_late (* the read of the oldest skipped bits (bits 0) *)
  | Ev_cap (* a keep item in a send (its result is read by a later IN, oldest first) *)
  | Ev_item (* a receive's RX item for a word of a new size (bits: that size) *)
  | Ev_at (* a send's start delay (ADDT now + bits, AT): its first item starts then *)
  | Ev_rd (* a send's IN: the oldest keep word's result (Ev_in: a receive's next word) *)
  | Ev_ops (* no port item: ops on the path before the next event (a bit subroutine's call, between its calls) *)

type ev = { kind : ev_kind; bits : int; pre : B.op list (* the worst path's ops since the event before, this one's included *) }
type tl = Ev of ev | Loop of { body : tl list; iters : int option }

type tmode = Tperiod | Tours | Ttheirs | Tsoft

(* The work between two transfers on one port (Barrel_time's junction
   check): the ops on the worst path from the earlier one's last event to
   the later one's start, in order, with the holds among them (a hold's
   least cycles: the DSL times it from the end of the transfer before). *)
type gap =
  | Gop of B.op
  | Ghold of int
  | Gdue of int (* r4-fuzzfix: the next step's due this much later, no wait (a hold after a send: the lag its ADDT left out) *)

type xfer = {
  x_name : string;
  x_mode : tmode;
  x_p : int; (* cycles per bit time, the shortest *)
  x_sample : int; (* read point after the change *)
  x_recv : bool;
  mutable x_trace : tl list; (* reversed while building *)
  mutable x_flush : B.op list; (* a soft writer's flush (Ev_soft: every 16 bits) *)
  mutable x_port : int; (* its data port (a receive's: the pin it reads) *)
  mutable x_tail : int; (* a pulse send: the shortest last segment (its last item), cycles; else 0 *)
  mutable x_from : (xfer * gap list) list;
      (* the transfers on its port it may follow with no wait between (a
         hold is no wait: it is timed from their end), each with the gap's
         work; this one's setup is in its own trace, before its first item *)
  mutable x_in : (jsrc * gap list) list; (* while lowering: x_from with machine states unresolved *)
  mutable x_armed : int option; (* r3-a: a receive whose RX item (this size) its machine keeps armed: no item before its first IN *)
  mutable x_wake : int option; (* r3-b2: after a wait for its pin's edge: the cycles its first item has (Barrel_model.wake_budget) *)
  mutable x_soft_first : int; (* r4-slots: a soft writer's first word after each start or partial flush (soft_prime), else 16 *)
}

(* where a gap starts: a transfer's last event, or a machine state's entry *)
and jsrc = Jx of xfer | Jl of int

(* ---------------- State ---------------- *)

(* A port's configuration: tport mode, a, b, extended registers (number, value). *)
type pconf = { mode : int; pa : int; pb : int; ext : (int * int) list }

(* The A/B switches of the port and ISA additions (docs/studies/barrel-isa-ab.md) *)
let flag name default = match Sys.getenv_opt name with Some ("0" | "false" | "no") -> false | Some _ -> true | None -> default

let clock_out = ref (flag "JS_BARREL_CO" true) (* the data port drives our clock (tport clock-out) *)
let use_dbnz = ref (flag "JS_BARREL_DBNZ" true) (* DBNZ for counted loops *)
let use_fused = ref (flag "JS_BARREL_FUSE" true) (* OUTC / INC: a channel word straight to / from a port *)
let use_pcfgi = ref (flag "JS_BARREL_PCFGI" true) (* PCFGI: a configuration register from an immediate *)

(* tport mode bits and extended registers: Tport's (hw/src/tport.ml section 2), as masks *)
module Pm = struct
  module T = Js_asic.Tport

  let m b = 1 lsl b
  let idle_lvl = m T.m_idle_lvl
  let idle_drv = m T.m_idle_drv
  let od = m T.m_od
  let manch = m T.m_manch
  let ck = m T.m_ck
  let csel k = (k land 3) lsl T.m_csel
  let erise = m T.m_erise
  let efall = m T.m_efall
  let es = m T.m_es
  let rsy = m T.m_rsy
  let hs = m T.m_hs (* the hunt: an RX item from idle first finds its data (the pattern) *)
  let lanes = m T.m_lanes
  (* extended registers (CFG reg 3, number) *)
  let x_rnet = T.x_rnet (* bit 0 rn: reads from net rsel (bits 2:1) *)
  let x_co = T.x_ck (* bit 0 co, 1 cpol (clock idle level), 2 cpha (read at the trailing edge), 3 cod (open-drain clock) *)
  let x_wait = Js_asic.Tport.x_none (* no register: PCFG to it only waits for the port's idle *)
  let x_tick = Js_asic.Tport.x_tick (* bits 1:0: the timer counts 1, 16 or 256 cycles (Barrel_model.ticks) *)
  (* r4-usbfs: line features (tport.ml section 9) *)
  let x_stuff = Js_asic.Tport.x_stuff (* bit 0 on, 1 eq, 4:2 k *)
  let x_line = Js_asic.Tport.x_line (* bit 0 rel, 1 inv, 2 end, 4:3 esel, 5 pair *)
  (* F2: the line features an x9 value uses, as pseudo register numbers in
     pneeds (Barrel_image's pin allocation: those pins go to a port that
     has the feature, port 1 in the mux packages) *)
  let xl_need b = 1000 + b
  let line_needs v = List.filter_map (fun b -> if v land (1 lsl b) <> 0 then Some (xl_need b) else None) [ Js_asic.Tport.xl_rel; Js_asic.Tport.xl_inv; Js_asic.Tport.xl_end; Js_asic.Tport.xl_pair; Js_asic.Tport.xl_keep (* r4-ahead *) ]
end

module Rm = Protodsl.Barrel_model

(* a port's tick (cycles a count of its timer) in its configuration here *)
let tick_of_ext ext = match List.assoc_opt Pm.x_tick ext with Some k -> (match List.assoc_opt k Rm.ticks with Some u -> u | None -> 1) | None -> 1

type home = Hreg of int | Hpage of int

type soft = {
  s_key : string;
  s_label : int;
  s_regs : int list; (* reserved while a frame uses it *)
  s_bit : B.op list; (* the worst path of one bit *)
  s_flush : B.op list;
  s_cnt : int option; (* r4-slots: a soft writer's flush count register (soft_prime) *)
  s_kind : ev_kind; (* the event of one bit *)
}

(* lx-data: the instance's arrays in its page (table id -> the table,
   the page offset of element 0) and its shared words (j -> IR reg id,
   word k: at Barrel_layout.shared_base + j) *)
type lx_st = { mutable arrs : (int * (table * int)) list; mutable sh : (int * int) list }
(* /lx-data *)

type st = {
  c : C.t;
  inst : instance;
  homes : (int * int, home) Hashtbl.t;
  promoted : int list; (* registers of promoted words *)
  mutable page : int;
  mutable nrzi_words : (int * int) list; (* r4-fuzz2: an Nrzi port -> the page word its level is kept in across a grid *)
  mutable free : int list; (* temp registers, round robin *)
  mutable in_use : int list;
  pins : (int, int) Hashtbl.t; (* pin id -> chip pin 0..23 *)
  mutable ports : (string * int) list; (* line pins key -> its data port *)
  mutable used : int list; (* every port used: data, clock *)
  mutable pconf : (int * pconf) list; (* the configuration each port has on every path here *)
  mutable rx_open : int list; (* ports a receive may have left running (a repeating RX item): STOP before reuse *)
  mutable rxq : (int * int) list; (* of those, the RX item's size on every path *)
  mutable clocks : int list; (* clock blocks: pin ids of the clocks we drive *)
  cn : Cond_net.t; (* the condition unit's entries this instance uses (local numbers; the image places them), its soft flags, its nets *)
  mutable chans : int list; (* channel ids, index order *)
  mutable polys : (int * int) list; (* CRC (width, poly) table entries *)
  mutable ons : int; (* armed ~on entries now *)
  mutable max_ons : int;
  mutable tables : int; (* LDX table words in the data page *)
  mutable table_data : (int * int list) list; (* the image's: (offset, words), reversed *)
  (* timing *)
  mutable acc : B.op list; (* reversed *)
  (* the junctions (Barrel_time): the open gaps (where each starts, its
     work so far, newest first), the edges into machine states (state
     label, gap) *)
  mutable pend : (jsrc * gap list) list;
  mutable jedges : (int * (jsrc * gap list)) list;
  mutable cur : xfer option;
  mutable last_line : (line * xfer) option;
  mutable xfers : xfer list;
  mutable softs : soft list;
  mutable pending_subs : (unit -> unit) list;
  mutable issues : string list;
  mutable states : (int * int) list; (* the nearest machine's states -> labels *)
  mutable machine_ports : int list list;
  mutable fails : int;
  (* where the words go: each op emitted, with the construct emitting it *)
  mutable cat : string;
  mutable attr : (B.op * string) list;
  mutable elses : (int * node list * (int * int) list * int * int) list; (* port, steps, states, ~on depth -> the block's label *)
  mutable kept_elses : (int * node list * (int * int) list * int * int) list;
  (* r4-chip2: the same, for blocks that keep the port's armed item (else_label ~keep) *)
  (* timed code: ops on a path between a transfer's port events (or that
     may be: after a transfer whose line the next step may continue), in a
     bit subroutine or the lost-arbitration copy; the outliner leaves them *)
  mutable in_sub : bool;
  mutable timed_ops : B.op list;
  (* the receive split (study section 6): a field's late bits not read yet *)
  mutable split : split option;
  (* a captured clock bit no read wants (the early clock, items Branch): read after the next OUT *)
  mutable drain : (xfer * int * int) option; (* transfer, port, bits *)
  (* a send's word being packed from several items: its OUT, run before
     the next op that is not plain register work (or a label) *)
  mutable pack_flush : (unit -> unit) option;
  mutable pack : (int * int * int * B.pf * bool) option; (* its port, register, bits, flags, msb *)
  (* a machine's ports with one configuration in all its states: set at
     its start, known at every state's entry *)
  mutable pinned : (int * pconf) list;
  (* r3-a: of those, the ports whose run-time lengths (params only: fixed
     while a transaction runs) the machine's start sets, with the line *)
  mutable pin_setup : (int * line) list;
  (* r3-a: a send's held level (DRV p, level) not emitted yet: dropped if
     the send that follows on the path continues its transfer (the DRV
     would take the port's item ahead from that send's first item); else
     emitted before the next op that is not register work (or a branch's
     test), or once [h_ops] of them could outlast the send's last item *)
  mutable held : (int * int * xfer * int) option; (* port, level, its transfer, ops since *)
  mutable keep_held : bool; (* a branch's test and its arms' JMP: the held level goes on into the arms *)
  (* a send's run-time skip loops: head label, exit label, the loop's OUT *)
  mutable skip_loops : (int * int * B.op) list;
  (* the nearest machine's receive ports whose repeating RX item (this
     size) stays armed across its passes: armed at its start and at each
     goto, so each state's receive starts with its IN *)
  mutable armed : (int * int) list;
  (* r4-arm: the state being lowered whose receive's RX item stays armed
     across its own passes (its goto to itself: to the label after the
     arm), with those ports *)
  mutable self_arm : (int * int * (int * int) list) option; (* state, the label after the arm, (port, size) *)
  mutable self_tbl : (int * (int * (int * int) list)) list; (* the machine's such states: state -> (the label after the arm, ports) *)
  (* the sends' kept start delays (ADDT, AT): dropped where the send
     may follow another transfer on its port (an AT on a busy port is
     late) *)
  mutable leads : (xfer * B.op * B.op) list;
  (* /r3-a *)
  unpaired : int list; (* channels whose streams move one word a pass (Barrel_model.unpaired_channels) *)
  rw : channel list;
      (* the cursor token (Barrel_caps.rewind): the instance's channels a
         cut send streams from (Barrel_caps.rewind_chans). Each send of
         one: MARK before, COMMIT at its end; REWIND on every cut (an ~on
         handler, a send's ~else_ block, a lost arbitration). No other
         path leaves a send between its MARK and COMMIT (a FAIL is a
         statement, after the transfer); a host stop in the middle of one
         leaves the cursor taking until the channel's next MARK *)
  mutable thrs : (int * int) list;
      (* the thresh token: local threshold j (Bisa.src_thr j) -> (chan_id,
         thr: depth - words + 1 entries, in ring units) *)
  mutable drain_ins : B.op list; (* the INs drain_checked emits *)
  mutable boot : (int * pconf) list; (* each port's first configuration (the image's boot: idle levels before cycle 0) *)
  mutable co_pins : (int * int) list; (* clock-out: (the clock pin's chip pin, the data port driving it) *)
  mutable pneeds : (int * (int * int list)) list; (* per pin: the OR of its modes, the extended registers set (Barrel_layout.pneeds) *)
  (* shared clocks: a clock-out data port -> the other data ports of the
     process clocking the same pin (bchip's shared-clock pin drivers) *)
  ck_peers : (int * int list) list;
  co_ports : int list; (* r4-i2c: the data ports some line drives our clock from (clock-out) *)
  co_clocks : (int * (int * int)) list; (* r4-i2c: an open-drain clock pin (id) -> its clock-out data port, x1 value *)
  mutable last_port : int option; (* the data port of the transfer just lowered *)
  lxd : lx_st; (* lx-data *)
}

and split = { sx : xfer; sline : line; sp : int; sr : int (* the var's register *); rest : int }

let issue st fmt = Printf.ksprintf (fun s -> if not (List.mem s st.issues) then st.issues <- st.issues @ [ s ]) fmt

let pack_plain (o : B.op) = match o with Alu _ | Ldi _ | Ld _ | St _ | Ldx _ | Stx _ | Crc _ -> true | _ -> false

let flush_pack st =
  match st.pack_flush with
  | Some f ->
      st.pack_flush <- None;
      f ();
      st.pack <- None
  | None -> ()

(* r4-t: hold chains. After a constant hold, T is its deadline: the
   interpreter's next step starts there (Proto.Cost: the steps after it
   cost their run cycles). A later hold reached through untimed steps
   only (drives, assignments: no op that moves T or waits, no label) is
   timed from that T (ADDT T+): its n, plus the interpreter's cost of
   the steps between and its own setup. Each hold of a chain then ends
   where the interpreter's does (a constant apart), not n plus the ops
   between after the last (the 1-Wire master's ~20 cycles a step).
   [t_anchor]: Some k, the interpreter's cycles since T. *)
let use_hold_chain = ref (flag "JS_BARREL_HOLD_CHAIN" true)
let t_anchor : int option ref = ref None
let t_dirty = ref false

(* r4-t: ~elapsed counts from the end of the timed step before its wait
   (the interpreter's ec_base), not from the wait's start. When the steps
   between are drives, assignments and pushes that do not use the var,
   the hold or wait before stores TIME at its exit into the var's first
   word ([el_next]: its id, set while that step lowers), and the wait
   takes it as its start ([el_pre]); else its own TIME at its start. *)
let use_el_anchor = ref (flag "JS_BARREL_ELAPSED_ANCHOR" true)
let use_wide_elapsed = ref (flag "JS_BARREL_WIDE_ELAPSED" true)
let el_next : int option ref = ref None

(* r4-fuzzfix (fuzz D1): a hold after a send on a period line: the cycles
   from the port's idle (its release) to the timer's start (Hold) *)
let hold_release_lag = 8

(* r4-t: a drive after a send, before any other timed step, commits at
   the send's release in the interpreter (timed_begin's S2): a DRV of
   another port waits for the send's port to go idle first (modbus's DE
   fell with the request's last characters still queued). [prev_send]:
   that port, through drives and assignments. *)
let use_drive_release = ref (flag "JS_BARREL_DRIVE_RELEASE" true)
let prev_send : int option ref = ref None
let el_pre : int option ref = ref None

let mentions id (n : node) =
  let hit = ref false in
  List.iter (T.iter_expr (fun (x : expr) -> match x.e with Reg (_, _, i) when i = id -> hit := true | _ -> ())) (T.node_exprs n);
  !hit

let rec next_elapsed (l : node list) =
  match l with
  | Wait (c, t, Some ({ e = Reg (_, _, id); _ } as d), _) :: _ ->
      if mentions id (Wait (c, t, None, [])) || List.exists (fun _ -> false) [ d ] then None else Some id
  | ((Assign _ | Push _ | Drive _) as n) :: rest -> (
      match next_elapsed rest with Some id when not (mentions id n) -> Some id | _ -> None)
  | _ -> None
(* /r4-t *)

(* lx-timing: one-shot hooks around a port op (F1 anchored timing,
   lx_timed below): [`Before] / [`After] the first op that matches, each
   fires once (removed before it runs: its own ops do not match it again) *)
let lx_hooks : ([ `Before | `After ] * (B.op -> bool) * (unit -> unit)) list ref = ref []

let lx_fire w (o : B.op) =
  let hit, rest = List.partition (fun (w', m, _) -> w' = w && m o) !lx_hooks in
  lx_hooks := rest;
  List.iter (fun (_, _, f) -> f ()) hit
(* /lx-timing *)

(* r3-a *)
let use_defer_held = ref (flag "JS_BARREL_DEFER_HELD" true)

let rec flush_held st =
  match st.held with
  | Some (p, level, _, _) ->
      st.held <- None;
      emit st (B.Drv { p; level })
  | None -> ()

and emit st o =
  lx_fire `Before o (* lx-timing *);
  (match (st.held, o) with
  | Some _, (B.Alu _ | Ldi _ | Ld _ | St _ | Ldx _ | Stx _ | Crc _ | Evt _ | Time _) -> ()
  | Some _, (B _ | Bi _ | Jmp _) when st.keep_held -> ()
  | Some _, _ -> flush_held st
  | None, _ -> ());
  (* the held level is due before the send's last item ends: within its
     bit time at an op every 8 cycles (one slot) *)
  (match st.held with
  | Some (p, lv, x, n) -> if ((n + 2) * 8) + 4 + 2 > x.x_p then flush_held st else st.held <- Some (p, lv, x, n + 1)
  | None -> ());
  emit0 st o;
  lx_fire `After o (* lx-timing *)
(* /r3-a *)

and emit0 st o =
  (* r4-t: an op that moves T or waits ends a hold chain's anchor *)
  (match o with Addt _ | Sett _ | At _ | Wait _ | On _ | Off _ -> t_dirty := true | _ -> ());
  if not (pack_plain o) then flush_pack st;
  C.emit st.c o;
  st.attr <- (o, st.cat) :: st.attr;
  if st.in_sub || st.cur <> None || st.last_line <> None then st.timed_ops <- o :: st.timed_ops;
  st.acc <- o :: st.acc;
  if st.pend <> [] && st.cur = None && not st.in_sub then st.pend <- List.map (fun (s, g) -> (s, Gop o :: g)) st.pend

(* the junctions' gaps: after a branch, the gaps of both arms (one per
   start, the longer); a jump to a state or a hold *)
let merge_pend a b =
  List.fold_left
    (fun acc (s, g) ->
      match List.partition (fun (s', _) -> s' == s) acc with
      | [], _ -> acc @ [ (s, g) ]
      | (_, g') :: _, rest -> if List.length g' >= List.length g then acc else rest @ [ (s, g) ])
    a b

let pend_jump st label =
  List.iter (fun sg -> st.jedges <- (label, sg) :: st.jedges) st.pend;
  st.pend <- []

let pend_hold st d = st.pend <- List.map (fun (s, g) -> (s, Ghold d :: g)) st.pend

(* [f ()] as code the timing model does not follow op by op *)
let in_sub st f =
  let s0 = st.in_sub in
  st.in_sub <- true;
  Fun.protect ~finally:(fun () -> st.in_sub <- s0) f

(* r4-fuzz2: [f ()] with [regs] out of the free list: a subroutine's
   code is generated after the transaction's (pending_subs), when its
   state registers (the accumulator, the run, the NRZI level) read as
   free, and its temps took them *)
let reserving st regs f =
  let mine = List.filter (fun r -> List.mem r st.free) regs in
  st.free <- List.filter (fun r -> not (List.mem r mine)) st.free;
  Fun.protect ~finally:(fun () -> st.free <- st.free @ mine) f

(* [f ()] with its ops counted under [c] *)
let with_cat st c f =
  let c0 = st.cat in
  st.cat <- c;
  Fun.protect ~finally:(fun () -> st.cat <- c0) f

let label st = C.new_label st.c
let place st l =
  flush_pack st;
  t_anchor := None (* r4-t: a join *);
  C.place st.c l

(* r4-h3e2: a send's end (proto.mli End: the steps after a transfer
   start the cycle after its last bit's read). The code after a send runs
   once its last item is queued, while the frame is still on the wire.
   The steps of a run (assignments, branches, the host FIFOs, goto) stay
   there: a transfer that continues the grid needs its first item queued
   before the frame ends, so its run's tests are taken early (within the
   bit the Due rule gives them), as before. A transfer that queues behind
   the send on its own port (continuing, or fresh on that port) needs
   nothing. A timed step (drive, hold, wait, fail, the transaction's end)
   or a transfer on another port first waits for the send's port to go
   idle (PCFG to no register: blocks while busy), as the interpreter runs
   it after the frame: a drive after a TX-only send (SPI's CS, RS-485's
   DE) moved while the frame was on the wire, a hold counted from the
   frame's start, and a wait for a FIFO after a send (midi's realtime
   byte) was taken a frame early. A drive in a run before a transfer that
   continues the grid now waits too: the pin is right, the next frame
   starts after the run (a pause, not the grid; open). The ports of the
   sends whose frame may still run: *)
let open_tx : int list ref = ref []

(* r4-h3e2: our-clock receives whose last RX item does not repeat (the
   port goes idle at its last bit's end, the clock back to rest then): at
   the transaction's end they are waited for, not cut (a PABORT right
   after the last read cut that bit's second phase short) *)
let rx_self_end : int list ref = ref []
let use_tx_done = ref (flag "JS_BARREL_TX_DONE" true)

(* the sends in [l] after which only a run (assignments, FIFOs, branches
   of those) comes before a goto, or the end of [l] when [tail] *)
let rec sends_at_goto ~tail (l : node list) =
  match l with
  | [] -> []
  | n :: r ->
      let q = run_to_goto ~tail r in
      (match n with Send (ln, _) when q -> [ ln ] | Branch (_, a, b) -> sends_at_goto ~tail:q a @ sends_at_goto ~tail:q b | _ -> []) @ sends_at_goto ~tail r

and run_to_goto ~tail = function
  | [] -> tail
  | Goto _ :: _ -> true
  | (Assign _ | Push _ | Pop _) :: r -> run_to_goto ~tail r
  | Branch (_, a, b) :: r -> run_to_goto ~tail:true a && run_to_goto ~tail:true b && run_to_goto ~tail r
  | _ -> false

(* r4-h3fix: the sends in [l] after which a path of runs only reaches
   [goto g] (or the end of [l] when [tail]): open as state [g] starts *)
let rec sends_to g ~tail (l : node list) =
  match l with
  | [] -> []
  | n :: r ->
      let q = runs_to g ~tail r in
      (match n with Send (ln, _) when q -> [ ln ] | Branch (_, a, b) -> sends_to g ~tail:q a @ sends_to g ~tail:q b | _ -> []) @ sends_to g ~tail r

and runs_to g ~tail = function
  | [] -> tail
  | Goto g' :: _ -> g' = g
  | (Assign _ | Push _ | Pop _) :: r -> runs_to g ~tail r
  | Branch (_, a, b) :: r ->
      let t = runs_to g ~tail r in
      runs_to g ~tail:t a || runs_to g ~tail:t b
  | _ -> false
(* /r4-h3fix *)

(* wait for the open sends' ports but [but] (the next transfer's own); a
   port a receive runs on is not waited for (its rx keeps it busy) *)
let tx_done ?(but = []) st =
  let ps = List.sort_uniq compare (List.filter (fun p -> not (List.mem p but) && not (List.mem p st.rx_open)) !open_tx) in
  open_tx := [] (* [but]'s next transfer queues behind its frame *);
  let wait p : B.op = Pcfg { p; reg = 3; sub = Js_asic.Tport.x_none; b = R 0 } in
  (* emit flushes a held level first: its DRV (a 1-cycle last segment)
     queues behind the frame, so the port idles with no underrun *)
  List.iter (fun p -> emit st (wait p)) ps
(* /r4-h3e2 *)

(* ---------------- Registers ---------------- *)

(* [~low]: the lowest free register (a bit subroutine's state, so frames
   that need the same subroutine get the same registers and share it) *)
let alloc ?(low = false) st =
  match (if low then List.sort compare st.free else st.free) with
  | r :: _ ->
      st.free <- List.filter (( <> ) r) st.free;
      st.in_use <- r :: st.in_use;
      r
  | [] ->
      if Sys.getenv_opt "BDEBUG" <> None then
        List.iteri (fun i x -> if i < 40 then prerr_endline (match x with C.Op o -> B.show o | C.Lab l -> Printf.sprintf "L%d:" l)) st.c.rev;
      raise (Out_of_regs (Printf.sprintf "%d registers in use" (List.length st.in_use)))

(* temps: round robin (a freed register goes last) or lowest first (the
   same step then gets the same registers, so equal code outlines) *)
let lowest_first = ref false

(* an aligned pair r:r+1, r even (a CRC wider than 16 bits works on rd:rd+1) *)
let alloc_pair st =
  match List.find_opt (fun r -> r land 1 = 0 && List.mem (r + 1) st.free) (List.sort compare st.free) with
  | Some r ->
      st.free <- List.filter (fun x -> x <> r && x <> r + 1) st.free;
      st.in_use <- r :: (r + 1) :: st.in_use;
      (r, r + 1)
  | None -> raise (Out_of_regs (Printf.sprintf "no free register pair (%d in use)" (List.length st.in_use)))

let release st r =
  if List.mem r st.in_use then (
    st.in_use <- List.filter (( <> ) r) st.in_use;
    st.free <- (if !lowest_first then List.sort compare (r :: st.free) else st.free @ [ r ]))

(* A value word: a register (owned: a temp to release) or a constant. *)
type w = Wr of int * bool | Wi of int

let release_w st = function Wr (r, true) -> release st r | _ -> ()
let release_ws st = List.iter (release_w st)
let chunks = T.chunks
let mask n = if n >= 16 then 0xFFFF else (1 lsl n) - 1
let top_bits width k = min 16 (width - (16 * k))

(* the register of a word, loading a constant *)
let reg_of st = function
  | Wr (r, _) -> (r, false)
  | Wi c ->
      let r = alloc st in
      emit st (Ldi { rd = r; imm = c land 0xFFFF });
      (r, true)

let src_of = function Wr (r, _) -> B.R r | Wi c -> B.I (c land 0xFFFF)

(* ---------------- Homes ---------------- *)

let home st id k =
  match Hashtbl.find_opt st.homes (id, k) with
  | Some h -> h
  | None ->
      let h = Hpage st.page in
      st.page <- st.page + 1;
      Hashtbl.replace st.homes (id, k) h;
      h

(* r4-fuzz2: the page word of an Nrzi port's level (one per port) *)
let nrzi_word st port =
  match List.assoc_opt port st.nrzi_words with
  | Some o -> o
  | None ->
      let o = st.page in
      st.page <- st.page + 1;
      st.nrzi_words <- (port, o) :: st.nrzi_words;
      o

let load_word st id k =
  match home st id k with
  | Hreg r -> Wr (r, false)
  | Hpage off ->
      let r = alloc st in
      emit st (Ld { rd = r; off });
      Wr (r, true)

(* store a value word into a var word *)
let store_word st id k (v : w) =
  match home st id k with
  | Hreg r -> (
      match v with
      | Wr (s, _) when s = r -> ()
      | Wr (s, _) -> emit st (Alu { f = MOV; rd = r; ra = s; b = R 0; aux = 0 })
      | Wi c -> emit st (Ldi { rd = r; imm = c land 0xFFFF }))
  | Hpage off ->
      let r, own = reg_of st v in
      emit st (St { rd = r; off });
      if own then release st r

(* ---------------- Pins, ports, watches, channels ---------------- *)

(* the chip port of a placed pin (-1: a host SPI pin, no port) *)
let phys_index ph =
  let bank, i = match ph with Ui i -> (0, i) | Uo i -> (1, i) | Uio i -> (2, i) in
  try B.port_of_pin ~bank i with Invalid_argument _ -> -1

let pin_no st (p : pin) =
  match Hashtbl.find_opt st.pins p.pin_id with
  | Some n when n >= 0 -> if not (List.mem n st.used) then st.used <- st.used @ [ n ]; n
  | Some _ -> unsupported "pin %s is on a host SPI pin (no port)" p.pin_name
  | None -> unsupported "pin %s is not placed" p.pin_name

(* the chip net carrying pin p's synchronised level (clocks we follow,
   rx pins a tx port reads): a plain copy in a condition entry, which the
   image places in 0-3 (bchip's nets); the code's net k (csel, rnet) is
   the k-th such entry *)
let net_of ?filt st (p : pin) =
  let e = Cond_net.net ?filt st.cn p in
  match List.find_index (( = ) e) st.cn.net with
  | Some i ->
      if i >= 4 then issue st "more than 4 chip nets (%s)" p.pin_name;
      min i 3
  | None -> assert false

let pin_ids p = List.map (fun (q : pin) -> q.pin_id) (T.members p)

let line_key (l : line) =
  let ids = function None -> "-" | Some p -> String.concat "," (List.map string_of_int (pin_ids p)) in
  let clk = match l.timing with Clocked { clock; _ } | Clocked_by { clock; _ } -> string_of_int clock.pin_id | _ -> "-" in
  Printf.sprintf "%s/%s/%s" (ids l.tx) (ids l.rx) clk

(* the pin whose port carries a transfer's items: a receive's rx pin, else the tx pin *)
let line_pin (l : line) ~recv =
  (* r3-f: a lanes line's port is its leader's, the lane of the nibble's
     LSB (the last listed: lanes [io3; io2; io1; io0] -> io0), which the
     chip's lane group has on uio 0 (bchip: io1..3 on uio 1..3) *)
  let lead (p : pin) = match p.kind with Lanes (_ :: _ as ms) -> List.nth ms (List.length ms - 1) | _ -> p in
  (* /r3-f *)
  match (recv, l.tx, l.rx) with
  | true, _, Some p -> lead p
  | _, Some p, _ -> lead p
  | _, None, Some p -> lead p
  | _ -> unsupported "barrel: a line with no pins"

let note_port st (l : line) p = let k = line_key l in if not (List.mem (k, p) st.ports) then st.ports <- st.ports @ [ (k, p) ]

let ports_of_key st k = List.filter_map (fun (k', p) -> if k' = k then Some p else None) st.ports

let port_of st (l : line) ~recv =
  let p = pin_no st (line_pin l ~recv) in
  note_port st l p;
  (* lane partners: their ports are the leader's *)
  List.iter (function Some ({ kind = Lanes ms; _ } : pin) -> List.iter (fun q -> ignore (pin_no st q)) ms | _ -> ()) [ l.tx; l.rx ];
  (* r3-f: the chip has one lane group, 4 lanes: the leader (port 0, uio
     0) shifts a nibble a read, io0 itself, io1..3 on uio 1..3 (bchip.ml);
     a lanes line elsewhere would run as one lane on its leader's port *)
  List.iter
    (function
      | Some ({ kind = Lanes ms; _ } : pin) ->
          let ports = List.rev_map (pin_no st) ms in
          if ports <> [ 0; 1; 2; 3 ] then
            unsupported "barrel: lanes [%s] must be the chip's lane group: 4 pins, the last listed (the leader) on uio 0, the others on uio 1, 2, 3 (here chip ports %s)"
              (String.concat "; " (List.map (fun (q : pin) -> q.pin_name) ms)) (String.concat "," (List.map string_of_int (List.rev ports)))
      | _ -> ())
    [ l.tx; l.rx ];
  (* /r3-f *)
  (match l.timing with Clocked { clock; _ } when not (List.mem clock.pin_id st.clocks) -> st.clocks <- st.clocks @ [ clock.pin_id ] | _ -> ());
  p

let rec show_cond (x : expr) =
  match x.e with
  | Reg (_, n, id) -> Printf.sprintf "%s#%d" n id
  | Const b -> b
  | Op (o, l) -> o ^ "(" ^ String.concat "," (List.map show_cond l) ^ ")"
  | Is (p, l) -> Printf.sprintf "is(%s,%s)" p.pin_name (match l with Low -> "0" | High -> "1" | Released -> "z")
  | Rises p -> "rises(" ^ p.pin_name ^ ")"
  | Falls p -> "falls(" ^ p.pin_name ^ ")"
  | Stable (c, t) -> Printf.sprintf "stable(%s,%s)" (show_cond c) (match t with Cycles n -> string_of_int n | Cycles_of _ -> "rt")
  | Has_data (c, w) -> Printf.sprintf "data(%s,%s)" c.chan_name (show_cond w)
  | Has_room (c, w) -> Printf.sprintf "room(%s,%s)" c.chan_name (show_cond w)
  | Mux (s, l) -> "mux(" ^ String.concat "," (List.map show_cond (s :: l)) ^ ")"
  | Select (a, h, l) -> Printf.sprintf "%s[%d:%d]" (show_cond a) h l
  | Concat l -> "{" ^ String.concat "," (List.map show_cond l) ^ "}"
  | Shift (a, l) -> "shift(" ^ String.concat "," (List.map show_cond (a :: l)) ^ ")"
  | Index (t, i) -> Printf.sprintf "%s[%s]" t.tbl_name (show_cond i)

let chan_ix st (ch : channel) =
  let rec ix i = function [] -> None | c :: r -> if c = ch.chan_id then Some i else ix (i + 1) r in
  match ix 0 st.chans with
  | Some i -> i
  | None ->
      st.chans <- st.chans @ [ ch.chan_id ];
      List.length st.chans - 1

(* the cursor token's ops (st.rw): REWIND of each, MARK / COMMIT of a send's *)
let rewinds st = List.iter (fun ch -> emit st (Chk { ch = chan_ix st ch; sub = Rewind })) st.rw
(* the thresh token: [has_room ~words:k]'s threshold j (st.thrs, at most
   Bisa.thr_channels; one k per channel, Limits.thresholds), or None *)
let room_words (w : expr) = match T.const_value w with Some k -> k | None -> 0
let room_thr st (ch : channel) k =
  match List.find_index (fun (c, k') -> c = ch.chan_id && k' = k) st.thrs with
  | Some j -> Some j
  | None
    when List.length st.thrs < B.thr_channels
         && (not (List.exists (fun (c, _) -> c = ch.chan_id) st.thrs))
         && not (List.exists (fun (r : channel) -> r.chan_id = ch.chan_id) st.rw) (* a cursor channel is a chip channel 0-1, a threshold one 2-3 *) ->
      st.thrs <- st.thrs @ [ (ch.chan_id, k) ];
      Some (List.length st.thrs - 1)
  | None -> None

let takes st (items : node list) = List.filter (fun (c : channel) -> List.exists (fun (r : channel) -> r.chan_id = c.chan_id) st.rw) (Barrel_caps.stream_chans items)

let poly_ix st width poly =
  let rec ix i = function [] -> None | c :: r -> if c = (width, poly) then Some i else ix (i + 1) r in
  match ix 0 st.polys with
  | Some i -> i
  | None ->
      st.polys <- st.polys @ [ (width, poly) ];
      List.length st.polys - 1

(* ---------------- Time ---------------- *)

let rec time_min = function Cycles n -> n | Cycles_of (_, Some t) -> time_min t | Cycles_of (_, None) -> 1

(* T := now + n (constant), as chunks if over 16 bits: returns the extra
   loop count register, if any *)
let timer_const st n = emit st (Addt { b = I (min n Protodsl.Barrel_model.t_max); base = 1 })

(* ---------------- Expressions ---------------- *)

type v = { ws : w list; width : int }

let const_words b width =
  let n = String.length b in
  let bit i = i < n && b.[n - 1 - i] = '1' in
  List.init (chunks width) (fun k ->
      let x = ref 0 in
      for j = 0 to 15 do
        if bit ((16 * k) + j) then x := !x lor (1 lsl j)
      done;
      Wi !x)

let alu st f rd ra b = emit st (Alu { f; rd; ra; b; aux = 0 })

(* ---- watched conditions: the condition unit (Cond_net; Bisa section 1) ---- *)

let eval_ws_ref : (st -> expr -> w list) ref = ref (fun _ _ -> assert false)
let clamp_ref : (st -> int -> int -> unit) ref = ref (fun _ _ _ -> ())

let cond_net (_ : st) f = try f () with Cond_net.Unsupported m -> unsupported "barrel: %s" m

(* a CLR of entry k's fired bit (PCFGI 24, aux CLR; the image renumbers the mask) *)
let clr_fired st k =
  emit st (Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I (1 lsl k) });
  (* r3-b1: the CLR goes back over the plain register / page / time ops
     before it, to the op that blocks, jumps or is a label: the
     reference's step starts as the one before ends, and that work (an
     ~elapsed's TIME, SUB, ST; LDs of the next step) is free there, so an
     edge in its cycles must be kept (timers: wait (rises a) ~elapsed then
     wait (falls a) lost a fall 37 cycles later at 1 slot) *)
  let movable : B.op -> bool = function Alu _ | Ldi _ | Ld _ | St _ | Ldx _ | Stx _ | Time _ | Crc _ -> true | _ -> false in
  match st.c.rev with
  | c :: rest ->
      (* rest newest first: the movable run, then the op it stops at *)
      let rec back acc = function C.Op o :: r when movable o -> back (C.Op o :: acc) r | r -> (acc, r) in
      let over, before = back [] rest in
      if over <> [] then st.c.rev <- List.rev_append over (c :: before)
  | [] -> ()
(* /r3-b1 *)

(* the barrel source of a use; a run-time length is written (thr :=
   min(len, 4096) - 1) and a fired bit cleared as the watching step starts *)
let rec use_src ?(clear = true) st (u : Cond_net.use) =
  List.iter (fun (k, x) -> write_thr st k x) (Cond_net.runtime_of_use st.cn u);
  match u with
  | Always -> B.src_always
  | Never -> B.src_none
  | Pin_low p -> B.src_pin_low (pin_no st p)
  | Level k -> B.src_level k
  | Fired k ->
      if clear then clr_fired st k;
      B.src_fired k

and write_thr st k (x : expr) =
  if x.width > 12 then write_thr_ts st k x else
  let ws = !eval_ws_ref st x in
  let r = match List.hd ws with Wr (r, true) -> r | w -> let t = alloc st in (match w with Wi c -> emit st (Ldi { rd = t; imm = c land 0xFFFF }) | Wr (q, _) -> alu st MOV t q (R 0)); t in
  (* over 16 bits: a high word that is not 0 caps it *)
  List.iter
    (fun w ->
      match w with
      | Wi 0 -> ()
      | Wi _ -> emit st (Ldi { rd = r; imm = Cond_net.max_len })
      | Wr (q, _) ->
          let ok = label st in
          alu st CMP 0 q (I 0);
          emit st (B { cc = Z; target = ok });
          emit st (Ldi { rd = r; imm = Cond_net.max_len });
          place st ok)
    (List.tl ws);
  !clamp_ref st r Cond_net.max_len;
  alu st SUB r r (I 1);
  emit st (Pcfg { p = B.cond_port k; reg = B.ca_thr; sub = 0; b = R r });
  release st r;
  release_ws st (List.tl ws)

(* r3-de: a run-time length over 12 bits takes the tick select (Cond_net:
   h = len - 1 = thr * u, u the smallest of 1, 16, 256 with h / u <= 4095,
   thr = h / u, capped at 4095: short by under u cycles, h mod u). The
   entry's ts is a ctl write, which zeroes its counter (cond.ml 1), so it
   is written only when it changes: the code keeps the ts it wrote in a
   page word of its own (0, the image's, at the start). A thr write keeps
   the count. *)
and write_thr_ts st k (x : expr) =
  let ws = !eval_ws_ref st x in
  let lo, own_lo = reg_of st (List.hd ws) in
  let his = List.tl ws in
  (* the high word first: the SUBC follows the SUB with the flags kept *)
  let h1 = match his with [] -> None | w :: _ -> Some (reg_of st w) in
  let r = alloc st and s = alloc st and t = alloc st in
  alu st SUB r lo (I 1);
  (match h1 with
  | None -> ()
  | Some (h, own_h) ->
      alu st SUBC t h (I 0);
      if own_h then release st h;
      (* words past the second: not 0 caps it *)
      List.iter
        (fun w ->
          let q, own_q = reg_of st w in
          let ok = label st in
          alu st CMP 0 q (I 0);
          emit st (B { cc = Z; target = ok });
          emit st (Ldi { rd = t; imm = 16 });
          place st ok;
          if own_q then release st q)
        (List.tl his));
  if own_lo then release st lo;
  let fin = label st in
  (match h1 with
  | None -> ()
  | Some _ ->
      let one = label st in
      alu st CMP 0 t (I 0);
      emit st (B { cc = Z; target = one });
      (* u = 256: thr = min (h >> 8, 4095), h's high word in t *)
      let c = alloc st in
      alu st SHR r r (I 8);
      alu st SHL c t (I 8);
      alu st OR r r (R c);
      alu st CMP 0 t (I 16);
      emit st (Ldi { rd = c; imm = Cond_net.max_thr });
      emit st (Alu { f = SEL; rd = r; ra = r; b = R c; aux = 1 });
      release st c;
      emit st (Ldi { rd = s; imm = 2 });
      emit st (Jmp { target = fin });
      place st one);
  (* h < 65536: u = 1 below 4096, else 16 *)
  alu st SHR t r (I 4);
  alu st CMP 0 r (I (Cond_net.max_thr + 1));
  emit st (Alu { f = SEL; rd = r; ra = r; b = R t; aux = 1 });
  emit st (Alu { f = SET; rd = s; ra = 0; b = R 0; aux = B.cc_code NC });
  place st fin;
  (* the ctl (held, N 1, ts) only when ts changes *)
  let same = label st in
  let off = match home st (-1000 - k) 0 with Hpage o -> o | Hreg _ -> assert false in
  emit st (Ld { rd = t; off });
  alu st CMP 0 t (R s);
  emit st (B { cc = Z; target = same });
  alu st SHL t s (I 5);
  alu st OR t t (I Js_asic.Cond.m_held);
  emit st (Pcfg { p = B.cond_port k; reg = B.ca_ctl; sub = 0; b = R t });
  emit st (St { rd = s; off });
  place st same;
  emit st (Pcfg { p = B.cond_port k; reg = B.ca_thr; sub = 0; b = R r });
  release st t;
  release st s;
  release st r;
  release_ws st ws
(* /r3-de *)

(* the event source of a watched condition (one source) *)
and event ?fired st (x : expr) =
  match x.e with
  | Has_data (ch, _) -> B.src_chan (chan_ix st ch) 0
  | Has_room (ch, w) when (Barrel_caps.current ()).thresh && room_words w > 1 && room_thr st ch (room_words w) <> None ->
      ignore (chan_ix st ch);
      B.src_thr (Option.get (room_thr st ch (room_words w)))
  | Has_room (ch, _) -> B.src_chan (chan_ix st ch) 1
  | _ -> use_src st (cond_net st (fun () -> Cond_net.use ?fired st.cn x))

(* r4-fuzzfix (fuzz D8): a waited condition with an edge that may hold as
   the wait starts (Cond_net.level_first: [~: rises i]): its fired bit
   (cleared at the start, a rise of the entry's out) never sets then, so
   its level is read first, past the WAIT to [ok] if it holds *)
and level_first st (x : expr) (srcs : int list) ok =
  match (Cond_net.wait_cond x, srcs) with
  | Some c, s :: _ when Cond_net.level_first c ->
      let k = if s >= 84 && s < 88 then s - 84 else if s >= 116 && s < 120 then s - 112 else assert false in
      assert (B.src_fired k = s);
      let r = alloc st in
      emit st (Evt { rd = r; src = B.src_level k });
      emit st (Bi { kind = Bne; ra = r; imm = 0; target = ok });
      release st r
  | _ -> ()

(* a WAIT's sources: the condition unit's part, and a channel's *)
and wait_srcs st (x : expr) =
  let ch = List.filter Cond_net.is_chan (Cond_net.or_terms x) in
  let cs = match Cond_net.wait_cond x with None -> [] | Some c -> [ event st c ] in
  match cs @ List.map (event st) ch with
  | [] -> [ B.src_none ]
  | l when List.length l > 2 -> unsupported "barrel: a watched condition over %d channels (a WAIT has 2 sources)" (List.length ch)
  | l -> l

(* r3-de: the first start's part of the tick select: for each run-time
   length over 12 bits that only params make (<= 32 bits), the ts, its page
   word and thr, branch-free, as ops (local cond ports, page offsets) that
   the image puts at the head of each pre-run (before go: the ctl write
   zeroes the counter there, the ready copy's CLR at go again; the step's
   own write then finds ts unchanged and keeps the count, so a [stable]
   counts from the start, proto.mli). Not in the code: [] if it does not
   apply or the temps run out. *)
let cond_init_ops st =
  let rec params_only (x : expr) = match x.e with Reg (Param, _, _) -> true | Reg _ -> false | _ -> List.for_all params_only (T.sub_exprs x) in
  let rt =
    List.concat
      (List.mapi
         (fun k (e : Cond_net.entry) -> match e.thr with Runtime x when x.width > 12 && x.width <= 32 && params_only x -> [ (k, x) ] | _ -> [])
         st.cn.es)
  in
  if rt = [] then []
  else
    let saved = (st.c.rev, st.attr, st.timed_ops, st.acc, st.pend, st.free, st.in_use) in
    let restore () =
      let rev, attr, timed, acc, pend, free, in_use = saved in
      st.c.rev <- rev; st.attr <- attr; st.timed_ops <- timed; st.acc <- acc; st.pend <- pend; st.free <- free; st.in_use <- in_use
    in
    st.c.rev <- [];
    st.pend <- [];
    match
      List.iter
        (fun (k, x) ->
          let ws = !eval_ws_ref st x in
          let lo, _ = reg_of st (List.hd ws) in
          let h1 = match List.tl ws with [] -> None | w :: _ -> Some (fst (reg_of st w)) in
          let r = alloc st and a = alloc st and s = alloc st in
          alu st SUB r lo (I 1);
          (match h1 with Some h -> alu st SUBC h h (I 0) | None -> ());
          (* u = 1 or 16 *)
          alu st SHR a r (I 4);
          alu st CMP 0 r (I (Cond_net.max_thr + 1));
          emit st (Alu { f = SEL; rd = a; ra = r; b = R a; aux = 1 });
          emit st (Alu { f = SET; rd = s; ra = 0; b = R 0; aux = B.cc_code NC });
          (match h1 with
          | None -> ()
          | Some h ->
              (* u = 256 where h's high word is not 0 *)
              let c = alloc st in
              alu st SHR r r (I 8);
              alu st SHL c h (I 8);
              alu st OR r r (R c);
              alu st CMP 0 h (I 16);
              emit st (Ldi { rd = c; imm = Cond_net.max_thr });
              emit st (Alu { f = SEL; rd = r; ra = r; b = R c; aux = 1 });
              emit st (Ldi { rd = c; imm = 2 });
              alu st CMP 0 h (I 0);
              emit st (Alu { f = SEL; rd = a; ra = a; b = R r; aux = 0 });
              emit st (Alu { f = SEL; rd = s; ra = s; b = R c; aux = 0 });
              release st c);
          let off = match home st (-1000 - k) 0 with Hpage o -> o | Hreg _ -> assert false in
          emit st (St { rd = s; off });
          alu st SHL s s (I 5);
          alu st OR s s (I Js_asic.Cond.m_held);
          emit st (Pcfg { p = B.cond_port k; reg = B.ca_ctl; sub = 0; b = R s });
          emit st (Pcfg { p = B.cond_port k; reg = B.ca_thr; sub = 0; b = R a });
          st.free <- [ 0; 1; 2; 3; 4; 5; 6; 7 ] |> List.filter (fun r -> not (List.mem r st.promoted));
          st.in_use <- [])
        rt
    with
    | () ->
        let ops = C.ops_of (C.code st.c) in
        restore ();
        ops
    | exception Out_of_regs _ ->
        restore ();
        []
(* /r3-de *)

let alux st f rd ra b aux = emit st (Alu { f; rd; ra; b; aux })
let ext st rd ra pos len = alux st EXT rd ra (R 0) (pos lor ((len - 1) lsl 4))
let ins st rd ra pos len = alux st INS rd ra (R 0) (pos lor ((len - 1) lsl 4))
let set_cc st rd (cc : B.cc) = alux st SET rd 0 (R 0) (B.cc_code cc)

(* a counted loop's back edge: c := c - 1, to l unless 0 (DBNZ, or SUB and B NZ) *)
let dec_branch st c l =
  if !use_dbnz then emit st (Dbnz { ra = c; target = l })
  else (
    alu st SUB c c (I 1);
    emit st (B { cc = NZ; target = l }))

(* its ops on a pass's path, newest first *)
let dec_ops c : B.op list = if !use_dbnz then [ Dbnz { ra = c; target = 0 } ] else [ B { cc = NZ; target = 0 }; Alu { f = SUB; rd = c; ra = c; b = I 1; aux = 0 } ]

(* a fresh temp holding the word (a copy if it is not owned) *)
let owned st = function
  | Wr (r, true) -> r
  | Wr (r, false) ->
      let t = alloc st in
      alu st MOV t r (R 0);
      t
  | Wi c ->
      let t = alloc st in
      emit st (Ldi { rd = t; imm = c land 0xFFFF });
      t

let dst_or_alloc st = function Some d -> d | None -> alloc st

(* r := max (r, m) / min (r, m), m a constant *)
let clamp st r m ~up =
  let t = alloc st in
  emit st (Ldi { rd = t; imm = m land 0xFFFF });
  emit st (Alu { f = CMP; rd = 0; ra = r; b = I (m land 0xFFFF); aux = 0 });
  (* C: r < m *)
  emit st (Alu { f = SEL; rd = r; ra = (if up then t else r); b = R (if up then r else t); aux = 1 });
  release st t

(* op on two words, into a fresh temp (or [dst]) *)
let binop st ?dst f a b =
  match (a, b) with
  | Wi x, Wi y -> (
      let r = match f with B.AND -> x land y | OR -> x lor y | XOR -> x lxor y | _ -> assert false in
      match dst with
      | None -> Wi r
      | Some d ->
          emit st (Ldi { rd = d; imm = r land 0xFFFF });
          Wr (d, false))
  | _ ->
      let a, b = match (a, b) with Wi _, _ -> (b, a) | _ -> (a, b) in
      let ra = match a with Wr (r, _) -> r | Wi _ -> assert false in
      let d = dst_or_alloc st dst in
      alu st f d ra (src_of b);
      if dst = None then Wr (d, true) else Wr (d, false)

(* 1-bit values the flags hold, materialised to 0/1 when used as data *)
type cv = Val of v | Flag of B.cc

let rec eval st ?dst (x : expr) : v =
  match evalc st ?dst x with
  | Val v -> v
  | Flag cc ->
      let d = dst_or_alloc st dst in
      set_cc st d cc;
      { ws = [ (if dst = None then Wr (d, true) else Wr (d, false)) ]; width = 1 }

and evalc st ?dst (x : expr) : cv =
  let width = x.width in
  match x.e with
  | Const b -> Val { ws = const_words b width; width }
  | Reg (_, _, id) -> (
      match (dst, home st id 0) with
      | Some d, Hpage off when chunks width = 1 ->
          emit st (Ld { rd = d; off });
          Val { ws = [ Wr (d, false) ]; width }
      | _ -> Val { ws = List.init (chunks width) (fun k -> load_word st id k); width })
  | Op ("~:", [ a ]) -> (
      match evalc st a with
      | Flag cc -> Flag (match cc with Z -> NZ | NZ -> Z | C -> NC | NC -> C | P -> NP | NP -> P | c -> c)
      | Val va ->
          let ws =
            List.mapi
              (fun k wa ->
                let m = mask (top_bits width k) in
                match wa with
                | Wi c -> Wi (lnot c land m)
                | Wr _ ->
                    let r = binop st ?dst:(if chunks width = 1 then dst else None) XOR wa (Wi m) in
                    release_w st wa;
                    r)
              va.ws
          in
          Val { ws; width })
  | Op ((("&:" | "|:" | "^:") as o), [ a; b ]) ->
      let f = match o with "&:" -> B.AND | "|:" -> OR | _ -> XOR in
      let va = eval st a in
      let vb = eval st b in
      let ws =
        List.mapi
          (fun k (wa, wb) ->
            let r = binop st ?dst:(if chunks width = 1 then dst else None) f wa wb in
            release_w st wa;
            release_w st wb;
            ignore k;
            r)
          (List.combine va.ws vb.ws)
      in
      Val { ws; width }
  | Op ((("+:" | "-:") as o), [ a; b ]) ->
      if width = 1 then evalc st ?dst { x with e = Op ("^:", [ a; b ]) }
      else
        let va = eval st a in
        let vb = eval st b in
        let n = chunks width in
        let ws =
          List.mapi
            (fun k (wa, wb) ->
              let f = match (o, k) with "+:", 0 -> B.ADD | "+:", _ -> ADDC | _, 0 -> SUB | _ -> SUBC in
              let ra, own = reg_of st wa in
              let d = if n = 1 && dst <> None then Option.get dst else alloc st in
              alu st f d ra (src_of wb);
              if own then release st ra;
              release_w st wa;
              release_w st wb;
              let tb = top_bits width k in
              if tb < 16 then alu st AND d d (I (mask tb));
              Wr (d, not (n = 1 && dst <> None)))
            (List.combine va.ws vb.ws)
        in
        Val { ws; width }
  | Op ((("==:" | "<:") as o), [ a; b ]) ->
      let va = eval st a in
      let vb = eval st b in
      List.iteri
        (fun k (wa, wb) ->
          let wa, wb = if o = "==:" then (match (wa, wb) with Wi _, Wr _ -> (wb, wa) | _ -> (wa, wb)) else (wa, wb) in
          let ra, own = reg_of st wa in
          emit st (Alu { f = (if k = 0 then CMP else CMPC); rd = 0; ra; b = src_of wb; aux = 0 });
          if own then release st ra)
        (List.combine va.ws vb.ws);
      release_ws st va.ws;
      release_ws st vb.ws;
      Flag (if o = "==:" then Z else C)
  | Op (o, _) -> unsupported "barrel: operator %s" o
  | Mux (s, cases) -> Val (mux st ?dst s cases width)
  | Select (a, hi, lo) -> Val (select st ?dst a hi lo)
  | Concat l -> Val (concat st l width)
  | Shift (amt, l) -> Val (shift st amt l width)
  | Is (p, lvl) ->
      let d = dst_or_alloc st dst in
      emit st (Rdp { rd = d; p = pin_no st p });
      if lvl = Low then alu st XOR d d (I 1);
      Val { ws = [ Wr (d, dst = None) ]; width = 1 }
  | Rises _ | Falls _ | Stable _ | Has_data _ | Has_room _ ->
      let d = dst_or_alloc st dst in
      (* an edge in an expression: its entry's level (a pulse), as the reference's one-cycle edge *)
      let src =
        match x.e with
        | Has_data _ | Has_room _ -> event st x
        | _ -> use_src st (match cond_net st (fun () -> Cond_net.use st.cn x) with Fired k -> Level k | u -> u)
      in
      emit st (Evt { rd = d; src });
      Val { ws = [ Wr (d, dst = None) ]; width = 1 }
  (* lx-data *)
  | Index (t, i) -> Val (index st ?dst t i)
  (* /lx-data *)

(* a 1-bit test into the flags: Z set when [x] is 0, unless a Flag *)
and test st (x : expr) : B.cc =
  match evalc st x with
  | Flag cc -> cc
  | Val v ->
      let w0 = List.hd v.ws in
      let r, own = reg_of st w0 in
      alu st CMP 0 r (I 0);
      if own then release st r;
      release_w st w0;
      NZ

and mux st ?dst s cases width =
  let n = List.length cases in
  let all_const = List.for_all (fun (c : expr) -> match c.e with Const _ -> true | _ -> false) cases in
  if n > 2 && all_const && chunks width = 1 then (
    (* a table in the data page *)
    let vs = eval st s in
    let r, own = reg_of st (List.hd vs.ws) in
    let d = dst_or_alloc st dst in
    emit st (Ldx { rd = d; ra = r; off = 0x200 + st.tables });
    st.table_data <- (st.tables, List.map (fun (c : expr) -> match c.e with Const b -> int_of_string ("0b" ^ b) land 0xFFFF | _ -> 0) cases) :: st.table_data;
    st.tables <- st.tables + n;
    if own then release st r;
    release_ws st vs.ws;
    { ws = [ Wr (d, dst = None) ]; width })
  else if n = 2 then (
    let vc = List.map (eval st) cases in
    let cc = test st s in
    (* SEL rd := cond ? ra : rb; cond Z (aux 0) or C (aux 1); cc true -> case 1 *)
    let ws =
      List.mapi
        (fun k _ ->
          let c0 = List.nth (List.nth vc 0).ws k and c1 = List.nth (List.nth vc 1).ws k in
          match (c0, c1) with
          | Wi a, Wi b when a = b -> Wi a
          | _ ->
              let on_c, t, f = match cc with Z -> (0, c1, c0) | NZ -> (0, c0, c1) | C -> (1, c1, c0) | NC -> (1, c0, c1) | _ -> (0, c0, c1) in
              let rt, ot = reg_of st t in
              let rf, of_ = reg_of st f in
              let d = if chunks width = 1 && dst <> None then Option.get dst else alloc st in
              alux st SEL d rt (R rf) on_c;
              if ot then release st rt;
              if of_ then release st rf;
              Wr (d, not (chunks width = 1 && dst <> None)))
        (List.nth vc 0).ws
    in
    List.iter (fun v -> release_ws st v.ws) vc;
    { ws; width })
  else
    (* chain: acc := case 0; for i: CMP s, i; SEL *)
    let vs = eval st s in
    let sr, sown = reg_of st (List.hd vs.ws) in
    let first = eval st (List.hd cases) in
    let accs = List.map (fun w -> owned st w) first.ws in
    List.iteri
      (fun i (c : expr) ->
        if i > 0 then (
          let vc = eval st c in
          alu st CMP 0 sr (I i);
          List.iteri
            (fun k a ->
              let ra, own = reg_of st (List.nth vc.ws k) in
              alux st SEL a ra (R a) 0;
              if own then release st ra)
            accs;
          release_ws st vc.ws))
      cases;
    if sown then release st sr;
    release_ws st vs.ws;
    { ws = List.map (fun r -> Wr (r, true)) accs; width }

(* lx-data: a table element. A constant table is in the LDX table region
   (Barrel_layout.table_base), a var or host array in the page (LDX at
   Barrel_layout.page_rel + its offset); each has a zero element after its
   last, so an index past the end is clamped to it (CMP, SEL: no branch)
   unless the index's range is inside the table. A constant index is
   folded. *)
and lx_table_at st (t : table) =
  match t.tkind with
  | `Const vs -> (
      match List.assoc_opt t.tbl_id st.lxd.arrs with
      | Some (_, off) -> off
      | None ->
          let ne = chunks t.elt in
          let words = List.concat_map (fun b -> List.map (function Wi c -> c land 0xFFFF | Wr _ -> 0) (const_words b t.elt)) vs @ List.init ne (fun _ -> 0) in
          let off = Barrel_layout.table_base + st.tables in
          st.table_data <- (st.tables, words) :: st.table_data;
          st.tables <- st.tables + List.length words;
          st.lxd.arrs <- (t.tbl_id, (t, off)) :: st.lxd.arrs;
          off)
  | `Var | `Param -> (
      match List.assoc_opt t.tbl_id st.lxd.arrs with
      | Some (_, off) -> off
      | None ->
          (* the elements, the zero pad, the trash element a store past the end writes *)
          let ne = chunks t.elt in
          let off = Barrel_layout.page_rel + st.page in
          st.page <- st.page + ((t.len + 2) * ne);
          st.lxd.arrs <- (t.tbl_id, (t, off)) :: st.lxd.arrs;
          off)

(* the element's address register (owned): the index clamped to [last] (LDI, CMP, SEL)
   (the pad: len, or the trash: len + 1) and scaled by the words an element *)
and lx_addr st (t : table) (i : expr) ~last =
  if i.width > 16 then unsupported "barrel: %s: an index over 16 bits" t.tbl_name;
  let ne = chunks t.elt in
  if ne > 2 then unsupported "barrel: %s: elements over 32 bits" t.tbl_name;
  let vi = eval st i in
  let a =
    match List.hd vi.ws with
    | Wi c ->
        let a = alloc st in
        emit st (Ldi { rd = a; imm = ne * min c last });
        a
    | Wr (r, own) ->
        let a =
          if (1 lsl i.width) <= t.len then if own then r else owned st (Wr (r, false))
          else (
            let a = alloc st in
            emit st (Ldi { rd = a; imm = last });
            emit st (Alu { f = CMP; rd = 0; ra = r; b = I t.len; aux = 0 });
            (* C (the borrow): r < len; SEL on C takes a register *)
            alux st SEL a r (R a) 1;
            if own then release st r;
            a)
        in
        if ne = 2 then alu st ADD a a (R a);
        a
  in
  a

and index st ?dst (t : table) (i : expr) : v =
  let ne = chunks t.elt in
  match (t.tkind, match i.e with Const b -> Some b | _ -> None) with
  | `Const vs, Some b ->
      let k = int_of_string ("0b" ^ b) in
      if k >= t.len then { ws = List.init ne (fun _ -> Wi 0); width = t.elt } else { ws = const_words (List.nth vs k) t.elt; width = t.elt }
  | _ ->
      let base = lx_table_at st t in
      let a = lx_addr st t i ~last:t.len in
      let ws =
        List.init ne (fun k ->
            let d = if ne = 1 then dst_or_alloc st dst else alloc st in
            emit st (Ldx { rd = d; ra = a; off = base + k });
            Wr (d, not (ne = 1 && dst <> None)))
      in
      release st a;
      { ws; width = t.elt }
(* /lx-data *)

and select st ?dst a hi lo =
  let width = hi - lo + 1 in
  (* a var: only the words selected are loaded *)
  let va =
    match a.e with
    | Reg (_, _, id) ->
        let need = List.sort_uniq compare (List.init (hi - lo + 1) (fun i -> (lo + i) / 16)) in
        { ws = List.init (chunks a.width) (fun k -> if List.mem k need then load_word st id k else Wi 0); width = a.width }
    | _ -> eval st a
  in
  let word k = List.nth va.ws k in
  let ws =
    List.init (chunks width) (fun j ->
        let start = lo + (16 * j) in
        let len = min 16 (hi - start + 1) in
        let s = start / 16 and off = start mod 16 in
        let src = word s in
        match src with
        | Wi c when off + len <= 16 -> Wi ((c lsr off) land mask len)
        | _ ->
            if off = 0 && len >= top_bits va.width s then src
            else if off + len <= 16 then (
              let r, own = reg_of st src in
              let d = if chunks width = 1 && dst <> None then Option.get dst else alloc st in
              if off + len = 16 then alu st SHR d r (I off) else ext st d r off len;
              if own then release st r;
              Wr (d, not (chunks width = 1 && dst <> None)))
            else
              let r, own = reg_of st src in
              let d = alloc st in
              alu st SHR d r (I off);
              if own then release st r;
              let r2, own2 = reg_of st (word (s + 1)) in
              ins st d r2 (16 - off) (len - (16 - off));
              if own2 then release st r2;
              Wr (d, true))
  in
  (* release source temps not passed through *)
  List.iter (fun w -> if not (List.memq w ws) then release_w st w) va.ws;
  { ws; width }

and concat st l width =
  (* parts MSB first: the last at bit 0 *)
  let parts = List.rev l in
  let n = chunks width in
  let dest = Array.make n `Zero in
  let off = ref 0 in
  List.iter
    (fun (p : expr) ->
      let vp = match p.e with Const b -> { ws = const_words b p.width; width = p.width } | _ -> eval st p in
      (* place bits [0, p.width) of vp at !off *)
      let rec put pbit =
        if pbit < p.width then (
          let dbit = !off + pbit in
          let d = dbit / 16 and dpos = dbit mod 16 in
          let s = pbit / 16 and spos = pbit mod 16 in
          let len = min (16 - dpos) (min (16 - spos) (p.width - pbit)) in
          let sw = List.nth vp.ws s in
          (match (dest.(d), sw) with
          | `Zero, Wi c -> dest.(d) <- `Imm (((c lsr spos) land mask len) lsl dpos)
          | `Imm x, Wi c -> dest.(d) <- `Imm (x lor (((c lsr spos) land mask len) lsl dpos))
          | `Zero, Wr (r, _) when dpos = 0 && spos = 0 && len >= top_bits vp.width s -> dest.(d) <- `Alias (Wr (r, false))
          | _, Wr (r, _) -> (
              let t =
                match dest.(d) with
                | `Owned t -> t
                | `Alias w -> owned st w
                | `Imm x ->
                    let t = alloc st in
                    emit st (Ldi { rd = t; imm = x });
                    t
                | `Zero ->
                    let t = alloc st in
                    emit st (Ldi { rd = t; imm = 0 });
                    t
              in
              dest.(d) <- `Owned t;
              if spos = 0 then ins st t r dpos len
              else
                let u = alloc st in
                ext st u r spos len;
                ins st t u dpos len;
                release st u)
          | `Owned t, Wi c -> if c <> 0 then alu st OR t t (I (((c lsr spos) land mask len) lsl dpos))
          | `Alias w, Wi c ->
              let t = owned st w in
              if c <> 0 then alu st OR t t (I (((c lsr spos) land mask len) lsl dpos));
              dest.(d) <- `Owned t);
          put (pbit + len))
      in
      put 0;
      (* the part's temps: those not aliased *)
      List.iter
        (fun w ->
          match w with
          | Wr (r, true) -> if not (Array.exists (function `Alias (Wr (q, _)) -> q = r | _ -> false) dest) then release st r
          | _ -> ())
        vp.ws;
      (* an alias of an owned temp: keep it owned *)
      Array.iteri
        (fun i d ->
          match d with
          | `Alias (Wr (r, _)) when List.exists (function Wr (q, true) -> q = r | _ -> false) vp.ws -> dest.(i) <- `Owned r
          | _ -> ())
        dest;
      off := !off + p.width)
    parts;
  let ws = Array.to_list (Array.map (function `Zero -> Wi 0 | `Imm x -> Wi x | `Alias w -> w | `Owned t -> Wr (t, true)) dest) in
  { ws; width }

and shift st amt l width =
  (* sll or srl by a run-time amount: tell them apart by the 1-shifted value *)
  let base = List.hd l in
  let left = match l with _ :: { e = Concat (_ :: _ as parts); _ } :: _ -> (match (List.nth parts (List.length parts - 1)).e with Const _ -> true | _ -> false) | _ -> true in
  if chunks width > 1 then (
    (* two words: shift both, carry the crossing bits (SHL/SHR by the amount, and the complement) *)
    let vb = eval st base in
    let va = eval st amt in
    let ar, aown = reg_of st (List.hd va.ws) in
    let lo = owned st (List.nth vb.ws 0) and hi = owned st (List.nth vb.ws 1) in
    (* r4-skip: by s = a mod 16 (the ALU shifts by the amount's low 4
       bits), the crossing bits by (x >> 1) >> (15 - s) (0 at s = 0), then
       a word over at a >= 16, and 0 at a >= 32 (was: hi or lo at a = 0, and
       a mod 16 for a >= 16) *)
    let t = alloc st and m = alloc st and s = alloc st in
    alu st AND s ar (I 15);
    alu st XOR m s (I 15);
    if left then alu st SHR t lo (I 1) else alu st SHL t hi (I 1);
    if left then (
      alu st SHR t t (R m);
      alu st SHL hi hi (R s);
      alu st OR hi hi (R t);
      alu st SHL lo lo (R s))
    else (
      alu st SHL t t (R m);
      alu st SHR lo lo (R s);
      alu st OR lo lo (R t);
      alu st SHR hi hi (R s));
    release st s;
    (* a >= 16: a word over (C: a < 16) *)
    emit st (Ldi { rd = t; imm = 0 });
    emit st (Alu { f = CMP; rd = 0; ra = ar; b = I 16; aux = 0 });
    if left then (
      alux st SEL hi hi (R lo) 1;
      alux st SEL lo lo (R t) 1)
    else (
      alux st SEL lo lo (R hi) 1;
      alux st SEL hi hi (R t) 1);
    if 1 lsl amt.width > 32 then (
      emit st (Alu { f = CMP; rd = 0; ra = ar; b = I 32; aux = 0 });
      alux st SEL hi hi (R t) 1;
      alux st SEL lo lo (R t) 1);
    if left && width < 32 then alu st AND hi hi (I (mask (width - 16)));
    release st t;
    release st m;
    if aown then release st ar;
    release_ws st va.ws;
    { ws = [ Wr (lo, true); Wr (hi, true) ]; width })
  else
    let vb = eval st base in
    let va = eval st amt in
    let r, own = reg_of st (List.hd vb.ws) in
    let ar, aown = reg_of st (List.hd va.ws) in
    let d = alloc st in
    alu st (if left then SHL else SHR) d r (R ar);
    (* r4-skip: a >= 16 is 0 (the ALU shifts by a mod 16) *)
    if 1 lsl amt.width > 16 then (
      let z = alloc st in
      emit st (Ldi { rd = z; imm = 0 });
      emit st (Alu { f = CMP; rd = 0; ra = ar; b = I 16; aux = 0 });
      alux st SEL d d (R z) 1;
      release st z);
    if left && width < 16 then alu st AND d d (I (mask width));
    if own then release st r;
    if aown then release st ar;
    release_ws st vb.ws;
    release_ws st va.ws;
    { ws = [ Wr (d, true) ]; width }

(* ---------------- Wide values, a word at a time ---------------- *)

(* an expression whose result words each need only a few source words *)
let rec word_local (x : expr) =
  x.width <= 16
  ||
  match x.e with
  | Const _ | Reg _ -> true
  | Concat l -> List.for_all word_local l
  | Select (a, _, _) -> word_local a
  | Op (("&:" | "|:" | "^:" | "~:"), l) -> List.for_all word_local l
  | _ -> false

(* the var words an expression's word k reads *)
let rec word_reads (x : expr) k : (int * int) list =
  let rng off len = List.sort_uniq compare (List.init len (fun i -> (off + i) / 16)) in
  if x.width <= 16 then (
    let acc = ref [] in
    let rec all (y : expr) = (match y.e with Reg (_, _, id) -> acc := List.init (chunks y.width) (fun j -> (id, j)) @ !acc | _ -> ()); List.iter all (T.sub_exprs y) in
    if k = 0 then all x;
    !acc)
  else
    match x.e with
    | Reg (_, _, id) -> [ (id, k) ]
    | Const _ -> []
    | Op (_, l) -> List.concat_map (fun a -> word_reads a k) l
    | Select (a, hi, lo) ->
        let off = lo + (16 * k) in
        let len = max 0 (min 16 (hi - off + 1)) in
        List.concat_map (fun j -> word_reads a j) (rng off len)
    | Concat l ->
        let parts = List.rev l in
        let off = ref 0 in
        List.concat_map
          (fun (p : expr) ->
            let o = !off in
            off := !off + p.width;
            let lo = max o (16 * k) and hi = min (o + p.width) (16 * (k + 1)) in
            if lo < hi then List.concat_map (fun j -> word_reads p j) (rng (lo - o) (hi - lo)) else [])
          parts
    | _ -> []

let rec eval_word st (x : expr) k : w =
  if x.width <= 16 then if k = 0 then List.hd (eval st x).ws else Wi 0
  else if 16 * k >= x.width then Wi 0
  else
    match x.e with
    | Const b -> List.nth (const_words b x.width) k
    | Reg (_, _, id) -> load_word st id k
    | Op ("~:", [ a ]) ->
        let w = eval_word st a k in
        let r = binop st XOR w (Wi (mask (top_bits x.width k))) in
        release_w st w;
        r
    | Op ((("&:" | "|:" | "^:") as o), [ a; b ]) ->
        let f = match o with "&:" -> B.AND | "|:" -> OR | _ -> XOR in
        let wa = eval_word st a k in
        let wb = eval_word st b k in
        let r = binop st f wa wb in
        release_w st wa;
        release_w st wb;
        r
    | Select (a, hi, lo) ->
        let off = lo + (16 * k) in
        get_bits st a off (min 16 (hi - off + 1))
    | Concat l ->
        let parts = List.rev l in
        let dest = ref `Zero in
        let off = ref 0 in
        List.iter
          (fun (p : expr) ->
            let o = !off in
            off := !off + p.width;
            let lo = max o (16 * k) and hi = min (o + p.width) (16 * (k + 1)) in
            if lo < hi then (
              let piece = get_bits st p (lo - o) (hi - lo) in
              let pos = lo - (16 * k) in
              match (!dest, piece) with
              | `Zero, Wi c -> dest := `Imm (c lsl pos)
              | `Imm x, Wi c -> dest := `Imm (x lor (c lsl pos))
              | `Owned t, Wi c -> if c <> 0 then alu st OR t t (I ((c lsl pos) land 0xFFFF))
              | d, Wr (r, own) ->
                  let t =
                    match d with
                    | `Owned t -> t
                    | `Imm x ->
                        let t = alloc st in
                        emit st (Ldi { rd = t; imm = x });
                        t
                    | `Zero ->
                        let t = alloc st in
                        emit st (Ldi { rd = t; imm = 0 });
                        t
                  in
                  ins st t r pos (hi - lo);
                  if own then release st r;
                  dest := `Owned t))
          parts;
        (match !dest with `Zero -> Wi 0 | `Imm x -> Wi x | `Owned t -> Wr (t, true))
    | _ -> unsupported "barrel: a wide value that is not word-local"

(* bits [off, off + len) of x, len <= 16, as a word *)
and get_bits st (x : expr) off len : w =
  let s = off / 16 and pos = off mod 16 in
  let w0 = eval_word st x s in
  match w0 with
  | Wi c when pos + len <= 16 -> Wi ((c lsr pos) land mask len)
  | _ ->
      if pos = 0 && len >= top_bits x.width s then w0
      else if pos + len <= 16 then (
        let r, own = reg_of st w0 in
        let d = alloc st in
        if pos + len = 16 then alu st SHR d r (I pos) else ext st d r pos len;
        if own then release st r;
        release_w st w0;
        Wr (d, true))
      else
        let r, own = reg_of st w0 in
        let d = alloc st in
        alu st SHR d r (I pos);
        if own then release st r;
        release_w st w0;
        let w1 = eval_word st x (s + 1) in
        let r1, own1 = reg_of st w1 in
        ins st d r1 (16 - pos) (len - (16 - pos));
        if own1 then release st r1;
        release_w st w1;
        Wr (d, true)

let () =
  eval_ws_ref := (fun st x -> (eval st x).ws);
  clamp_ref := fun st r m -> clamp st r m ~up:false

(* ---------------- Assignment ---------------- *)

let rec dest_parts (d : expr) = match d.e with Concat l -> List.concat_map dest_parts l | Reg _ -> [ d ] | _ -> unsupported "barrel: assignment into %s" (show_cond d)

(* a store into a var a watched condition reads: its soft flag follows
   (PCFGI 24 SFLG: set or clear mask; the image renumbers the flags), and
   the held entries that read it restart (a CLR of their counters) *)
let sflag_update ?v st id =
  match List.find_index (( = ) id) st.cn.flags with
  | Some j when j < 8 ->
      let sflg m = emit st (Pcfg { p = B.cond_port 0; reg = B.ca_sflg; sub = 0; b = I m }) in
      (match v with
      | Some (Wi c) -> sflg (if c land 1 = 1 then 1 lsl j else 1 lsl (8 + j))
      | _ ->
          let w = match v with Some w -> w | None -> load_word st id 0 in
          let r, own = reg_of st w in
          let l0 = label st and l1 = label st in
          alu st CMP 0 r (I 0);
          if own then release st r;
          if v = None then release_w st w;
          emit st (B { cc = Z; target = l0 });
          sflg (1 lsl j);
          emit st (Jmp { target = l1 });
          place st l0;
          sflg (1 lsl (8 + j));
          place st l1);
      let rs = Cond_net.restarted st.cn id in
      (* r3-g: and the fired bit of a long stable's P (Cond_net); a P pulse
         in the CLR's cycle keeps it (and Y counts it): then once more *)
      let pf = Cond_net.restarted_fired st.cn id in
      let clr () = emit st (Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I (List.fold_left (fun m k -> m lor (1 lsl (8 + k))) (List.fold_left (fun m k -> m lor (1 lsl k)) 0 pf) rs) }) in
      if rs <> [] then clr ();
      List.iter
        (fun k ->
          let r = alloc st and ok = label st in
          emit st (Evt { rd = r; src = B.src_fired k });
          alu st CMP 0 r (I 0);
          release st r;
          emit st (B { cc = Z; target = ok });
          clr ();
          place st ok)
        pf
      (* /r3-g *)
  | Some _ -> issue st "more than 8 vars in watched conditions (soft flags)"
  | None -> ()

let assign st (d : expr) (x : expr) =
  match dest_parts d with
  | [ { e = Reg (_, _, id); width } ] when width > 32 && word_local x ->
      (* a word at a time, in an order that reads each old word before it is written *)
      let n = chunks width in
      let valid order =
        let written = ref [] in
        List.for_all
          (fun k ->
            let ok = List.for_all (fun (i, j) -> not (i = id && List.mem j !written)) (word_reads x k) in
            written := k :: !written;
            ok)
          order
      in
      let up = List.init n Fun.id in
      let order = if valid up then Some up else if valid (List.rev up) then Some (List.rev up) else None in
      (match order with
      | Some order ->
          List.iter
            (fun k ->
              let w = eval_word st x k in
              store_word st id k w;
              release_w st w)
            order
      | None ->
          (* through the page's spare words: each result word first, then copy *)
          let tmp = st.page in
          st.page <- st.page + n;
          List.iter
            (fun k ->
              let w = eval_word st x k in
              let r, own = reg_of st w in
              emit st (St { rd = r; off = tmp + k });
              if own then release st r;
              release_w st w)
            up;
          List.iter
            (fun k ->
              let r = alloc st in
              emit st (Ld { rd = r; off = tmp + k });
              store_word st id k (Wr (r, true));
              release st r)
            up);
      sflag_update st id
  | [ ({ e = Reg (_, _, id); width } as dr) ] ->
      (* compute straight into a promoted single word *)
      let dst = match home st id 0 with Hreg r when chunks width = 1 -> Some r | _ -> None in
      ignore dr;
      let v = eval st ?dst x in
      List.iteri (fun k w -> store_word st id k w) v.ws;
      (match v.ws with [ w ] when width = 1 && List.mem id st.cn.flags -> sflag_update ~v:w st id | _ -> sflag_update st id);
      release_ws st v.ws
  | parts
    when word_local x
         && x.width > 16
         && List.for_all (function { e = Reg _; _ } -> true | _ -> false) parts
         &&
         let ids = List.filter_map (function { e = Reg (_, _, id); _ } -> Some id | _ -> None) parts in
         let rec reads (y : expr) = (match y.e with Reg (_, _, id) -> [ id ] | _ -> []) @ List.concat_map reads (T.sub_exprs y) in
         not (List.exists (fun id -> List.mem id ids) (reads x)) ->
      (* a split of a wide value into vars it does not read: each var word
         from the few source words it needs *)
      let off = ref 0 in
      List.iter
        (fun (p : expr) ->
          match p.e with
          | Reg (_, _, id) ->
              for k = 0 to chunks p.width - 1 do
                let len = min 16 (p.width - (16 * k)) in
                let w = get_bits st x (!off + (16 * k)) len in
                store_word st id k w;
                release_w st w
              done;
              off := !off + p.width;
              sflag_update st id
          | _ -> ())
        (List.rev parts)
  | parts ->
      let v = eval st x in
      (* split: the last part is the low bits *)
      let off = ref 0 in
      List.iter
        (fun (p : expr) ->
          match p.e with
          | Reg (_, _, id) ->
              let sub = select st { e = Const "0"; width = 1 } 0 0 in
              ignore sub;
              for k = 0 to chunks p.width - 1 do
                let start = !off + (16 * k) in
                let len = min 16 (p.width - (16 * k)) in
                let s = start / 16 and pos = start mod 16 in
                let w = List.nth v.ws s in
                let piece =
                  match w with
                  | Wi c -> Wi ((c lsr pos) land mask len)
                  | Wr (r, _) ->
                      if pos = 0 && len = 16 then w
                      else if pos + len <= 16 then (
                        let t = alloc st in
                        ext st t r pos len;
                        Wr (t, true))
                      else
                        let t = alloc st in
                        alu st SHR t r (I pos);
                        let r2, own = reg_of st (List.nth v.ws (s + 1)) in
                        ins st t r2 (16 - pos) (len - (16 - pos));
                        if own then release st r2;
                        Wr (t, true)
                in
                store_word st id k piece;
                if piece != w then release_w st piece
              done;
              off := !off + p.width;
              sflag_update st id
          | _ -> ())
        (List.rev parts);
      release_ws st v.ws

(* ---------------- Branch tests ---------------- *)

let neg (cc : B.cc) : B.cc = match cc with Z -> NZ | NZ -> Z | C -> NC | NC -> C | P -> NP | NP -> P | c -> c

(* jump to [l] when [c] is false *)
let rec jump_false st (c : expr) l =
  match c.e with
  | Op ("~:", [ a ]) -> jump_true st a l
  | Op ("&:", [ a; b ]) when c.width = 1 ->
      jump_false st a l;
      jump_false st b l
  | Op ("|:", [ a; b ]) when c.width = 1 ->
      let t = label st in
      jump_true st a t;
      jump_false st b l;
      place st t
  | Reg (_, _, id) -> (
      match home st id 0 with
      | Hreg r -> emit st (Bi { kind = Beq; ra = r; imm = 0; target = l })
      | Hpage off ->
          let r = alloc st in
          emit st (Ld { rd = r; off });
          emit st (Bi { kind = Beq; ra = r; imm = 0; target = l });
          release st r)
  | _ when bi_test st c ~jump_if:false l -> ()
  | _ ->
      let cc = test st c in
      emit st (B { cc = neg cc; target = l })

(* a compare with a small constant as one BEQI / BNEI / BLTUI *)
and bi_test st (c : expr) ~jump_if l =
  let small (x : expr) = match T.const_value x with Some v when x.width <= 16 && v >= 0 && v <= 255 -> Some v | _ -> None in
  let one (x : expr) = x.width <= 16 && small x = None in
  let go (a : expr) kind imm =
    let v = eval st a in
    let r, own = reg_of st (List.hd v.ws) in
    emit st (Bi { kind; ra = r; imm; target = l });
    if own then release st r;
    release_ws st v.ws;
    true
  in
  match c.e with
  | Op ("==:", [ a; b ]) when one a && small b <> None -> go a (if jump_if then Beq else Bne) (Option.get (small b))
  | Op ("==:", [ b; a ]) when one a && small b <> None -> go a (if jump_if then Beq else Bne) (Option.get (small b))
  (* a < k *)
  | Op ("<:", [ a; b ]) when jump_if && one a && small b <> None -> go a Bltu (Option.get (small b))
  (* not (k < a): a < k + 1 *)
  | Op ("<:", [ b; a ]) when (not jump_if) && one a && (match small b with Some v -> v < 255 | None -> false) -> go a Bltu (Option.get (small b) + 1)
  | _ -> false

and jump_true st (c : expr) l =
  match c.e with
  | Op ("~:", [ a ]) -> jump_false st a l
  | Op ("|:", [ a; b ]) when c.width = 1 ->
      jump_true st a l;
      jump_true st b l
  | Op ("&:", [ a; b ]) when c.width = 1 ->
      let f = label st in
      jump_false st a f;
      jump_true st b l;
      place st f
  | Reg (_, _, id) -> (
      match home st id 0 with
      | Hreg r -> emit st (Bi { kind = Bne; ra = r; imm = 0; target = l })
      | Hpage off ->
          let r = alloc st in
          emit st (Ld { rd = r; off });
          emit st (Bi { kind = Bne; ra = r; imm = 0; target = l });
          release st r)
  | _ when bi_test st c ~jump_if:true l -> ()
  | _ ->
      let cc = test st c in
      emit st (B { cc; target = l })

(* ---------------- Timing helpers ---------------- *)

(* r4-tvfix: the ~else_ labels a branch between an IN and a word
   hoisted ahead of it jumps to (hoist_after_in), per lowering *)
let ahead_aborts : (st * int) list ref = ref []

let rec event_ev st kind bits =
  flush_pack st;
  let kind = match (kind, st.acc) with Ev_out, B.Out { f = { keep = true; seg = false; _ }; _ } :: _ when bits > 0 -> Ev_cap | _ -> kind in
  match st.cur with
  | Some x ->
      if not ((kind = Ev_out || kind = Ev_cap) && hoist_out st x kind bits) then (
        x.x_trace <- Ev { kind; bits; pre = List.rev st.acc } :: x.x_trace;
        st.acc <- []);
      (* a split field's late bits: read right after the send's first word *)
      (match st.split with Some s when (kind = Ev_out || kind = Ev_cap) && s.sx == x -> split_flush st | _ -> ());
      (match st.drain with Some (dx, _, _) when (kind = Ev_out || kind = Ev_cap) && dx == x && bits > 0 -> drain_flush st | _ -> ())
  | None -> st.acc <- []

and drain_flush st =
  match st.drain with
  | None -> ()
  | Some (x, p, k) ->
      st.drain <- None;
      let cur = st.cur in
      st.cur <- Some x;
      let t = alloc st in
      emit st (In { r = t; p; n = N k; al = Lsb });
      event_ev st Ev_rd k;
      release st t;
      st.cur <- cur

(* A send's released OUT (no data driven: a read's clocks, a turnaround)
   goes before the IN just before it on its port, with only register ops
   between: the port keeps clocking while the thread waits for the IN's
   word and works on it (the item ahead). Only the IN's own word may be
   unread when it is hoisted (the port holds one result). *)
and hoist_out st x kind bits = hoist_out0 st x kind bits || hoist_after_in st x kind bits

(* r4-slots: a send's released OUT that cannot go before the IN before it
   (its tests branch to the ~else_ between: MDIO's TA bit, expect gnd,
   then the value; or the IN's word is 1 bit, a keep word in its last bit
   all the time, so tport takes nothing behind it) goes right after the
   IN, ahead of the IN's tests: the item is in the port by the next bit
   (the else path aborts the port). *)
and hoist_after_in st x _kind _bits =
  match (st.acc, x.x_trace) with
  | (B.Out { p; r = outr; f = { tx = false; seg = false; mon = false; arb = false; _ }; _ } as out) :: between, Ev { kind = Ev_rd; pre = ipre; _ } :: _
    when (not x.x_recv) && between <> [] -> (
      match List.rev ipre with
      | B.In { p = ip; _ } :: _ when ip = p ->
          let abort l = List.exists (fun (p', _, _, _, l') -> p' = p && l' = l) st.elses in
          let ok (o : B.op) =
            (match o with
             | Alu _ | Ldi _ | Ld _ | St _ -> true
             | B { cc; target } -> cc <> B.Always && abort target
             | Bi { target; _ } -> abort target
             | _ -> false)
            && not (List.mem outr (B.effects o).w)
          in
          let rec strip ops rev =
            match (ops, rev) with
            | [], (C.Op (B.In _ as o) :: _ as r) when List.memq o ipre -> Some r
            | o :: os, C.Op o' :: r when o == o' -> strip os r
            | _ -> None
          in
          if not (List.for_all ok between) then false
          else (
            match strip (out :: between) st.c.rev with
            | Some r ->
                List.iter (fun (o : B.op) -> match o with B { target; _ } | Bi { target; _ } -> ahead_aborts := (st, target) :: !ahead_aborts | _ -> ()) between;
                st.c.rev <- List.map (fun o -> C.Op o) between @ [ C.Op out ] @ r;
                x.x_trace <- Ev { kind = _kind; bits = _bits; pre = [ out ] } :: x.x_trace;
                st.acc <- between;
                true
            | None -> false)
      | _ -> false)
  | _ -> false
(* /r4-slots *)

and hoist_out0 st x kind bits =
  let plain (o : B.op) = match o with Alu _ | Ldi _ | Ld _ | St _ | Ldx _ | Crc _ -> true | _ -> false in
  match (st.acc, x.x_trace) with
  | (B.Out { p; f = { tx = false; seg = false; mon = false; arb = false; _ }; _ } as out) :: between, Ev ({ kind = Ev_rd; pre = ipre; bits = ibits } as ie) :: rest
    when (not x.x_recv) && List.for_all plain between -> (
      match List.rev ipre with
      | (B.In { p = ip; _ } as inop) :: before when ip = p -> (
          (* the code: OUT, the ops between (newest first), the IN *)
          let rec strip ops rev =
            match (ops, rev) with
            | [], C.Op o :: r when o == inop -> Some r
            | o :: os, C.Op o' :: r when o == o' -> strip os r
            | _ -> None
          in
          (* captured bits not read before the IN (its own included) *)
          let rec occ acc = function
            | [] -> Some acc
            | Ev { kind = Ev_cap; bits; _ } :: t -> occ (acc + bits) t
            | Ev { kind = Ev_rd; bits; _ } :: t -> occ (acc - bits) t
            | Ev _ :: t -> occ acc t
            | Loop _ :: _ -> None
          in
          match (strip (out :: between) st.c.rev, occ 0 (List.rev rest)) with
          | Some r, Some o when o = ibits ->
              st.c.rev <- List.map (fun o -> C.Op o) between @ [ C.Op inop; C.Op out ] @ r;
              x.x_trace <- Ev { ie with pre = [ inop ] } :: Ev { kind; bits; pre = List.rev before @ [ out ] } :: rest;
              st.acc <- between;
              true
          | _ -> false)
      | _ -> false)
  (* r4-slots: a send's data keep word (a field read back, ~into: SPI's
     full duplex) goes before the IN of the keep word before it, as the
     released OUT above: tport takes no item while a keep word is in its
     last bit, and once its result is taken the next bit's start is
     closer than an IN, the OUT and the pipe (spi_controller's 3 bytes
     ~into: SCK paused at each byte). The ops between that do not use
     the IN's word (the next word's LD) go before the OUT; those that do
     (its ST) stay after the IN. *)
  | (B.Out { p; r = outr; f = { tx = true; keep = true; seg = false; mon = false; arb = false; _ }; _ } as out) :: between, Ev ({ kind = Ev_rd; pre = ipre; bits = ibits } as ie) :: rest
    when (not x.x_recv) && kind = Ev_cap && List.for_all plain between -> (
      match List.rev ipre with
      | (B.In { p = ip; r = inr; _ } as inop) :: before when ip = p -> (
          let rec strip ops rev =
            match (ops, rev) with
            | [], C.Op o :: r when o == inop -> Some r
            | o :: os, C.Op o' :: r when o == o' -> strip os r
            | _ -> None
          in
          let rec occ acc = function
            | [] -> Some acc
            | Ev { kind = Ev_cap; bits; _ } :: t -> occ (acc + bits) t
            | Ev { kind = Ev_rd; bits; _ } :: t -> occ (acc - bits) t
            | Ev _ :: t -> occ acc t
            | Loop _ :: _ -> None
          in
          (* program order: each op depends on the IN's word or not *)
          let dregs = ref [ inr ] and dep = ref [] and indep = ref [] and ok = ref true in
          let addr (o : B.op) = match o with Ld { off; _ } | St { off; _ } -> Some off | _ -> None in
          List.iter
            (fun (o : B.op) ->
              let e = B.effects o in
              if e.rf then ok := false;
              (match o with Ldx _ | Stx _ -> ok := false | _ -> ());
              if List.exists (fun r -> List.mem r !dregs) e.r then (
                dep := o :: !dep;
                dregs := e.w @ !dregs)
              else (
                (* it goes before the IN and the dependent ops before it *)
                if List.exists (fun r -> List.mem r !dregs) e.w then ok := false;
                List.iter
                  (fun d ->
                    let de = B.effects d in
                    if List.exists (fun r -> List.mem r de.r) e.w then ok := false;
                    match (addr o, addr d, o, d) with
                    | Some a, Some b, _, _ when a = b -> ok := false
                    | _, _, St _, _ | _, _, _, St _ -> ( match (addr o, addr d) with Some a, Some b when a <> b -> () | _ -> ok := false)
                    | _ -> ())
                  !dep;
                indep := o :: !indep))
            (List.rev between);
          if List.mem outr !dregs then ok := false;
          match (!ok, strip (out :: between) st.c.rev, occ 0 (List.rev rest)) with
          | true, Some r, Some o when o = ibits ->
              (* newest first: the dependent ops, the IN, the OUT, the others *)
              st.c.rev <- List.map (fun o -> C.Op o) !dep @ [ C.Op inop; C.Op out ] @ List.map (fun o -> C.Op o) !indep @ r;
              x.x_trace <- Ev { ie with pre = [ inop ] } :: Ev { kind; bits; pre = List.rev before @ List.rev !indep @ [ out ] } :: rest;
              st.acc <- !dep;
              true
          | _ -> false)
      | _ -> false)
  (* /r4-slots *)
  | _ -> false

(* the receive split's late read: IN t, rest; var := var << rest | t *)
and split_flush st =
  match st.split with
  | None -> ()
  | Some s ->
      st.split <- None;
      let cur = st.cur in
      if cur = None then st.cur <- Some s.sx;
      let t = alloc st in
      emit st (In { r = t; p = s.sp; n = N s.rest; al = Msb });
      event_ev st Ev_late s.rest;
      alu st SHL s.sr s.sr (I s.rest);
      alu st OR s.sr s.sr (R t);
      release st t;
      st.cur <- cur

(* worst of two arms: the trace and path of each (the transfer's, or
   between transfers the one the arms may continue) *)
(* r4-ahead: receive-ahead (tport.ml section 10, feature ahead: x9 keep).
   On a machine's uniform line whose receives all hunt one pattern (USB's
   SYNC end), the port hunts the next packet while the thread still works
   on the last one: the hunt item H (and the RX item N1 after it) is
   queued behind the last packet's EOP RX word (the lend end keeps it, and
   a hunt's reads restart in the EOP; the EOP word's result is taken at
   once, else H's would overrun it), or behind our own packet's last
   segment; a hunt site in a state entered so (wait for the start edge,
   hold, hunted receive) waits for H's result instead, and its receive
   starts with the IN. The machine lowering ([ah_setup]) finds the line
   and each state's entry (the port's state there); gotos convert (arm, or
   stop the port). The thread has until N1's end to take H's result and
   queue the item after N1 (KK + 6 bits on USB): the port holds one result
   and one item. *)
type ah = {
  ah_port : int;
  ah_line : line;
  ah_hp : string; (* the hunt pattern (the receives' constant) *)
  ah_pat : int; (* the hunt item's word (wire order) *)
  ah_w : int; (* its width *)
  ah_n1 : int option; (* the RX item after it, if not its width *)
  ah_u : expr; (* the lend ~until (USB's se0_seen) *)
}

(* the port's state, as the code being lowered knows it: A_eop, H and N1
   queued behind the packet's EOP word and that word taken, whether it
   ended on the net (lost: the EOP) not checked yet (the EOP wait checks
   it); A_armed, H and N1 queued, hunting, or found (their results to
   take) *)
type astate = A_eop | A_armed

let ahead : ah option ref = ref None
let ah_state : astate option ref = ref None
let ah_entry : (int * astate) list ref = ref [] (* the machine's states: their entry state (none: idle) *)
let ah_hook : (unit -> unit) option ref = ref None (* where a receive's frame ends (its last read, a frame-ending arm): queue H, take the EOP word, queue N1 *)
let ah_hooked = ref false (* the hook ran on the path of the receive being lowered *)
let ah_pre = ref false (* the receive being lowered finds its hunt and next item in the port *)

(* the port whose hunt is queued ahead: kept running through waits, holds
   and other ports' transfers *)
let ah_kept p = !ah_state <> None && (match !ahead with Some a -> a.ah_port = p | None -> false)
let ah_jumps (l : node list) = match List.rev l with (Goto _ | Fail _) :: _ -> true | _ -> false
let same_expr (a : expr) b = a == b || (try a = b with Invalid_argument _ -> false)
(* /r4-ahead *)

let fork ?dead st (f1 : unit -> unit) (f2 : unit -> unit) =
  let dead_f = match dead with Some d -> d | None -> fun () -> false in
  let xo = match (st.cur, st.last_line) with Some x, _ -> Some x | None, Some (_, x) -> Some x | None, None -> None in
  let get () = match xo with Some x -> x.x_trace | None -> [] in
  let acc0 = st.acc and tr0 = get () and pend0 = st.pend in
  let set_tr t = match xo with Some x -> x.x_trace <- t | None -> () in
  (* r4-ahead: each arm from the port's state before; after, the state of
     the arm that falls through (both: if they agree) *)
  let term () = match st.c.rev with C.Op (Jmp _ | Fail _ | Done | Ret | B { cc = Always; _ }) :: _ -> true | _ -> false in
  let ah0 = !ah_state in
  f1 ();
  let ad1 = match dead with Some _ -> None | None -> Some (term ()) in
  let ah1 = !ah_state in
  ah_state := ah0;
  let acc1 = st.acc and tr1 = get () and dead1 = dead_f () and pend1 = st.pend in
  st.acc <- acc0;
  st.pend <- pend0;
  set_tr tr0;
  f2 ();
  let ad2 = match dead with Some _ -> None | None -> Some (term ()) in
  let ah2 = !ah_state in
  let acc2 = st.acc and tr2 = get () and dead2 = dead_f () in
  (let d1 = Option.value ad1 ~default:dead1 and d2 = Option.value ad2 ~default:dead2 in
   ah_state := (if d1 then ah2 else if d2 then ah1 else if ah1 = ah2 then ah1 else None);
   match (!ahead, !ah_state) with
   | Some a, Some _ when not (List.mem a.ah_port st.rx_open) -> st.rx_open <- a.ah_port :: st.rx_open
   | _ -> ());
  (* a dead arm (ends the path) leaves no gap after the fork *)
  st.pend <- (if dead1 then st.pend else if dead2 then pend1 else merge_pend pend1 st.pend);
  let cost acc tr =
    let rec ev = function Ev e -> List.length e.pre | Loop { body; _ } -> List.fold_left (fun s t -> s + ev t) 0 body in
    (List.length tr, List.fold_left (fun s t -> s + ev t) (List.length acc) tr)
  in
  (* an arm that ends the path ([dead]: a FAIL, a goto) with no port event
     of its own: its ops come before no later item, so the other arm is the
     path the next items follow *)
  let quiet tr = List.length tr = List.length tr0 in
  if dead1 && quiet tr1 && not dead2 then (st.acc <- acc2; set_tr tr2)
  else if dead2 && quiet tr2 && not dead1 then (st.acc <- acc1; set_tr tr1)
  else if cost acc1 tr1 >= cost acc2 tr2 then (
    st.acc <- acc1;
    set_tr tr1)
  else (
    st.acc <- acc2;
    set_tr tr2)

(* the code so far ends in an op that does not fall through *)
let terminal_op st = match st.c.rev with C.Op (Jmp _ | Fail _ | Done | Ret | B { cc = Always; _ }) :: _ -> true | _ -> false

(* a branch's two arms, as steps: after it, a next send continues the
   line only if every arm that falls through leaves the same transfer
   open (else it starts afresh: its setup runs on each path) *)
let branch_arms st (fa : unit -> unit) (fb : unit -> unit) l_else l_end =
  let terminal () = match st.c.rev with C.Op (Jmp _ | Fail _ | Done | Ret | B { cc = Always; _ }) :: _ -> true | _ -> false in
  let ll = st.last_line in
  let ends = ref [] in
  (* the ports' state after the arms: what both arms that fall through leave *)
  let p0 = (st.pconf, st.rx_open, st.rxq) in
  let outs = ref [] in
  let save () = if not (terminal ()) then outs := (st.pconf, st.rx_open, st.rxq) :: !outs in
  (* arm a's end is checked before its JMP to the join *)
  let a_dead = ref false in
  (* r3-a: a held level goes on through each arm; after the join, arm
     a's if it has one (a second DRV on the other path is harmless) *)
  let h0 = st.held and keep_a = ref None in
  (* /r3-a *)
  (* r4-h3e2: each arm starts with the sends open before it; after the
     join, those either arm that falls through leaves open *)
  let tx0 = !open_tx and tx_out = ref [] in
  let se0 = !rx_self_end and se_out = ref None in
  let se_meet () = if not (terminal ()) then se_out := Some (match !se_out with None -> !rx_self_end | Some l -> List.filter (fun p -> List.mem p !rx_self_end) l) in
  (* /r4-h3e2 *)
  fork st ~dead:(let k = ref 0 in fun () -> incr k; if !k = 1 then !a_dead else terminal ())
    (fun () ->
      fa ();
      save ();
      a_dead := terminal ();
      if not (terminal ()) then tx_out := !open_tx (* r4-h3e2 *);
      se_meet () (* r4-h3e2 *);
      if not (terminal ()) then ends := st.last_line :: !ends;
      (* r3-a *)
      if not (terminal ()) then keep_a := st.held;
      let k0 = st.keep_held in
      st.keep_held <- true;
      (* /r3-a *)
      emit st (Jmp { target = l_end });
      (* r3-a *)
      st.keep_held <- k0;
      st.held <- None
      (* /r3-a *))
    (fun () ->
      st.last_line <- ll;
      (let a, b, c = p0 in st.pconf <- a; st.rx_open <- b; st.rxq <- c);
      st.held <- h0 (* r3-a *);
      open_tx := tx0 (* r4-h3e2 *);
      rx_self_end := se0 (* r4-h3e2 *);
      place st l_else;
      fb ();
      save ();
      if not (terminal ()) then tx_out := !tx_out @ !open_tx (* r4-h3e2 *);
      se_meet () (* r4-h3e2 *);
      if not (terminal ()) then ends := st.last_line :: !ends;
      (* r3-a: the arms' held levels differ: this arm's now *)
      (match (st.held, !keep_a) with
      | Some (p, _, x, _), Some (p', _, x', _) when not (p = p' && x == x') -> flush_held st
      | _ -> ()));
  (* r3-a *)
  (match (!keep_a, st.held) with
  | Some (p, lv, x, n), Some (_, _, _, n') -> st.held <- Some (p, lv, x, max n n')
  | Some h, None -> st.held <- Some h
  | None, _ -> ());
  (* /r3-a *)
  (match !outs with
  | [] -> let a, b, c = p0 in st.pconf <- a; st.rx_open <- b; st.rxq <- c
  | (a, b, c) :: more ->
      st.pconf <- List.fold_left (fun acc (a', _, _) -> List.filter (fun (p, c) -> List.assoc_opt p a' = Some c) acc) a more;
      st.rx_open <- List.sort_uniq compare (List.concat (b :: List.map (fun (_, b', _) -> b') more));
      st.rxq <- List.fold_left (fun acc (_, _, c') -> List.filter (fun (p, n) -> List.assoc_opt p c' = Some n) acc) c more);
  open_tx := List.sort_uniq compare !tx_out (* r4-h3e2 *);
  rx_self_end := (match !se_out with Some l -> l | None -> se0) (* r4-h3e2 *);
  let same a b = match (a, b) with Some (_, x), Some (_, y) -> x == y | None, None -> true | _ -> false in
  (st.last_line <- match !ends with [] -> None | e :: more -> if List.for_all (same e) more then e else None);
  place st l_end

(* a loop: [f] lowers one pass; its events become a Loop. [lead]: a pass
   that starts its path afresh (a bit subroutine's: [f] sets st.acc), so
   the ops on the path before the loop (the call and what comes before it)
   are an event of their own (Ev_ops) *)
let loop_trace ?(lead = false) st iters f =
  flush_pack st;
  split_flush st;
  drain_flush st;
  match st.cur with
  | None -> f (); flush_pack st
  | Some x ->
      if lead && st.acc <> [] then (
        x.x_trace <- Ev { kind = Ev_ops; bits = 0; pre = List.rev st.acc } :: x.x_trace;
        st.acc <- []);
      let before = x.x_trace in
      x.x_trace <- [];
      f ();
      flush_pack st;
      let body = List.rev x.x_trace in
      x.x_trace <- Loop { body; iters } :: before

(* ---------------- Frames ---------------- *)

(* lx-data: items of a by_receiver that holds only reserved bits *)
let lx_rsv_only = ref false

(* a receive's last item so far is our ACK (lx_ack below) *)
let lx_ack_end = ref false
(* /lx-data *)

type region = { crc : (int * int * int) option (* reg, width, poly ix *); par : int option (* parity reg *) }

type frame = {
  line : line;
  port : int;
  recv : bool; (* a receive *)
  mutable lsb : bool; (* lx-clock: mutable: a field ~order's own (item) *)
  mutable mon : bool;
  mutable arb : bool;
  mutable oe : bool; (* this side drives the current items *)
  mutable crcs : (int * int * bool) list; (* CRC register, poly ix, wide *)
  mutable pars : int list; (* parity registers *)
  mutable pending : bool list; (* constant bits to send, wire order *)
  mutable pend_skip : int; (* bits to read and drop *)
  mutable soft : soft option; (* inside stuffed: the subroutine *)
  mutable soft_regs : int list;
  mutable chars : ([ `Even | `Odd ] option * int * int option (* ok reg *) * int option (* else label *)) option;
  mutable char_bits : (w * int) list; (* data bits of the char being built, wire order *)
  nrzi : int option; (* level register *)
  mutable last_out : bool;
  mutable lost : int option; (* the lost-arbitration handler label *)
  (* r4-B *) mutable lost2 : (int * int * node) list; (* a later word's handler: label, its first word's bits, the region's first item (dropped there) *) (* /r4-B *)
  mutable stuff : (int * bool option) option; (* the stuffed region's after, value *)
  mutable preclk : int; (* released clocks already sent and captured, ahead of a branch (items) *)
  mutable hunted : int; (* the port's hunt word (bits), the first read's first bits *)
  mutable bitwise : bool;
      (* r4-slots: after a software hunt: the port's item is the hunt's 1-bit
         repeating word, and no item of another size can follow it in time
         (tport takes an item behind a 1-bit keep word only between its
         result's IN and the next bit's start: the IN's data comes 3 after
         the read, and the item is due 2 before the next bit), so the
         receive's reads go on with it, a bit a read (port_in) *)
  mutable ck_ahead : int; (* r4-slots: our clock without clock-out: clock bits queued for the reads to come *)
  cport : int option; (* our clock without clock-out: the clock pin's port, one item per word *)
  ckr : int; (* its register: the clock word (Manchester: all ones, idle low) *)
  mutable rxn : int option; (* a receive: the size of the repeating RX item queued *)
  mutable keep : bool; (* the words sent now are read back (a field's into) *)
  (* r3-de *) mutable seg0 : int; (* a release segment (ticks) before the first RX item, 0: none (transfer) *) (* /r3-de *)
}

let lanes (l : line) = T.lanes_of l

(* r4-usbfs: the port's line features (tport.ml section 9) for the transfer
   being lowered; [transfer] sets them around its items *)
let hw_stuff_port : int option ref = ref None (* this port stuffs the frame's stuffed region (x6) *)
let hw_lend : (int * expr) option ref = ref None (* this port's lend (x9 end) ends the stream with this ~until *)
let hw_stuff_else : int option ref = ref None (* the stuffed region's ~else_ block (a stuff error: flag mis) *)
let hw_lend_done = ref false (* the lend stream's exit read the flags (PSTAT) *)
let item_cont : node list ref = ref [] (* the frame's items after the one being lowered (items) *)
(* a CRC's check bits read with its last fields (a lend line: the read
   is waiting when they come, before the EOP's lend; feed and stores
   after it): the CRC's [over], its bits, the register read *)
let crc_tail : (node list * int * int option ref) option ref = ref None
let hw_line_on = ref false (* the transfer being lowered uses a line feature (only then the branch's early RX item) *)

(* The EOP latch: on a line whose receives end on a lend net (USB's
   se0_seen), the port's flag lost (an RX word ended on the net) records
   the EOP while the program is still on the frame's last fields. A wait
   for that net reads it (and the flags a receive's end PSTAT took, kept
   in a page word): a wait reached after the net was true and is again
   false (an op's issue latency against a 2-bit SE0) goes on at once,
   where the reference (no issue latency) waits from before it. *)
let eop_latch : (int * expr) option ref = ref None
let latch_id p = -1000 - p

(* a receive's end PSTAT: its flags, kept for the wait *)
let latch_save st p t = match !eop_latch with Some (q, _) when q = p -> store_word st (latch_id p) 0 (Wr (t, false)) | _ -> ()
(* /r4-usbfs *)


let flags fr = { B.no_flags with tx = fr.oe; keep = fr.keep || not fr.oe; mon = fr.mon && fr.oe; arb = fr.arb && fr.oe }
let msb fr = (not fr.lsb) && lanes fr.line = 1
let al fr : B.align = if lanes fr.line > 1 then Raw else if fr.lsb then Lsb else Msb

(* our clock without clock-out: the clock port's item for a word of n bits *)
let clock_item st fr (n : B.count) =
  (* r3-b1: last: our clock late (or done) is a pause, not an underrun (as
     with clock-out); a word queued in time follows on at once *)
  match fr.cport with Some cp -> emit st (Out { p = cp; r = fr.ckr; n; f = { B.tx_flags with last = true }; msb = false }) | None -> ()
(* /r3-b1 *)

(* lx-alpha: line ~inverted. The port has no invert bit (lang-ext ask 9):
   each data word is complemented in software, an XOR before its OUT (a tx
   item) and after its IN; the idle and rest levels and a character
   reader's start edge are the wire's (the logical idle's other level).
   Lowered on NRZ period lines of one wire; the rest is refused. *)
let wire_lv (l : line) lv = if not l.inverted then lv else match lv with Low -> High | High -> Low | Released -> Released
let wire_idle (l : line) = wire_lv l l.idle

let inverted_ok (l : line) ~hunt =
  if l.inverted then (
    let no what = unsupported "barrel: line ~inverted with %s: the port has no invert bit (docs/studies/lang-ext.md, ask 9); lowered on NRZ period lines only" what in
    (match l.timing with Period { resync = None; _ } -> () | Period _ -> no "~resync" | _ -> no "this timing");
    if l.coding <> Nrz then no "a line coding";
    if T.lanes_of l > 1 then no "lanes";
    if hunt then no "a hunt (the port matches wire bits)")
(* /lx-alpha *)

(* an item of a frame's port, with its clock *)
(* lx-clock: line ~de: the send's DE port, its registers (all ones, all
   zeros: -1 none), and the lead's AT of the DE port by the data port's
   AT (the lead's removal takes it too). The DE port mirrors the data
   port: the same a/b, a word of n ones for each driven data word (zeros
   for one this side reads, by_receiver), written just before it, every
   one last: DE is high exactly while tx drives, and the port's idle (low)
   at once after the last driven bit (no DRV, no underrun). *)
let de_cur : (int * int * int) option ref = ref None
let de_ats : (B.op * B.op) list ref = ref []
let not_lead a at o = o != a && o != at && not (List.exists (fun (k, d) -> k == at && d == o) !de_ats)

(* lx-clock: clocked_by ~release_at_edge: the port whose last driven bit
   releases at its next change edge (the ck port goes idle there by
   itself), waited for (PCFG to no register: until idle) before the next
   timed step, a step that is not a transfer, or the transaction's end;
   a transfer that goes on with the line drops it *)
let rae_wait : int option ref = ref None
let rae_flush st =
  match !rae_wait with
  | Some p ->
      rae_wait := None;
      emit st (Pcfg { p; reg = 3; sub = Pm.x_wait; b = R 0 })
  | None -> ()

let de_item st (f : B.pf) (n : B.count) =
  match !de_cur with
  | Some (p, ones, zeros) ->
      let r = if f.tx then ones else if zeros >= 0 then zeros else unsupported "barrel: internal: line ~de: no zeros register" in
      emit st (Out { p; r; n; f = { B.tx_flags with last = true }; msb = false })
  | None -> ()
(* /lx-clock *)

let out_item st fr ?(f = flags fr) ?(msb = msb fr) r (n : B.count) =
  (* lx-alpha: ~inverted: the word complemented (all 16: the port takes its n) *)
  let r, inv = if fr.line.inverted && f.tx && not f.seg then (let t = alloc st in alu st XOR t r (I 0xFFFF); (t, Some t)) else (r, None) in
  if not fr.recv then de_item st f n (* lx-clock *);
  emit st (Out { p = fr.port; r; n; f; msb });
  Option.iter (release st) inv;
  (* /lx-alpha *)
  clock_item st fr (match n with N k when lanes fr.line > 1 -> N (max 1 (k / lanes fr.line)) | n -> n)

(* NRZI of an n-bit word in place (register d), the level in [lvl] (0 or 0xFFFF) *)
let nrzi_tx ?last st fr d n =
  with_cat st "NRZI (inline)" @@ fun () ->
  match fr.nrzi with
  | None -> ()
  | Some lvl ->
      alu st XOR d d (I (mask n));
      List.iter
        (fun s ->
          alu st (if fr.lsb then SHL else SHR) 0 0 (I 0);
          ignore s)
        [];
      let t = alloc st in
      List.iter
        (fun s ->
          alu st (if fr.lsb then SHL else SHR) t d (I s);
          alu st XOR d d (R t))
        [ 1; 2; 4; 8 ];
      alu st XOR d d (R lvl);
      (* C := the last bit sent (shifts are by 0..15); [last]: a run-time
         count's (put_word_rt), into C through t *)
      (match last with
      | Some f -> f t
      | None -> if fr.lsb && n > 1 then alu st SHL t d (I (17 - n)) else alu st SHR t d (I 1));
      alu st SUBC lvl lvl (R lvl);
      release st t

let nrzi_rx st fr d n =
  with_cat st "NRZI (inline)" @@ fun () ->
  match fr.nrzi with
  | None -> ()
  | Some lvl ->
      (* r3-de: the level as nrzi_tx has it (0 or 0xFFFF, so a grid that
         goes on carries it either way); the word is low-aligned (IN: msb
         is the n bits MSB first, the first at n - 1): each bit's previous
         one, the first's the level *)
      let t = alloc st in
      if fr.lsb then (
        alu st SHL t d (I 1);
        alu st AND lvl lvl (I 1);
        alu st OR t t (R lvl))
      else (
        alu st SHR t d (I 1);
        alu st AND lvl lvl (I (1 lsl (n - 1)));
        alu st OR t t (R lvl));
      (* the level: C := the last bit (LSB first n - 1, MSB first 0), lvl := -C *)
      if fr.lsb && n > 1 then alu st SHL lvl d (I (17 - n)) else alu st SHR lvl d (I 1);
      alu st SUBC lvl lvl (R lvl);
      (* /r3-de *)
      alu st XOR d d (R t);
      alu st XOR d d (I (mask n));
      release st t

(* lx-data: a sum accumulator rides in fr.crcs with a negative poly index
   (its op, word and width): every word of [unit] bits fed is added in *)
let sum_code ~width ~unit (op : [ `Add | `Add_carry | `Xor ]) = -(1 + (match op with `Add -> 0 | `Add_carry -> 1 | `Xor -> 2) + (3 * ((unit - 1) + (32 * (width - 1)))))

let sum_of_code c =
  let c = -c - 1 in
  ((match c mod 3 with 0 -> `Add | 1 -> `Add_carry | _ -> `Xor), (c / 3 mod 32) + 1, (c / 96) + 1)

let sum_feed st acc code r n =
  let op, unit, width = sum_of_code code in
  if n mod unit <> 0 then unsupported "barrel: a sum fed %d bits at once (its word is %d bits; the lowering adds whole words only)" n unit;
  for j = 0 to (n / unit) - 1 do
    let t = alloc st in
    if j = 0 then alu st AND t r (I (mask unit)) else ext st t r (j * unit) unit;
    (match op with
    | `Xor -> alu st XOR acc acc (R t)
    | `Add ->
        alu st ADD acc acc (R t);
        if width < 16 then alu st AND acc acc (I (mask width))
    | `Add_carry ->
        alu st ADD acc acc (R t);
        if width = 16 then alu st ADDC acc acc (I 0)
        else (
          (* the carry out of [width] bits added back in *)
          alu st SHR t acc (I width);
          alu st AND acc acc (I (mask width));
          alu st ADD acc acc (R t)));
    release st t
  done
(* /lx-data *)

let rec crc_feed st fr r n =
  (* r4-t: inside chars, each character's data byte is fed once, by the
     character itself (emit_char, and the receive's char read, with
     [chars = None]); the field or stream word that makes it is not fed
     again (modbus: every request byte went into the CRC twice) *)
  if fr.chars <> None then () else crc_feed1 st fr r n

and crc_feed1 st fr r n =
  with_cat st "CRC and parity" @@ fun () ->
  (* lx-data: inside chars the bits are fed per character (emit_char,
     get_char_bits: with chars = None), not again per item *)
  if fr.chars = None then (
  List.iter (fun (acc, code, _) -> if code < 0 then sum_feed st acc code r n) fr.crcs;
  let fr = { fr with crcs = List.filter (fun (_, code, _) -> code >= 0) fr.crcs } in
  (* /lx-data *)
  (* data bits r[n-1:0] in line order: <= 8 per op *)
  (* r3-de: MSB first, the op steps over the top n bits of the byte
     (Bisa section 3): fewer than 8 (or 9 to 15 of the high byte) go there
     shifted, once for all the CRCs *)
  let al = if fr.crcs <> [] && (not fr.lsb) && n <> 8 && n < 16 then (
      let t = alloc st in
      alu st SHL t r (I (if n < 8 then 8 - n else 16 - n));
      Some t) else None in
  let ra = match al with Some t -> t | None -> r in
  (* /r3-de *)
  List.iter
    (fun (cr, pi, wide) ->
      if n <= 8 then emit st (Crc { rd = cr; rb = ra; n; lsb = fr.lsb; hi = false; poly = pi; wide })
      else if fr.lsb then (
        emit st (Crc { rd = cr; rb = r; n = 8; lsb = true; hi = false; poly = pi; wide });
        emit st (Crc { rd = cr; rb = r; n = n - 8; lsb = true; hi = true; poly = pi; wide }))
      else (
        emit st (Crc { rd = cr; rb = ra; n = n - 8; lsb = false; hi = true; poly = pi; wide });
        emit st (Crc { rd = cr; rb = r; n = 8; lsb = false; hi = false; poly = pi; wide })))
    fr.crcs;
  Option.iter (release st) al;
  List.iter
    (fun p ->
      let t = alloc st in
      alu st PAR t r (R 0);
      alu st XOR p p (R t);
      release st t)
    fr.pars)
(* /lx-data *)

(* ---- the port: one OUT / IN ---- *)

let use_else_junction = Rm.else_junction (* r4-fuzzfix: an ~else_ block's junction (else_label); the flag is the checker's *)
let use_pack = ref (flag "JS_BARREL_PACK" true) (* consecutive send items packed into one word *)

(* an item of n bits: register r or (Wi) a constant *)
let rec port_put st fr (w : w) n =
  let packable = !use_pack && fr.lsb && fr.oe && fr.soft = None && fr.chars = None && fr.nrzi = None && (not fr.keep) && lanes fr.line = 1 && n < 16 in
  let f = flags fr and m = msb fr in
  let fits = match st.pack with Some (p, _, k, f', m') -> p = fr.port && f' = f && m' = m && k + n <= 16 | None -> false in
  if packable && fits then (
    (* into the word: lsb: above the bits so far; msb: below them *)
    with_cat st "packed items" @@ fun () ->
    match st.pack with
    | Some (p, a, k, f', m') ->
        if m then alu st SHL a a (I n);
        let pos = if m then 0 else k in
        (match w with
        | Wi v -> if v land mask n <> 0 then alu st OR a a (I ((v land mask n) lsl pos))
        | Wr (r, _) -> alux st INS a r (R 0) (pos lor ((n - 1) lsl 4)));
        st.pack <- Some (p, a, k + n, f', m');
        fr.last_out <- true
    | None -> ())
  else if packable && List.length st.free >= 2 then (
    flush_pack st;
    let a = alloc st in
    with_cat st "packed items" (fun () -> match w with Wi v -> emit st (Ldi { rd = a; imm = v land mask n }) | Wr (r, _) -> ext st a r 0 n);
    st.pack <- Some (fr.port, a, n, f, m);
    st.pack_flush <-
      Some
        (fun () ->
          match st.pack with
          | Some (_, a, k, f, m) ->
              out_item st fr ~f ~msb:m a (N k);
              release st a;
              event_ev st Ev_out k
          | None -> ());
    fr.last_out <- true)
  else
    match w with
    | Wr (r, _) -> port_out_now st fr r n
    | Wi v ->
        let r = alloc st in
        emit st (Ldi { rd = r; imm = v });
        port_out_now st fr r n;
        release st r

and port_out st fr r n = port_put st fr (Wr (r, false)) n

and port_out_now st fr r n =
  if fr.soft = None && fr.chars = None then (
    flush_pack st;
    let d = if fr.nrzi <> None then owned st (Wr (r, false)) else r in
    nrzi_tx st fr d n;
    out_item st fr d (N n);
    if d <> r then release st d;
    event_ev st Ev_out (max 1 (n / lanes fr.line));
    fr.last_out <- true)

let plain (o : B.op) = match o with Alu _ | Ldi _ | Ld _ | St _ | Ldx _ | Crc _ -> true | _ -> false

(* A receive's RX item for words of n bits (repeating), unless the one
   queued has that size. It goes before the IN of the word before, with
   only register ops between (the port then switches size at that word's
   end); else here. *)
(* r3-c: a 1-bit word on our clock (clock-out). tport takes no item while a
   keep word is in its last bit, which is all of a 1-bit word, and a
   repeating one repeats at once: nothing could follow it. So each 1-bit
   read is its own item, not repeating, written after the IN before it (a
   pause of our clock, no underrun); and no item goes before a 1-bit IN.
   Only in a receive with bits the receiver drives (by_receiver: ps2's
   ACK), where an item of another kind follows the 1-bit reads; elsewhere
   the repeating item serves them at full speed. *)
let co_byrx = ref false (* the receive being lowered has bits the receiver drives (by_receiver) *)
let ours_co st fr = !co_byrx && fr.recv && fr.cport = None && match st.cur with Some x -> x.x_mode = Tours | None -> false
(* /r3-c *)

let use_rx1_single = Rm.rx1_single (* r4-fuzzfix D2; the flag is the checker's *)

(* r4-skip: a send's field values worked out before its first item
   (presend_prepare): (the field's expression, its words), held to the
   frame's end *)
let presend : (expr * v) list ref = ref []

let presend_find (x : expr) = List.find_opt (fun (y, _) -> y == x || (try y = x with Invalid_argument _ -> false)) !presend

(* r4-skip: the frame reads more bits after the item being lowered (the
   rest of its list, or of a list around it): a bitwise read on our clock
   without clock-out then queues its last bit's next clock too *)
let reads_follow = ref false

let rx_item st fr n =
  if fr.recv && fr.rxn <> Some n then (
    let prev = fr.rxn in
    fr.rxn <- Some n;
    let co1 = ours_co st fr && n = 1 (* r3-c *) in
    let o = B.Out { p = fr.port; r = 0; n = N n; f = { B.rx_flags with rep = not co1 }; msb = false } in
    (* ops the item may move before: no port op of this port, no call, no
       join (a label stops the strip below); a branch out (an ~else_) is
       fine: that path aborts the port *)
    let movable (o : B.op) =
      match o with
      | Out { p; _ } | In { p; _ } | At { p } | Drv { p; _ } | Pcfg { p; _ } | Pabort { p } | Outc { p; _ } | Inc { p; _ } | Pstat { p; _ } -> p <> fr.port
      | Call _ | Ret | Jmp _ | Wait _ | Done | Fail _ | On _ | Off _ | Dbnz _ -> false
      | B { cc = Always; _ } -> false
      | _ -> true
    in
    (* the code since the IN (latest first): movable ops, and labels only
       jumped to from it (forward joins: every path here passes the IN) *)
    let region inop =
      (* acc: program order (st.c.rev is latest first) *)
      let rec go acc = function
        | C.Op o :: r when o == inop -> Some (acc, r)
        | (C.Op o as i) :: r -> if movable o || (match o with Jmp _ | B { cc = Always; _ } -> true | _ -> false) then go (i :: acc) r else None
        | (C.Lab _ as i) :: r -> go (i :: acc) r
        | [] -> None
      in
      match go [] st.c.rev with
      | None -> None
      | Some (prog, r) ->
          (* prog: program order after the IN *)
          let ok, _ =
            List.fold_left
              (fun (ok, targets) i ->
                match i with
                | C.Lab l -> (ok && List.mem l targets, targets)
                | C.Op o -> (match C.target o with Some t -> (ok, t :: targets) | None -> (ok, targets)))
              (true, []) prog
          in
          (* a jump out of the region: only to an abort path (a branch, not Jmp) *)
          let placed = List.filter_map (function C.Lab l -> Some l | _ -> None) prog in
          let abort l = List.exists (fun (p, _, _, _, l') -> p = fr.port && l' = l) st.elses in
          let jumps_ok =
            List.for_all
              (function
                | C.Op (Jmp { target } | B { cc = Always; target }) -> List.mem target placed
                | C.Op o -> (match C.target o with Some t -> List.mem t placed || abort t | None -> true)
                | C.Lab _ -> true)
              prog
          in
          if ok && jumps_ok then Some (List.rev prog, r) else None
    in
    let hoisted =
      match st.cur with
      | Some x -> (
          (* the IN's event, past zero-bit events since *)
          let rec find seen = function
            | Ev ({ kind = Ev_out | Ev_ops; bits = 0; _ } as e) :: rest -> find (Ev e :: seen) rest
            | Ev ({ kind = Ev_in; pre; _ } as ie) :: rest -> Some (List.rev seen, ie, pre, rest)
            | _ -> None
          in
          match find [] x.x_trace with
          | Some (seen, ie, pre, rest) -> (
              match List.rev pre with
              | B.In { n = N 1; _ } :: _ when ours_co st fr -> false (* r3-c *)
              (* r4-slots: our clock without clock-out: nothing goes behind a
                 1-bit keep word once its clock started (SSI's expect bit:
                 the position's item hung behind it) *)
              | B.In { n = N 1; _ } :: _ when fr.cport <> None -> false
              (* r4-fuzzfix (fuzz D2): nothing goes behind a repeating
                 1-bit RX word (a keep word in its last bit: txr = 0, the
                 OUT stalls and the port overruns). Its item becomes one
                 word (not repeating), and this one goes right after its
                 IN, before the register ops since (due by the next
                 bit's change - 2: the timing check sees it there) *)
              | (B.In { p = ip; n = N 1; _ } as inop) :: _ when !use_rx1_single && ip = fr.port && prev = Some 1 && n <> 1 -> (
                  (* the 1-bit item: the latest RX OUT of the port before
                     the IN, with no other 1-bit IN of it between *)
                  let rec one_bit past = function
                    | C.Op o :: r when (not past) && o == inop -> one_bit true r
                    | C.Op (B.In { p; n = N 1; _ }) :: _ when past && p = fr.port -> None
                    | C.Op (B.Out { p; n = N 1; f; r; msb } as o0) :: _ when past && p = fr.port && f = { B.rx_flags with rep = true } ->
                        Some (o0, B.Out { p; n = N 1; f = B.rx_flags; r; msb })
                    | (C.Op (B.Call _) | C.Op B.Ret) :: _ when past -> None
                    | _ :: r -> one_bit past r
                    | [] -> None
                  in
                  match (region inop, one_bit false st.c.rev) with
                  | Some (since, r), Some (o0, o1) ->
                      st.timed_ops <- o1 :: st.timed_ops;
                      st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
                      let r = List.map (function C.Op o when o == o0 -> C.Op o1 | c -> c) r in
                      st.c.rev <- since @ [ C.Op o; C.Op inop ] @ r;
                      x.x_trace <- seen @ (Ev { kind = Ev_item; bits = n; pre = [ o ] } :: Ev ie :: rest);
                      true
                  | _ -> false)
              | (B.In { p = ip; _ } as inop) :: before when ip = fr.port -> (
                  match region inop with
                  | Some (since, r) ->
                      st.c.rev <- since @ [ C.Op inop; C.Op o ] @ r;
                      x.x_trace <- seen @ (Ev { ie with pre = [ inop ] } :: Ev { kind = Ev_item; bits = n; pre = List.rev before @ [ o ] } :: rest);
                      true
                  | None -> false)
              | _ -> false)
          | None -> false)
      | _ -> false
    in
    if hoisted then (
      st.attr <- (o, st.cat) :: st.attr;
      st.timed_ops <- o :: st.timed_ops)
    else (
      (* r3-de: a fresh resync receive's release segment (transfer) *)
      if fr.seg0 > 0 then (
        let t = alloc st in
        emit st (Ldi { rd = t; imm = fr.seg0 });
        emit st (Out { p = fr.port; r = t; n = N 1; f = { B.no_flags with seg = true }; msb = false });
        release st t;
        fr.seg0 <- 0);
      (* /r3-de *)
      emit st o;
      event_ev st Ev_item n))

let bit_loop_min = 8 (* r4-skip *)

let port_in ?into st fr n =
  (* the oldest result first *)
  drain_flush st;
  (* r4-slots: after a software hunt, a bit a read (frame's bitwise) *)
  if fr.recv && fr.bitwise && fr.rxn = Some 1 && fr.hunted = 0 && n >= bit_loop_min && lanes fr.line = 1 then (
    (* r4-skip: 8 bits or more a counted loop (sd's block: 512 bytes and
       the CRC16 unrolled overran the program SRAM): IN, shift in, the next
       bit's clock ahead (always when more of the frame is read, else while
       bits remain) *)
    let r = match into with Some r -> r | None -> alloc st in
    let t = alloc st and c = alloc st in
    emit st (Ldi { rd = c; imm = n });
    emit st (Ldi { rd = r; imm = 0 });
    let more = !reads_follow in
    if fr.cport <> None && fr.ck_ahead = 0 then (
      clock_item st fr (N 1);
      fr.ck_ahead <- 1);
    let lp = label st in
    if st.acc <> [] then event_ev st Ev_out 0;
    place st lp;
    loop_trace st (Some n) (fun () ->
        (if fr.cport <> None then
           if more then clock_item st fr (N 1)
           else
             let skip = label st in
             emit st (Bi { kind = Beq; ra = c; imm = 1; target = skip });
             clock_item st fr (N 1);
             place st skip);
        emit st (In { r = t; p = fr.port; n = N 1; al = Lsb });
        event_ev st Ev_in 1;
        if fr.lsb then (
          alu st SHR r r (I 1);
          ins st r t 15 1)
        else (
          alu st ADD r r (R r);
          alu st OR r r (R t));
        dec_branch st c lp;
        if st.acc <> [] then event_ev st Ev_out 0);
    if fr.lsb && n < 16 then alu st SHR r r (I (16 - n));
    if fr.cport <> None then fr.ck_ahead <- (if more then 1 else 0);
    release st t;
    release st c;
    nrzi_rx st fr r n;
    r)
  else if fr.recv && fr.bitwise && fr.rxn = Some 1 && fr.hunted = 0 && n >= 1 && lanes fr.line = 1 then (
    let r = match into with Some r -> r | None -> alloc st in
    let t = alloc st in
    for i = 0 to n - 1 do
      let pos = if fr.lsb then i else n - 1 - i in
      (* our clock without clock-out: this bit's clock and the next one's
         queued (one ahead) before its IN *)
      if fr.cport <> None then
        while fr.ck_ahead < (if i + 1 < n || !reads_follow (* r4-skip *) then 2 else 1) do
          clock_item st fr (N 1);
          fr.ck_ahead <- fr.ck_ahead + 1
        done;
      if fr.cport <> None then fr.ck_ahead <- fr.ck_ahead - 1;
      if i = 0 && pos = 0 then emit st (In { r; p = fr.port; n = N 1; al = Lsb })
      else (
        if i = 0 then emit st (Ldi { rd = r; imm = 0 });
        emit st (In { r = t; p = fr.port; n = N 1; al = Lsb });
        ins st r t pos 1);
      event_ev st Ev_in 1
    done;
    release st t;
    nrzi_rx st fr r n;
    r)
  else
  (* /r4-slots *)
  (* clocks sent ahead (before a branch) are this read's first bits: a
     word of their own, read first and merged *)
  (* the hunt's word: read on its own (its item is the hunt's), merged *)
  let k = if (not fr.recv) && not fr.oe then min n fr.preclk else if fr.recv && fr.hunted > 0 then min n fr.hunted else 0 in
  if fr.recv then (
    if fr.hunted > 0 && n < fr.hunted then unsupported "barrel: a read narrower than the hunt's word";
    fr.hunted <- 0)
  else fr.preclk <- fr.preclk - k;
  let early =
    if k > 0 then (
      let t = alloc st in
      emit st (In { r = t; p = fr.port; n = N k; al = al fr });
      event_ev st (if fr.recv then Ev_in else Ev_rd) k;
      Some t)
    else None
  in
  let n' = n - k in
  if n' = 0 then Option.get early
  else (
    if (not fr.recv) && not fr.oe then (
      out_item st fr ~f:B.rx_flags 0 (N n');
      event_ev st Ev_out (max 1 (n' / lanes fr.line)));
    rx_item st fr n';
    (* r3-b1: a receive on our clock without clock-out (the data port
       cannot drive it: a ui pin): the clock port's word for this one, as
       a send's out_item has (spi_mode1's controller: SCK never moved) *)
    if fr.recv then (
      let c = max 1 (n' / lanes fr.line) in
      (* r4-slots: a clock bit the hunt queued ahead is this read's first *)
      let c' = if fr.ck_ahead > 0 then c - 1 else c in
      fr.ck_ahead <- 0;
      if c' > 0 then clock_item st fr (N c'));
    (* /r3-b1 *)
    let r = match into with Some r when early = None -> r | _ -> alloc st in
    emit st (In { r; p = fr.port; n = N n'; al = al fr });
    if n' = 1 && ours_co st fr then fr.rxn <- None (* r3-c: the next read, its own item *);
    event_ev st (if fr.recv then Ev_in else Ev_rd) (max 1 (n' / lanes fr.line));
    let r =
      match early with
      | None -> r
      | Some t ->
          (* line order value: the early bits first *)
          if fr.lsb then (alu st SHL r r (I k); alu st OR r r (R t)) else (alu st SHL t t (I n'); alu st OR r r (R t));
          release st t;
          (match into with Some d -> alu st MOV d r (R 0); release st r; d | None -> r)
    in
    if fr.line.inverted then alu st XOR r r (I (mask n)) (* lx-alpha *);
    nrzi_rx st fr r n;
    r)

(* ---- soft subroutines (stuffing) ---- *)

(* r4-slots: a stuffed send's first word (and the first after a partial
   flush) is [soft_prime] bits, the accumulator's sentinel that far up and
   the flush's count in a register (OUT nr), then 16: the first word of
   stuffed bits is due by the end of what goes before it (HDLC's opening
   flag: 8 bits for 16 bits of bit-by-bit stuffing). Not with NRZI (its
   flush codes 16 bits). *)
let soft_prime = 8

let soft_init st (s : soft) =
  let acc = List.nth s.s_regs 1 in
  match s.s_cnt with
  | Some c ->
      emit st (Ldi { rd = acc; imm = 1 lsl (16 - soft_prime) });
      emit st (Ldi { rd = c; imm = soft_prime })
  | None -> emit st (Ldi { rd = acc; imm = 1 })

(* TX putbits: src = data | 1 << n (LSB first, the sentinel above);
   acc: output, a sentinel bit; run: equal bits; last (complement mode). *)
let soft_tx ?regs st fr ~after ~value =
  let comp = value = None in
  let v1 = match value with Some b -> b | None -> true in
  let key =
    Printf.sprintf "tx p%d a%d v%s nrzi%b mon%b arb%b" fr.port after (match value with None -> "c" | Some b -> if b then "1" else "0") (fr.nrzi <> None) fr.mon
      fr.arb
  in
  let prime = fr.nrzi = None && not comp (* r4-slots: soft_prime (not CAN's complement: registers) *) in
  let nregs = 3 + (if comp then 1 else 0) + if prime then 1 else 0 in
  let regs = match regs with Some r -> r | None -> List.init nregs (fun _ -> alloc ~low:true st) in
  let src = List.nth regs 0 and acc = List.nth regs 1 and run = List.nth regs 2 in
  let last = if comp then List.nth regs 3 else 0 in
  let cnt = if prime then Some (List.nth regs (nregs - 1)) else None in
  let key = key ^ " " ^ String.concat "," (List.map string_of_int regs) ^ (match fr.nrzi with Some l -> Printf.sprintf " l%d" l | None -> "") in
  let set_flush s = (match st.cur with Some x -> x.x_flush <- s.s_flush; if prime then x.x_soft_first <- soft_prime | None -> ()); s in
  match List.find_opt (fun s -> s.s_key = key) st.softs with
  | Some s -> set_flush s
  | None ->
      let l = label st in
      let fl = flags fr in
      let flush_ops = ref [] in
      let gen () =
        in_sub st @@ fun () ->
        reserving st (regs @ Option.to_list fr.nrzi) @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        (* emitted after the transaction code; not on any frame's path *)
        let save = st.acc in
        let saved_cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st in
        place st top;
        let flush back =
          let f = label st in
          let ops0 = st.acc in
          st.acc <- [];
          let body () =
            place st f;
            (match fr.nrzi with
            | Some _ ->
                let t = alloc st in
                alu st MOV t acc (R 0);
                nrzi_tx st { fr with lsb = false } t 16;
                out_item st fr ~f:fl ~msb:true t (N 16);
                release st t
            | None -> out_item st fr ~f:fl ~msb:true acc (match cnt with Some c -> Nr c | None -> N 16));
            emit st (Ldi { rd = acc; imm = 1 });
            (match cnt with Some c -> emit st (Ldi { rd = c; imm = 16 }) | None -> ());
            emit st (Jmp { target = back })
          in
          (f, body, ops0)
        in
        let nx = label st in
        let zero = label st in
        let pend = ref [] in
        let append_one () = emit st (Alu { f = ADDC; rd = acc; ra = acc; b = R acc; aux = 0 }) in
        let append_zero () = alu st ADD acc acc (R acc) in
        let check_full () =
          let back = label st in
          let f, body, _ = flush back in
          emit st (B { cc = C; target = f });
          pend := body :: !pend;
          place st back
        in
        (* bit == v1 path first *)
        alu st SHR src src (I 1);
        emit st (B { cc = (if v1 then NC else C); target = zero });
        if v1 then append_one () else append_zero ();
        check_full ();
        if comp then (
          let newrun = label st in
          emit st (Bi { kind = Bne; ra = last; imm = 1; target = newrun });
          alu st ADD run run (I 1);
          emit st (Bi { kind = Bne; ra = run; imm = after; target = nx });
          (* stuff the complement *)
          append_zero ();
          check_full ();
          emit st (Ldi { rd = last; imm = 0 });
          emit st (Ldi { rd = run; imm = 1 });
          emit st (Jmp { target = nx });
          place st newrun;
          emit st (Ldi { rd = last; imm = 1 });
          emit st (Ldi { rd = run; imm = 1 });
          emit st (Jmp { target = nx });
          (* the other value *)
          place st zero;
          append_zero ();
          check_full ();
          let newrun0 = label st in
          emit st (Bi { kind = Bne; ra = last; imm = 0; target = newrun0 });
          alu st ADD run run (I 1);
          emit st (Bi { kind = Bne; ra = run; imm = after; target = nx });
          append_zero ();
          alu st OR acc acc (I 1);
          check_full ();
          emit st (Ldi { rd = last; imm = 1 });
          emit st (Ldi { rd = run; imm = 1 });
          emit st (Jmp { target = nx });
          place st newrun0;
          emit st (Ldi { rd = last; imm = 0 });
          emit st (Ldi { rd = run; imm = 1 }))
        else (
          alu st ADD run run (I 1);
          emit st (Bi { kind = Bne; ra = run; imm = after; target = nx });
          if v1 then append_zero () else (append_zero (); alu st OR acc acc (I 1));
          check_full ();
          emit st (Ldi { rd = run; imm = 0 });
          emit st (Jmp { target = nx });
          place st zero;
          if v1 then append_zero () else append_one ();
          check_full ();
          emit st (Ldi { rd = run; imm = 0 }));
        place st nx;
        emit st (Bi { kind = Bne; ra = src; imm = 1; target = top });
        emit st Ret;
        List.iter (fun b -> b ()) (List.rev !pend);
        st.acc <- save;
        st.cur <- saved_cur
      in
      (* the worst bit: the run path (comp: 8 ops; else 7) *)
      let bit_ops : B.op list =
        let a = B.Alu { f = ADD; rd = acc; ra = acc; b = R acc; aux = 0 } in
        if comp then
          [ Alu { f = SHR; rd = src; ra = src; b = I 1; aux = 0 }; B { cc = NC; target = 0 }; a; B { cc = C; target = 0 }; Ldi { rd = last; imm = 1 };
            Ldi { rd = run; imm = 1 }; Jmp { target = 0 }; Bi { kind = Bne; ra = src; imm = 1; target = 0 } ]
        else
          [ Alu { f = SHR; rd = src; ra = src; b = I 1; aux = 0 }; B { cc = NC; target = 0 }; a; B { cc = C; target = 0 };
            Alu { f = ADD; rd = run; ra = run; b = I 1; aux = 0 }; Bi { kind = Bne; ra = run; imm = after; target = 0 };
            Bi { kind = Bne; ra = src; imm = 1; target = 0 } ]
      in
      flush_ops :=
        (match fr.nrzi with Some _ -> List.init 13 (fun _ -> B.Alu { f = XOR; rd = acc; ra = acc; b = I 1; aux = 0 }) | None -> [])
        @ [ B.Out { p = fr.port; r = acc; n = (match cnt with Some c -> Nr c | None -> N 16); f = fl; msb = true }; Ldi { rd = acc; imm = 1 } ]
        @ (match cnt with Some c -> [ B.Ldi { rd = c; imm = 16 } ] | None -> [])
        @ [ B.Jmp { target = 0 } ]
        @ (match fr.cport with Some cp -> [ B.Out { p = cp; r = fr.ckr; n = N 16; f = B.tx_flags; msb = false } ] | None -> []);
      st.pending_subs <- st.pending_subs @ [ gen ];
      let s = { s_key = key; s_label = l; s_regs = regs; s_bit = bit_ops; s_flush = !flush_ops; s_cnt = cnt; s_kind = Ev_soft } in
      st.softs <- s :: st.softs;
      set_flush s

(* RX getbits: n data bits into dacc (sentinel at 16 - n); run; last;
   raw NRZI level. A stuff error: run := 0xFF, returns. *)
let soft_rx st fr ~after ~value =
  let comp = value = None in
  let v1 = match value with Some b -> b | None -> true in
  let key = Printf.sprintf "rx p%d a%d v%s nrzi%b" fr.port after (match value with None -> "c" | Some b -> if b then "1" else "0") (fr.nrzi <> None) in
  let nregs = 3 + if comp then 1 else 0 in
  let regs = List.init nregs (fun _ -> alloc ~low:true st) in
  let b = List.nth regs 0 and dacc = List.nth regs 1 and run = List.nth regs 2 in
  let last = if comp then List.nth regs 3 else 0 in
  let key = key ^ " " ^ String.concat "," (List.map string_of_int regs) ^ (match fr.nrzi with Some l -> Printf.sprintf " l%d" l | None -> "") in
  match List.find_opt (fun s -> s.s_key = key) st.softs with
  | Some s -> s
  | None ->
      let l = label st in
      let gen () =
        in_sub st @@ fun () ->
        reserving st (regs @ Option.to_list fr.nrzi) @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        let save = st.acc and saved_cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st in
        place st top;
        emit st (In { r = b; p = fr.port; n = N 1; al = Lsb });
        (match fr.nrzi with
        | Some lv ->
            (* data = raw xnor level; level := raw *)
            let t = alloc st in
            alu st XOR t b (R lv);
            alu st MOV lv b (R 0);
            alu st XOR b t (I 1);
            release st t
        | None -> ());
        let one = label st and app = label st and err = label st in
        if comp then (
          let norm = label st and same = label st in
          emit st (Bi { kind = Bne; ra = run; imm = after; target = norm });
          alu st CMP 0 b (R last);
          emit st (B { cc = Z; target = err });
          alu st MOV last b (R 0);
          emit st (Ldi { rd = run; imm = 1 });
          emit st (Jmp { target = top });
          place st norm;
          (* r4-slots: no XOR into r0 here (it overwrote b when b was r0) *)
          alu st CMP 0 b (R last);
          emit st (B { cc = Z; target = same });
          alu st MOV last b (R 0);
          emit st (Ldi { rd = run; imm = 1 });
          emit st (Jmp { target = app });
          place st same;
          alu st ADD run run (I 1);
          place st app;
          alu st ADD dacc dacc (R dacc);
          alu st OR dacc dacc (R b);
          emit st (B { cc = NC; target = top });
          emit st Ret;
          ignore one)
        else (
          emit st (Bi { kind = (if v1 then Bne else Beq); ra = b; imm = 0; target = one });
          (* the other value: maybe the stuff bit *)
          let drop = label st in
          emit st (Bi { kind = Beq; ra = run; imm = after; target = drop });
          emit st (Ldi { rd = run; imm = 0 });
          alu st ADD dacc dacc (R dacc);
          alu st OR dacc dacc (R b);
          emit st (B { cc = NC; target = top });
          emit st Ret;
          place st drop;
          emit st (Ldi { rd = run; imm = 0 });
          emit st (Jmp { target = top });
          place st one;
          emit st (Bi { kind = Beq; ra = run; imm = after; target = err });
          alu st ADD run run (I 1);
          place st app;
          alu st ADD dacc dacc (R dacc);
          alu st OR dacc dacc (R b);
          emit st (B { cc = NC; target = top });
          emit st Ret);
        place st err;
        emit st (Ldi { rd = run; imm = 0xFF });
        emit st Ret;
        st.acc <- save;
        st.cur <- saved_cur
      in
      let nr = match fr.nrzi with Some _ -> 3 | None -> 0 in
      let bit_ops : B.op list =
        (B.In { r = b; p = fr.port; n = N 1; al = Lsb } :: List.init nr (fun _ -> B.Alu { f = XOR; rd = b; ra = b; b = I 1; aux = 0 }))
        @
        if comp then
          [ Bi { kind = Bne; ra = run; imm = after; target = 0 };
            Alu { f = CMP; rd = 0; ra = b; b = R last; aux = 0 }; B { cc = Z; target = 0 }; Alu { f = MOV; rd = last; ra = b; b = R 0; aux = 0 };
            Ldi { rd = run; imm = 1 }; Jmp { target = 0 }; Alu { f = ADD; rd = dacc; ra = dacc; b = R dacc; aux = 0 };
            Alu { f = OR; rd = dacc; ra = dacc; b = R b; aux = 0 }; B { cc = NC; target = 0 } ]
        else
          [ Bi { kind = Bne; ra = b; imm = 0; target = 0 }; Bi { kind = Beq; ra = run; imm = after; target = 0 };
            Alu { f = ADD; rd = run; ra = run; b = I 1; aux = 0 }; Alu { f = ADD; rd = dacc; ra = dacc; b = R dacc; aux = 0 };
            Alu { f = OR; rd = dacc; ra = dacc; b = R b; aux = 0 }; B { cc = NC; target = 0 } ]
      in
      st.pending_subs <- st.pending_subs @ [ gen ];
      let s = { s_key = key; s_label = l; s_regs = regs; s_bit = bit_ops; s_flush = []; s_cnt = None; s_kind = Ev_in } in
      st.softs <- s :: st.softs;
      s

(* ---- sending bits ---- *)

let flush_pending st fr =
  with_cat st "constant bits" @@ fun () ->
  let bits = List.rev fr.pending in
  fr.pending <- [];
  (* r4-fuzzfix (fuzz D6): inside a crc or parity (not chars: emit_char
     feeds its characters) the constant bits are fed, a word at a time
     (<= 16 bits, 15 through a soft sink), in line order; a region's start
     flushes the bits before it, and its end flushes its own before it
     drops the CRC *)
  if (fr.crcs <> [] || fr.pars <> []) && fr.chars = None then (
    let wmax = if fr.soft = None then 16 else 15 in
    let rec go l =
      if l <> [] then (
        let n = min wmax (List.length l) in
        let now = List.filteri (fun i _ -> i < n) l and rest = List.filteri (fun i _ -> i >= n) l in
        let v = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl if fr.lsb then i else n - 1 - i) else acc), i + 1)) (0, 0) now |> fst in
        let r = alloc st in
        emit st (Ldi { rd = r; imm = v });
        crc_feed st fr r n;
        port_put st fr (Wr (r, false)) n;
        release st r;
        go rest)
    in
    go bits)
  else
  (* 16-bit words (value, bits) in line order *)
  let rec words acc l =
    if l = [] then List.rev acc
    else
      let n = min 16 (List.length l) in
      let now = List.filteri (fun i _ -> i < n) l and rest = List.filteri (fun i _ -> i >= n) l in
      let v = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl if fr.lsb then i else n - 1 - i) else acc), i + 1)) (0, 0) now |> fst in
      words ((v, n) :: acc) rest
  in
  (* runs of a block of m <= 3 words repeated k times *)
  let rec take n l = if n = 0 then [] else match l with x :: r -> x :: take (n - 1) r | [] -> [] in
  let rec drop n l = if n = 0 then l else match l with _ :: r -> drop (n - 1) r | [] -> [] in
  let rec reps blk l = if List.length l >= List.length blk && take (List.length blk) l = blk then 1 + reps blk (drop (List.length blk) l) else 0 in
  let rec runs = function
    | [] -> []
    | l ->
        let best =
          List.fold_left
            (fun (bm, bk) m ->
              let blk = take m l in
              if List.length blk < m then (bm, bk)
              else
                let k = reps blk l in
                if k >= 2 && k * m >= 6 && k * m > bm * bk then (m, k) else (bm, bk))
            (1, 1) [ 1; 2; 3 ]
        in
        let m, k = best in
        (take m l, k) :: runs (drop (m * k) l)
  in
  List.iter
    (fun (blk, k) ->
      if k >= 2 && fr.soft = None && fr.chars = None then (
        (* a loop: L: OUT x m; SUB; B NZ L *)
        let rs = List.map (fun (v, _) -> let r = alloc st in emit st (Ldi { rd = r; imm = v }); r) blk in
        let c = alloc st in
        emit st (Ldi { rd = c; imm = k });
        let top = label st in
        place st top;
        (* the ops before the loop: a 0-bit event of their own *)
        if st.acc <> [] then event_ev st Ev_out 0;
        loop_trace st (Some k) (fun () ->
            (* each pass pays the loop's own SUB and branch *)
            st.acc <- dec_ops c;
            List.iter2 (fun r (_, n) -> port_out st fr r n) rs blk);
        dec_branch st c top;
        release st c;
        List.iter (release st) rs)
      else
        for _ = 1 to k do
          List.iter (fun (v, n) -> port_put st fr (Wi v) n) blk
        done)
    (runs (words [] bits))

(* wire-order bits of a constant item *)
let const_bits fr (c : expr) =
  match c.e with
  | Const b ->
      let n = String.length b in
      let msb = List.init n (fun i -> b.[i] = '1') in
      if fr.lsb then List.rev msb else msb
  | _ -> unsupported "barrel: a constant item is not constant"

(* lx-alpha: chars ~data: the data bits a character of the Chars region
   being lowered (set around it; 8 outside) *)
let char_data = ref 8
(* /lx-alpha *)

(* a value word of n bits, through the region's sink *)
let rec put_word st fr (w : w) n =
  if n > 0 then
    match fr.chars with
    | Some _ -> put_char_bits st fr w n
    | None -> (
        match fr.soft with
        | Some s ->
            (* src := data (LSB first) | sentinel; n <= 15 a call *)
            if n > 15 then (
              let r, own = reg_of st w in
              (* split in line order, one piece at a time *)
              let piece pos len =
                let t = alloc st in
                ext st t r pos len;
                put_word st fr (Wr (t, false)) len;
                release st t
              in
              if fr.lsb then (piece 0 8; piece 8 (n - 8)) else (piece 8 (n - 8); piece 0 8);
              if own then release st r)
            else
              let src = List.nth s.s_regs 0 in
              (match w with
              | Wi c ->
                  let c = c land mask n in
                  let c = if fr.lsb then c else (* reverse n bits *) List.fold_left (fun a i -> if c land (1 lsl i) <> 0 then a lor (1 lsl (n - 1 - i)) else a) 0 (List.init n Fun.id) in
                  emit st (Ldi { rd = src; imm = c lor (1 lsl n) })
              | Wr (r, _) ->
                  if fr.lsb then alu st OR src r (I (1 lsl n))
                  else (
                    alux st BREV src r (R 0) (n - 1);
                    alu st OR src src (I (1 lsl n))));
              emit st (Call { target = s.s_label });
              loop_trace ~lead:true st (Some n) (fun () ->
                  st.acc <- List.rev s.s_bit;
                  event_ev st s.s_kind 1);
              (* the subroutine's RET, on the path *)
              st.acc <- B.Ret :: st.acc
        | None ->
            let r, own = reg_of st w in
            port_out st fr r n;
            if own then release st r)

(* chars: data bits gather into characters of 8 *)
and put_char_bits st fr w n =
  let d = !char_data (* lx-alpha *) in
  let have = List.fold_left (fun s (_, k) -> s + k) 0 fr.char_bits in
  let take = min n (d - have) in
  if have = 0 && n = d then (
    (* a whole character: straight from the caller's word *)
    fr.char_bits <- [ (w, d) ];
    emit_char ~borrowed:true st fr)
  else
    (* pieces gather in temps of their own *)
    let piece pos len =
      match w with
      | Wi c -> Wi ((c lsr pos) land mask len)
      | Wr (r, _) ->
          let t = alloc st in
          ext st t r pos len;
          Wr (t, true)
    in
    let first = if fr.lsb then piece 0 take else piece (n - take) take in
    fr.char_bits <- fr.char_bits @ [ (first, take) ];
    if have + take = d then emit_char st fr;
    if take < n then
      let rest = if fr.lsb then piece take (n - take) else piece 0 (n - take) in
      put_char_bits_owned st fr rest (n - take)

and put_char_bits_owned st fr w n =
  put_char_bits st fr w n;
  release_w st w

and emit_char ?(borrowed = false) st fr =
  with_cat st "characters (start, parity, stop)" @@ fun () ->
  match fr.chars with
  | None -> ()
  | Some (parity, stop, _, _) ->
      let d = !char_data (* lx-alpha *) in
      let pieces = fr.char_bits in
      fr.char_bits <- [];
      (* the byte, then start/parity/stop around it *)
      let byte =
        match pieces with
        | [ (w, k) ] when k = d -> w
        | _ ->
            let t = alloc st in
            emit st (Ldi { rd = t; imm = 0 });
            let _ =
              List.fold_left
                (fun pos (w, k) ->
                  let r, own = reg_of st w in
                  ins st t r (if fr.lsb then pos else d - pos - k) k;
                  if own then release st r;
                  release_w st w;
                  pos + k)
                0 pieces
            in
            Wr (t, true)
      in
      let br, bown = reg_of st byte in
      crc_feed st { fr with chars = None } br d;
      let ch = alloc st in
      (* LSB first: start bit 0 at bit 0, data 1..d, parity d + 1, stop above *)
      (* r4-fuzzfix (fuzz D4): the data is in line order (MSB first: its
         first bit at bit d - 1), the character goes out LSB first *)
      if fr.lsb then alu st SHL ch br (I 1)
      else (
        alux st BREV ch br (R 0) (d - 1);
        alu st SHL ch ch (I 1));
      let nbits = 1 + d + (if parity <> None then 1 else 0) + stop in
      (match parity with
      | Some p ->
          let q = alloc st in
          alu st PAR q br (R 0);
          if p = `Odd then alu st XOR q q (I 1);
          ins st ch q (d + 1) 1;
          release st q
      | None -> ());
      alu st OR ch ch (I (mask stop lsl (nbits - stop)));
      if bown then release st br;
      if not borrowed then release_w st byte;
      (* r4-fuzzfix (fuzz D7): on an NRZI line the whole character
         (start, data, parity, stop) is coded, sent LSB first *)
      nrzi_tx st { fr with lsb = true } ch nbits;
      out_item st fr ~msb:false ch (N nbits);
      event_ev st Ev_out nbits;
      release st ch

(* the first c (a register, 0..n) of a word's n bits *)
let put_word_rt ?(after = fun () -> ()) st fr (w : w) c n =
  let skip = label st in
  emit st (Bi { kind = Beq; ra = c; imm = 0; target = skip });
  (match (fr.chars, fr.soft) with
  | Some _, _ ->
      (* whole characters: one per d counted bits *)
      let d = !char_data (* lx-alpha *) in
      let r, own = reg_of st w in
      for j = 0 to (n / d) - 1 do
        let nb = label st in
        emit st (Bi { kind = Bltu; ra = c; imm = (d * j) + 1; target = nb });
        let t = alloc st in
        ext st t r (if fr.lsb then d * j else n - (d * (j + 1))) d;
        fork st (fun () -> put_char_bits st fr (Wr (t, true)) d) (fun () -> ());
        release st t;
        place st nb
      done;
      if own then release st r
  | None, Some s ->
      let src = List.nth s.s_regs 0 in
      (match w with
      | Wi k -> emit st (Ldi { rd = src; imm = k })
      | Wr (r, own) ->
          if fr.lsb then alu st MOV src r (R 0) else alux st BREV src r (R 0) (n - 1);
          if own then release st r);
      if (not fr.lsb) && (match w with Wi _ -> true | _ -> false) then alux st BREV src src (R 0) (n - 1);
      let t = alloc st in
      emit st (Ldi { rd = t; imm = 1 });
      alu st SHL t t (R c);
      (* c := the mask below the sentinel *)
      alu st SUB c t (I 1);
      alu st AND src src (R c);
      alu st OR src src (R t);
      release st t;
      emit st (Call { target = s.s_label });
      loop_trace ~lead:true st (Some n) (fun () ->
          st.acc <- List.rev s.s_bit;
          event_ev st s.s_kind 1);
      st.acc <- B.Ret :: st.acc
  | None, None ->
      let r, own = reg_of st w in
      if fr.crcs <> [] then crc_feed st fr r n;
      (* r4-fuzzfix (fuzz D5): MSB first, the first c bits in wire order
         are the word's top c: down by s = n - c. (fuzz D9) NRZI: the
         word coded in line order, the level from its c-th bit (bit c - 1
         LSB first, n - c MSB first; it was not coded, and the next word
         went on from a stale level) *)
      let d = if fr.lsb && fr.nrzi = None then r else (let d = alloc st in alu st MOV d r (R 0); d) in
      let sh =
        if fr.lsb then None
        else (
          let s = alloc st in
          emit st (Ldi { rd = s; imm = n });
          alu st SUB s s (R c);
          Some s)
      in
      (if fr.nrzi <> None then
         let last t =
           (match sh with
           | None ->
               alu st SUB t c (I 1);
               alu st SHR t d (R t)
           | Some s -> alu st SHR t d (R s));
           alu st SHR t t (I 1)
         in
         nrzi_tx ~last st fr d n);
      (match sh with
      | Some s ->
          alu st SHR d d (R s);
          release st s
      | None -> ());
      out_item st fr d (Nr c);
      if d <> r then release st d;
      event_ev st Ev_out n;
      if own then release st r;
      after ());
  place st skip

let put_const st fr (c : expr) =
  let bits = const_bits fr c in
  match (fr.soft, fr.chars) with
  | None, None -> fr.pending <- List.rev_append bits fr.pending (* r4-fuzzfix D6: fed at the flush, inside a crc or parity *)
  | _ ->
      (* through the sink, <= 15 bits a word (16 to the port) *)
      let fed = (fr.crcs <> [] || fr.pars <> []) && fr.chars = None in
      if fed then flush_pending st fr;
      let wmax = if fr.soft = None && fr.chars = None then 16 else 15 in
      let rec go l =
        if l <> [] then (
          let n = min wmax (List.length l) in
          let now = List.filteri (fun i _ -> i < n) l and rest = List.filteri (fun i _ -> i >= n) l in
          let v = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl if fr.lsb then i else n - 1 - i) else acc), i + 1)) (0, 0) now |> fst in
          (if fed then (
             let r = alloc st in
             emit st (Ldi { rd = r; imm = v });
             crc_feed st fr r n;
             put_word st fr (Wr (r, false)) n;
             release st r)
           else put_word st fr (Wi v) n);
          go rest)
      in
      go bits

(* the words of a value, in wire order, each with its bits *)
let wire_words fr (v : v) =
  let n = chunks v.width in
  let ks = List.init n (fun k -> (List.nth v.ws k, top_bits v.width k)) in
  if fr.lsb then ks else List.rev ks

let crc_value_feed st fr (v : v) =
  if fr.crcs <> [] || fr.pars <> [] then
    List.iter
      (fun (w, n) ->
        let r, own = reg_of st w in
        crc_feed st fr r n;
        if own then release st r)
      (wire_words fr v)

let flush_soft_partial st fr =
  match fr.soft with
  | None -> ()
  | Some s ->
      (* the bits below the accumulator's sentinel: FLS-free count *)
      let acc = List.nth s.s_regs 1 in
      let n = alloc st and skip = label st in
      (* n := index of the sentinel: count by the run-time shift (no FLS op: a loop of at most 15) *)
      emit st (Ldi { rd = n; imm = 0 });
      let lp = label st and done_ = label st in
      let t = alloc st in
      alu st MOV t acc (R 0);
      place st lp;
      emit st (Bi { kind = Beq; ra = t; imm = 1; target = done_ });
      alu st SHR t t (I 1);
      alu st ADD n n (I 1);
      emit st (Jmp { target = lp });
      place st done_;
      release st t;
      emit st (Bi { kind = Beq; ra = n; imm = 0; target = skip });
      (match fr.nrzi with
      | None -> out_item st fr ~msb:true acc (Nr n)
      | Some lvl ->
          (* r4-fuzz2: NRZI codes the last bits too (they went out plain).
             The n bits below the sentinel, MSB first: d := acc ^ (2^(n+1)
             - 1) (the bits inverted, the sentinel cleared), its prefix
             XOR from the top, the level; the level := its bit 0 (the last
             sent) *)
          let d = alloc st and m = alloc st in
          with_cat st "NRZI (inline)" (fun () ->
              emit st (Ldi { rd = m; imm = 2 });
              alu st SHL m m (R n);
              alu st SUB m m (I 1);
              alu st XOR d acc (R m);
              List.iter (fun k -> alu st SHR m d (I k); alu st XOR d d (R m)) [ 1; 2; 4; 8 ];
              alu st XOR d d (R lvl);
              alu st SHR m d (I 1);
              alu st SUBC lvl lvl (R lvl));
          release st m;
          out_item st fr ~msb:true d (Nr n);
          release st d);
      event_ev st Ev_out 1;
      place st skip;
      soft_init st s (* r4-slots *);
      release st n

(* ---------------- Receiving bits ---------------- *)

(* n bits of the frame into a register (line order value) *)
let rec get_word ?into st fr n : int =
  match fr.chars with
  | Some _ -> get_char_bits st fr n
  | None -> (
      match fr.soft with
      | Some s ->
          let b = List.nth s.s_regs 0 and dacc = List.nth s.s_regs 1 and run = List.nth s.s_regs 2 in
          ignore b;
          emit st (Ldi { rd = dacc; imm = (1 lsl (16 - n)) land 0xFFFF });
          rx_item st fr 1;
          emit st (Call { target = s.s_label });
          loop_trace ~lead:true st (Some n) (fun () ->
              st.acc <- List.rev s.s_bit;
              event_ev st s.s_kind 1);
          (* stuff error: run = 0xFF *)
          (match fr.chars with _ -> ());
          let r = alloc st in
          if fr.lsb then alux st BREV r dacc (R 0) (n - 1) else alu st MOV r dacc (R 0);
          ignore run;
          r
      | None -> port_in ?into st fr n)

and get_char_bits st fr n =
  with_cat st "characters (start, parity, stop)" @@ fun () ->
  (* whole characters: one IN per char; parts of a char are not split *)
  match fr.chars with
  | None -> assert false
  | Some (parity, stop, okr, el) ->
      let d = !char_data (* lx-alpha *) in
      if d <> 8 && n mod d <> 0 then unsupported "barrel: chars ~data:%d: a read of %d bits is not whole characters" d n;
      let nchars = (n + d - 1) / d in
      let res = alloc st in
      emit st (Ldi { rd = res; imm = 0 });
      for i = 0 to nchars - 1 do
        let nbits = 1 + d + (if parity <> None then 1 else 0) + stop in
        (* the RX item repeats, each word re-armed on its start edge (mode es) *)
        rx_item st fr nbits;
        let t = alloc st in
        emit st (In { r = t; p = fr.port; n = N nbits; al = Lsb });
        event_ev st Ev_in nbits;
        if fr.line.inverted then alu st XOR t t (I (mask nbits)) (* lx-alpha *);
        nrzi_rx st { fr with lsb = true } t nbits (* r4-fuzzfix D7 (an inverted line is NRZ: inverted_ok) *);
        (* stop bits *)
        let s = alloc st in
        ext st s t (nbits - stop) stop;
        (match el with Some l -> emit st (Bi { kind = Bne; ra = s; imm = mask stop; target = l }) | None -> ());
        (match parity with
        | Some p ->
            ext st s t 1 (d + 1);
            alu st PAR s s (R 0);
            if p = `Odd then alu st XOR s s (I 1);
            (match okr with
            | Some ok ->
                alu st CMP 0 s (I 0);
                set_cc st s Z;
                alu st AND ok ok (R s)
            | None -> ( match el with Some l -> emit st (Bi { kind = Bne; ra = s; imm = 0; target = l }) | None -> ()))
        | None -> ());
        release st s;
        ext st t t 1 d;
        if not fr.lsb then alux st BREV t t (R 0) (d - 1) (* r4-fuzzfix D4: the data in line order *);
        crc_feed st { fr with chars = None } t d;
        if nchars = 1 then (alu st MOV res t (R 0)) else ins st res t (if fr.lsb then d * i else d * (nchars - 1 - i)) d;
        release st t
      done;
      res

let skip_in st fr n =
  if n > 0 then
    match (fr.soft, fr.chars) with
    | None, None ->
        let rec go n =
          if n > 0 then (
            let k = min 16 n in
            let r = port_in st fr k in
            release st r;
            go (n - k))
        in
        go n
    | _ ->
        let rec go n =
          if n > 0 then (
            let k = min 16 n in
            let r = get_word st fr k in
            release st r;
            go (n - k))
        in
        go n

let flush_skip st fr =
  let n = fr.pend_skip in
  fr.pend_skip <- 0;
  skip_in st fr n

(* ---------------- Items ---------------- *)

let rec const_value (x : expr) = match x.e with Const b -> Some b | _ -> None

and is_const x = const_value x <> None

let level_code = function Low -> 0 | High -> 1 | Released -> 2

let sym_len l = List.fold_left (fun s (_, t) -> s + time_min t) 0 l

(* where the symbols first differ *)
let first_diff zero one =
  let at l t =
    let rec go acc = function [] -> None | (lv, d) :: r -> if t < acc + time_min d then Some lv else go (acc + time_min d) r in
    go 0 l
  in
  let n = max (sym_len zero) (sym_len one) in
  let rec find t = if t >= n then n / 2 else if at zero t <> at one t then t else find (t + 1) in
  find 0

(* a flag change inside a stuffed send: flush the accumulator, go on with
   the subroutine of the new flags (same state registers) *)
let soft_switch st fr (set : unit -> unit) =
  match (fr.soft, fr.stuff) with
  | Some s, Some (after, value) when s.s_kind = Ev_soft ->
      flush_soft_partial st fr;
      set ();
      fr.soft <- Some (soft_tx ~regs:s.s_regs st fr ~after ~value)
  | _ -> set ()

(* the register after a codeword with its CRC (as sent): the check of a
   CRC over whole words that include it *)
let reflect ~width v =
  let r = ref 0 in
  for k = 0 to width - 1 do
    if (v lsr k) land 1 = 1 then r := !r lor (1 lsl (width - 1 - k))
  done;
  !r

let residue ~width ~poly ~init ~xor_out =
  let m = if width >= 62 then -1 else (1 lsl width) - 1 in
  let step reg b =
    let f = b <> ((reg lsr (width - 1)) land 1 = 1) in
    ((reg lsl 1) lxor if f then poly else 0) land m
  in
  let sent = init lxor xor_out in
  let reg = ref init in
  for i = width - 1 downto 0 do
    reg := step !reg ((sent lsr i) land 1 = 1)
  done;
  !reg

let pulses_byrx_ref : (st -> frame -> node list -> unit) ref = ref (fun _ _ _ -> ())

let pulses_checked_ref :
    (st -> frame -> src:int -> pin:pin -> zero:(level * time) list -> one:(level * time) list -> check:int * int -> soft) ref =
  ref (fun _ _ ~src:_ ~pin:_ ~zero:_ ~one:_ ~check:_ -> failwith "pulses_checked_ref")

(* the steps lowering, tied after its definition *)
let steps_ref : (st -> node list -> unit) ref = ref (fun _ _ -> ())

(* r3-b2: a receive's ~within else_ goes on after the receive (proto.mli:
   "then the steps after the receive unless it jumps"): the label after
   the receive being lowered, for its hunt's else block *)
let within_cont : int option ref = ref None

(* a receive right after a wait for its pin's edge (Barrel_model.wake_budget):
   its budget, for the transfer *)
let wake_next : int option ref = ref None
(* /r3-b2 *)

(* the frame's leaf for a ~else_: run the steps (they end in fail/goto) *)
(* verif/tv's certificate (Barrel_cert): a loop's head label, its item,
   and whether the head is past the zero test of its count (true) or
   before it (false) *)
let on_loop : (st -> int -> node -> bool -> unit) ref = ref (fun _ _ _ _ -> ())

(* a bit loop's run (items' bit_loop): its first branch, the run's
   length and bit step *)
let on_bitrun : (st -> node -> int -> int -> unit) ref = ref (fun _ _ _ _ -> ())

(* a software hunt's loop (hunt, no ~within, NRZ, no clock): its top and
   found labels, port, pattern width and wire-order pattern *)
let on_shunt : (st -> int -> int -> int -> int -> int -> unit) ref = ref (fun _ _ _ _ _ _ -> ())

let rec has_reads (l : node list) =
  List.exists
    (function
      | Field _ | Expect _ | Reserved _ | Skip _ | Stream _ | Crc _ | Stuffed _ | Chars _ | By_receiver _ | Monitored _ | Arbitration _ -> true
      | Branch (_, a, b) -> has_reads a && has_reads b (* both: else a clock too many *)
      | _ -> false)
    l

(* r4-skip: a run-time count's per-word registers (count, shift), worked
   out before the frame starts (rt_prepare), by the field node *)
let rt_pre : (node * (int * int) list) list ref = ref []

(* the vars a frame's items write *)
let rec frame_writes (l : node list) =
  List.concat_map
    (function
      | Field { x; into; _ } -> Rm.reg_ids x @ (match into with Some y -> Rm.reg_ids y | None -> [])
      | Crc { ok; over; _ } -> (match ok with Some y -> Rm.reg_ids y | None -> []) @ frame_writes over
      | Chars { ok; over; else_; _ } -> (match ok with Some y -> Rm.reg_ids y | None -> []) @ frame_writes over @ frame_writes (Option.value else_ ~default:[])
      | Stream { count; else_; _ } -> (match count with Some y -> Rm.reg_ids y | None -> []) @ frame_writes (Option.value else_ ~default:[])
      | Arbitration { won; over } -> Rm.reg_ids won @ frame_writes over
      | Assign (d, _) -> Rm.reg_ids d
      | Expect (_, l) | By_receiver l -> frame_writes l
      | Stuffed { over; else_; _ } -> frame_writes over @ frame_writes (Option.value else_ ~default:[])
      | Monitored { over; else_ } -> frame_writes over @ frame_writes else_
      | Branch (_, a, b) -> frame_writes a @ frame_writes b
      | Machine _ -> [ -1 ]
      | _ -> [])
    l

(* a plain receive's field with a run-time count (read bit by bit) *)
let rec has_rt_field (l : node list) =
  List.exists
    (function
      | Field { bits = Some nb; _ } -> const_value nb = None
      | Crc { over; _ } | By_receiver over | Monitored { over; _ } | Arbitration { over; _ } -> has_rt_field over
      | Branch (_, a, b) -> has_rt_field a || has_rt_field b
      | _ -> false)
    l
(* /r4-skip *)
(* r4-usbfs: a receive's consecutive plain fields that fit one port word
   (usb's ADDR and ENDP: 7 + 4 bits), read as one (one RX item, LSB first:
   the first field the low bits); in a transfer with line features *)
let coalesce_run (l : node list) =
  let rec go acc n = function
    | Field { x = { e = Reg (_, _, id); width; _ }; bits = None; into = None; order = None } :: rest when width <= 16 && n + width <= 16 -> go ((id, width) :: acc) (n + width) rest
    | rest -> (List.rev acc, n, rest)
  in
  match go [] 0 l with (_ :: _ :: _ as fs), n, rest -> Some (fs, n, rest) | _ -> None

let rec items st fr ~sending (l : node list) =
  let outer_follow = !reads_follow (* r4-skip *) in
  (* a run of branches on consecutive bits of one word with the same arms
     (NEC's 32 data bits): one loop over a shifted copy *)
  let bit_of (n : node) =
    match n with
    | Branch ({ e = Select (v, h, l); _ }, a, b) when h = l -> Some (v, h, a, b)
    | _ -> None
  in
  let same x y = try x = y with Invalid_argument _ -> false in
  (* The early clock: a branch (on bits just read, our clock) whose every
     path starts with a released bit (a read's, or a skip's) sends that
     clock before the test: the test then has a bit time more. A read
     takes the captured bit as its first; a skip's is drained. *)
  let released_first = function
    | By_receiver (Field { bits = None; _ } :: _ | Crc { over = Field { bits = None; _ } :: _; _ } :: _) :: _ -> true
    | Skip x :: _ -> ( match const_value x with Some b -> int_of_string ("0b" ^ b) > 0 | None -> false)
    | _ -> false
  in
  let early n rest =
    match n with
    | Branch (c, a, b)
      when sending && (not fr.recv) && fr.oe && fr.soft = None && fr.chars = None && (not fr.mon) && (not fr.arb) && fr.preclk = 0 && st.drain = None
           && (match fr.line.timing with Clocked _ -> true | _ -> false)
           && (match st.cur with Some { x_trace = Ev { kind = Ev_in | Ev_rd; _ } :: _; _ } -> true | _ -> false)
           && released_first (if a = [] then rest else a)
           && released_first (if b = [] then rest else b) ->
        (* an empty arm: the next item goes into both *)
        if a = [] || b = [] then (
          match rest with
          | r1 :: rest' -> Some (c, (if a = [] then [ r1 ] else a @ [ r1 ]), (if b = [] then [ r1 ] else b @ [ r1 ]), rest')
          | [] -> None)
        else Some (c, a, b, rest)
    | _ -> None
  in
  let early_branch (c, a, b) =
    flush_pending st fr;
    flush_skip st fr;
    out_item st fr ~f:B.rx_flags 0 (N 1);
    event_ev st Ev_out 1;
    let l_else = label st and l_end = label st in
    jump_false st c l_else;
    let pend = fr.pending in
    let arm l =
      fr.preclk <- 1;
      items st fr ~sending l;
      flush_pending st fr;
      flush_skip st fr;
      drain_flush st;
      if fr.preclk <> 0 then unsupported "barrel: the early clock was not taken"
    in
    fork st
      (fun () ->
        arm a;
        emit st (Jmp { target = l_end }))
      (fun () ->
        place st l_else;
        fr.pending <- pend;
        arm b);
    place st l_end
  in
  let rec go l =
    (match l with _ :: rest -> reads_follow := outer_follow || has_reads rest | [] -> reads_follow := outer_follow) (* r4-skip *);
    go1 l
  and go1 = function
    | [] -> ()
    (* r4-usbfs *)
    | l when !hw_line_on && (not sending) && fr.recv && fr.lsb && fr.soft = None && fr.chars = None && fr.hunted = 0 && lanes fr.line = 1 && coalesce_run l <> None ->
        let fs, n, rest = Option.get (coalesce_run l) in
        flush_pending st fr;
        flush_skip st fr;
        with_cat st "frame fields (receive)" (fun () ->
            let r = get_word st fr n in
            (match !crc_tail with
            | Some (over, nb, cell) when over == l && rest = [] ->
                cell := Some (get_word st fr nb)
            | _ -> ());
            crc_feed st fr r n;
            ignore
              (List.fold_left
                 (fun off (id, w) ->
                   let t = alloc st in
                   ext st t r off w;
                   store_word st id 0 (Wr (t, true));
                   release st t;
                   sflag_update st id;
                   off + w)
                 0 fs);
            release st r);
        go rest
    (* /r4-usbfs *)
    | n :: rest when early n rest <> None ->
        let c, a, b, rest = Option.get (early n rest) in
        early_branch (c, a, b);
        go rest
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
            let up = run 1 1 rest and down = run 1 (-1) rest in
            let len, step = if up >= down then (up, 1) else (down, -1) in
            if len >= 4 then (
              bit_loop st fr ~sending ~head:n v j0 step len a b;
              go (List.filteri (fun i _ -> i >= len) l))
            else (
              item st fr ~sending n;
              go rest)
        | None ->
            (* r4-usbfs: the frame's items after this one *)
            let saved = !item_cont in
            item_cont := rest @ saved;
            Fun.protect ~finally:(fun () -> item_cont := saved) (fun () -> item st fr ~sending n);
            go rest)
  in
  go l;
  reads_follow := outer_follow (* r4-skip *)

and bit_loop st fr ~sending ~head v j0 step len a b =
  flush_pending st fr;
  flush_skip st fr;
  let vv = eval st v in
  let k = j0 / 16 in
  let s = owned st (List.nth vv.ws k) in
  List.iteri (fun i w -> if i <> k then release_w st w) vv.ws;
  let lo = j0 mod 16 in
  let up = step > 0 in
  if up then (if lo > 0 then alu st SHR s s (I lo)) else if lo < 15 then alu st SHL s s (I (15 - lo));
  let c = alloc st in
  emit st (Ldi { rd = c; imm = len });
  let top = label st in
  place st top;
  !on_loop st top head true;
  !on_bitrun st head len step;
  if st.acc <> [] then event_ev st Ev_out 0;
  let shift : B.alu = if up then SHR else SHL in
  loop_trace st (Some len) (fun () ->
      (* each pass pays the shift, the count and the branch back *)
      st.acc <- dec_ops c @ [ B.Alu { f = shift; rd = s; ra = s; b = I 1; aux = 0 } ];
      let t = alloc st in
      ext st t s (if up then 0 else 15) 1;
      let l_else = label st and l_end = label st in
      emit st (Bi { kind = Beq; ra = t; imm = 0; target = l_else });
      release st t;
      fork st
        (fun () ->
          items st fr ~sending a;
          flush_pending st fr;
          flush_skip st fr;
          emit st (Jmp { target = l_end }))
        (fun () ->
          place st l_else;
          items st fr ~sending b;
          flush_pending st fr;
          flush_skip st fr);
      place st l_end);
  alu st shift s s (I 1);
  dec_branch st c top;
  release st c;
  release st s

and else_label ?cont ?(keep = false) st fr (steps : node list) =
  (* an out-of-line block: abort the port, run the steps; one block for
     every ~else_ with the same steps, port, machine and ~on depth *)
  let states = st.states and ons = st.ons in
  let same (p, s, ss, o, _) = p = fr.port && ss = states && o = ons && try s = steps with Invalid_argument _ -> false in
  (* r4-chip2: [keep] (a character receive armed by its machine, the
     block entered after the character's IN): the port is not aborted. Its
     repeating RX item has re-armed on the stop bit's read, as on the ok
     path, so a start bit that falls half a stop bit after a bad stop bit
     is caught (the reference's receive is ready by then; the abort and the
     goto's new item took ~6 instructions, ~48 cycles at 1 slot). The
     machine's gotos find the item armed (no new item); a Fail or the
     transaction's end stops it as on the ok path. *)
  let keep = keep && cont = None && (match fr.rxn with Some n -> fr.recv && List.assoc_opt fr.port st.armed = Some n && List.mem fr.port st.rx_open | None -> false) in
  let tbl = if keep then st.kept_elses else st.elses in
  (* r3-b2: a block that goes on at [cont] is its receive's own *)
  (* r4-fuzzfix: the block's junction: from the transfer each ~else_
     leaves (st.cur), through the block's label, so a shared block gets
     every source (resolve_junctions); the block's ops and holds count *)
  let from l = if !use_else_junction then match st.cur with Some x -> st.jedges <- (l, (Jx x, [])) :: st.jedges | None -> () in
  match (if cont = None then List.find_opt same tbl else None) with
  (* /r3-b2 *)
  | Some (_, _, _, _, l) -> from l; l
  | None ->
  let l = label st in
  from l;
  if cont = None then (if keep then st.kept_elses <- (fr.port, steps, states, ons, l) :: st.kept_elses else st.elses <- (fr.port, steps, states, ons, l) :: st.elses);
  let rxo = List.filter (( <> ) fr.port) st.rx_open in
  let rxo = if keep then fr.port :: rxo else rxo and rxq0 = if keep then [ (fr.port, Option.get fr.rxn) ] else [] in
  let armed = st.armed (* r3-a: the block's Gotos re-arm the machine's armed ports *) in
  st.pending_subs <-
    st.pending_subs
    @ [ (fun () ->
          with_cat st "error paths (~else_)" @@ fun () ->
          let save = st.acc and cur = st.cur and states0 = st.states and ons0 = st.ons and ll = st.last_line in
          let armed0 = st.armed in
          st.armed <- armed (* /r3-a *);
          st.pconf <- [];
          st.rx_open <- rxo;
          st.rxq <- rxq0 (* r4-chip2: was [] *);
          st.cur <- None;
          st.states <- states;
          st.ons <- ons;
          (* after the cut, no transfer goes on *)
          st.last_line <- None;
          place st l;
          (* r4-fuzzfix: a junction goes on here (it was a cut, so the
             time from an ~else_ to the next transfer on the port, a goto's
             or one in the block, was never checked). Its sources are the
             transfers the ~else_s leave, timed from their ends as on the
             ok path; JS_BARREL_ELSE_JUNCTION=0 restores the cut *)
          if !use_else_junction then st.pend <- [ (Jl l, []) ] (* r4-fuzzfix *);
          (* r4-tvfix (bug L): a word queued ahead of the tests that
             branch here (hoist_after_in) is behind the tested bit: wait
             until it is current (txr: the tested bit is through, as the
             DSL fails at its end), then stop it in its first phase. An
             abort right at the IN's result cut the bit short (mdio: MDC
             high 8 cycles of 12) *)
          if (not keep) && List.exists (fun (s, l') -> s == st && l' = l) !ahead_aborts then
            emit st (Wait { src0 = B.src_port fr.port 0; src1 = B.src_none; target = 0 });
          if not keep then emit st (Pabort { p = fr.port });
          rewinds st (* a cut send's (a block may serve a receive too: harmless there) *);
          !steps_ref st steps;
          (* r3-b2: then the steps after the receive, unless it jumped *)
          (match cont with
          | Some c when not (match st.c.rev with C.Op (Jmp _ | Fail _ | Done | Ret | B { cc = Always; _ }) :: _ -> true | _ -> false) -> emit st (Jmp { target = c })
          | _ -> ());
          (* /r3-b2 *)
          st.acc <- save;
          st.cur <- cur;
          st.states <- states0;
          st.ons <- ons0;
          st.armed <- armed0 (* r3-a *);
          st.last_line <- ll) ];
  l

and item st fr ~sending (n : node) =
  try item1 st fr ~sending n with Out_of_regs m when not (String.contains m '@') ->
    raise (Out_of_regs (Printf.sprintf "%s [soft %s] @ item %s" m (match fr.soft with Some s -> s.s_key | None -> "-") (String.trim (List.hd (String.split_on_char '\n' (Irshow.node 0 n))))))

(* The end of a checked region (monitored, arbitration) in a send: wait
   until its last bit has been read back before the OFF that disarms its
   handler. The OUTs only queue their words (an item op returns when the
   port takes the item, before it shifts a bit), so an OFF right after them
   would disarm the handler before any readback compare: the port's mis or
   lost flag would never reach it. The region's last word becomes a keep
   word (tx, keep: its readback is returned) and an IN takes it: the IN
   blocks until the word's last read, and the armed ~on cuts it if a
   compare failed. A region whose last port op is already an IN (a
   field's ~into) is drained by it. *)
and drain_checked st fr =
  flush_pack st;
  let port = fr.port in
  let targets = lazy (List.filter_map (function C.Op o -> C.target o | C.Lab _ -> None) st.c.rev) in
  let touches (o : B.op) =
    match o with
    | Out { p; _ } | In { p; _ } | At { p } | Drv { p; _ } | Pcfg { p; _ } | Pabort { p } | Outc { p; _ } | Inc { p; _ } | Pstat { p; _ } | Rdp { p; _ } -> p = port
    | Call _ | Ret | Done | Fail _ | On _ | Off _ -> true
    | _ -> false
  in
  let keep o0 o1 n =
    st.timed_ops <- o1 :: st.timed_ops;
    st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
    `Keep n
  in
  let rec find = function
    | C.Op (In { p; _ }) :: _ when p = port -> (`Drained, None)
    | C.Op (Out o as o0) :: rest when o.p = port && not o.f.seg ->
        if o.f.keep then (`Drained, None)
        else
          let o1 = B.Out { o with f = { o.f with keep = true } } in
          (keep o0 o1 o.n, Some (C.Op o1 :: rest))
    | C.Op (Outc o as o0) :: rest when o.p = port ->
        if o.f.keep then (`Drained, None)
        else
          let o1 = B.Outc { o with f = { o.f with keep = true } } in
          (keep o0 o1 (B.N o.n), Some (C.Op o1 :: rest))
    | (C.Op (Out o) as c) :: rest when Some o.p = fr.cport -> let r, l = find rest in (r, Option.map (fun l -> c :: l) l)
    | (C.Op o as c) :: rest when (not (B.jumps o)) && not (touches o) -> let r, l = find rest in (r, Option.map (fun l -> c :: l) l)
    | (C.Lab lb as c) :: rest when not (List.mem lb (Lazy.force targets)) -> let r, l = find rest in (r, Option.map (fun l -> c :: l) l)
    | _ -> (`None, None)
  in
  (* r4: the issue rule checks no ~on while the thread's port op is in D,
     X or W, and a port's flags reach the check the cycle after its W: an
     OFF fetched right behind the last read's IN (2 cycles after its X)
     would disarm the handler before a difference in the last bits fires
     it. An OFF of no entry first (a control op: the next fetch waits
     until it has left X, 3 cycles) puts the OFF's fetch, where the check
     is made, there. *)
  let settle () = emit st (Off { mask = 0 }) in
  match find st.c.rev with
  | `Drained, _ -> settle ()
  | `Keep n, Some rev ->
      st.c.rev <- rev;
      let r = alloc st in
      let i = B.In { r; p = port; n; al = al fr } in
      st.drain_ins <- i :: st.drain_ins;
      emit st i;
      event_ev st Ev_rd (match n with N k -> max 1 (k / lanes fr.line) | Nr _ -> 1);
      release st r;
      settle ()
  | _ ->
      (* the last word comes from a bit subroutine or a branch (stuffing):
         not drained *)
      issue st "a monitored or arbitration region whose last word is not found (a stuffed frame's): its end does not wait for the readback, so a difference in its last bits reaches the next armed ~on of the port, if any"

(* r4-B (TV bug B): an arbitration region of two words (i2c's address
   byte: 7 bits, then R/W). After a loss the port goes on with the lost
   word as a repeating RX word and drops the pending one, so the handler's
   first read is the lost word's: the first word's (the handler [l]) or the
   second's. Both words become keep words; an IN takes the first word's
   readback and re-arms the ~on to a second handler, which reads the frame
   from the second word on (the first's bits as sent: no loss in them). The
   re-arm is due before the second word's first read: two ops after the
   first word's end (its IN, the ON), at the thread's slot rate, inside
   the second word's first phase (i2c: t_hold + t_low). Regions of other
   shapes keep the one handler (a loss in a later word is read as the
   first's). *)
and arb_split st fr l e over =
  let port = fr.port in
  let rec scan acc = function
    | C.Op (On { target; _ }) :: _ when target = l -> Some acc
    | C.Op (Out { p; f; n = N k; _ } as o) :: rest when p = port && f.arb && not f.seg -> scan ((o, k) :: acc) rest
    | C.Op (Out { p; _ } | In { p; _ } | At { p } | Drv { p; _ } | Pcfg { p; _ } | Pabort { p } | Outc { p; _ } | Inc { p; _ } | Pstat { p; _ } | Rdp { p; _ }) :: _
      when p = port -> None
    | C.Op o :: rest when (not (B.jumps o)) && (match o with Call _ | Ret | Done | Fail _ | On _ | Off _ -> false | _ -> true) -> scan acc rest
    | _ -> None
  in
  let width = function Field { x; bits = None; into = None; order = None } -> Some x.width | _ -> None in
  match (scan [] st.c.rev, over) with
  | Some [ (w0, n0); (w1, n1) ], first :: _ :: _ when width first = Some n0 && fr.cport = None ->
      let keep_ (o : B.op) = match o with Out x -> B.Out { x with f = { x.f with keep = true } } | o -> o in
      st.c.rev <-
        List.map
          (function
            | C.Op o0 when o0 == w0 || o0 == w1 ->
                let o1 = keep_ o0 in
                st.timed_ops <- o1 :: st.timed_ops;
                st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
                C.Op o1
            | c -> c)
          st.c.rev;
      let l1 = label st in
      fr.lost2 <- (l1, n1, first) :: fr.lost2;
      let r = alloc st in
      emit st (In { r; p = port; n = N n0; al = al fr });
      event_ev st Ev_rd n0;
      let on = B.On { entry = min 3 e; src = B.src_port port 2; target = l1 } in
      st.drain_ins <- on :: st.drain_ins;
      emit st on;
      let i = B.In { r; p = port; n = N n1; al = al fr } in
      st.drain_ins <- i :: st.drain_ins;
      emit st i;
      event_ev st Ev_rd n1;
      release st r
  | _ -> ()
(* /r4-B *)

(* r4-skip: a receive's field with a run-time count c (<= its width): the
   first c bits in wire order (MSB first: the top ones), the rest 0, as the
   interpreter reads it. Bit by bit with the 1-bit repeating RX item
   (bitwise, as after a software hunt: no item of another size can follow
   a 1-bit keep word in time, and an item queued before its IN hangs the
   port: tport takes none while a 1-bit keep word is current or its result
   held), a counted loop a word: IN, shift in, the CRC's step; then the
   word moves up by its missing bits. On our clock without clock-out a
   clock bit a read, one ahead: the next bit's (when more of the frame
   is read, always; else while bits remain) before each IN. Plain lines
   only (no stuffing, characters, NRZI, lanes: those read the whole width,
   a gap). *)
and rt_plain fr = fr.recv && fr.soft = None && fr.chars = None && fr.nrzi = None && lanes fr.line = 1 && fr.hunted = 0

and rt_field_rx st fr node (x : expr) nb =
  flush_pending st fr;
  flush_skip st fr;
  drain_flush st;
  let id = match x.e with Reg (_, _, id) -> id | _ -> unsupported "barrel: a run-time count read into %s (a var)" (show_cond x) in
  if fr.rxn <> Some 1 then rx_item st fr 1;
  fr.bitwise <- true;
  let more = !reads_follow in
  let cp = fr.cport <> None in
  let pre = List.assq_opt node !rt_pre in
  let c =
    match pre with
    | Some _ -> -1
    | None ->
        let vn = eval st nb in
        let c = owned st (List.hd vn.ws) in
        release_ws st (List.tl vn.ws);
        clamp st c x.width ~up:false;
        c
  in
  (* the first word's first clock, unless one is queued: when more is
     read, before the zero test (the next read's then, if c = 0) *)
  if cp && more && fr.ck_ahead = 0 then (
    clock_item st fr (N 1);
    fr.ck_ahead <- 1);
  let nw = chunks x.width in
  let order = List.init nw (fun k -> if fr.lsb then k else nw - 1 - k) in
  let t = alloc st in
  List.iteri
    (fun i k ->
      let n = top_bits x.width k in
      let last_word = i = nw - 1 in
      let ck, sh =
        match pre with
        | Some l -> (
            match List.nth l i with
            | ck, -1 -> (ck, rt_shift st fr ck n)
            | p -> p)
        | None -> rt_word st fr c n ~last_word
      in
      let acc = alloc st in
      emit st (Ldi { rd = acc; imm = 0 });
      let dn = label st and lp = label st in
      emit st (Bi { kind = Beq; ra = ck; imm = 0; target = dn });
      (* a later word runs only after a full one, whose last pass queued its clock *)
      if cp && i = 0 && fr.ck_ahead = 0 then clock_item st fr (N 1);
      if st.acc <> [] then event_ev st Ev_out 0;
      place st lp;
      loop_trace st None (fun () ->
          (if cp then
             if more then clock_item st fr (N 1)
             else
               let q = label st and skip = label st in
               if last_word then emit st (Bi { kind = Beq; ra = ck; imm = 1; target = skip })
               else (
                 (* the next word's count: c (inline), or its register *)
                 let cn = match pre with Some l -> fst (List.nth l (i + 1)) | None -> c in
                 emit st (Bi { kind = Bne; ra = ck; imm = 1; target = q });
                 emit st (Bi { kind = Beq; ra = cn; imm = 0; target = skip }));
               place st q;
               clock_item st fr (N 1);
               place st skip);
          emit st (In { r = t; p = fr.port; n = N 1; al = Lsb });
          event_ev st Ev_in 1;
          if fr.lsb then (
            alu st SHR acc acc (I 1);
            ins st acc t 15 1)
          else (
            alu st ADD acc acc (R acc);
            alu st OR acc acc (R t));
          crc_feed st fr t 1;
          dec_branch st ck lp;
          (* the pass's work after its IN is the pass's (not the next event's) *)
          if st.acc <> [] then event_ev st Ev_out 0);
      place st dn;
      alu st (if fr.lsb then SHR else SHL) acc acc (R sh);
      store_word st id k (Wr (acc, true));
      release st acc;
      release st sh;
      release st ck)
    order;
  if cp then fr.ck_ahead <- (if more then 1 else 0);
  release st t;
  if c >= 0 then release st c;
  rt_pre := List.filter (fun (n, _) -> n != node) !rt_pre;
  sflag_update st id

(* a word's count ck := min (c, n), c -= ck (but the last word), and its
   shift sh := (16 or n) - ck *)
and rt_word st fr c n ~last_word =
  let ck = alloc st in
  alu st MOV ck c (R 0);
  clamp st ck n ~up:false;
  if not last_word then alu st SUB c c (R ck);
  (ck, rt_shift st fr ck n)

and rt_shift st fr ck n =
  let sh = alloc st in
  emit st (Ldi { rd = sh; imm = (if fr.lsb then 16 else n) });
  alu st SUB sh sh (R ck);
  sh

(* ck only (the shift with the word): fewer registers held over a hunt *)
and rt_count st c n ~last_word =
  let ck = alloc st in
  alu st MOV ck c (R 0);
  clamp st ck n ~up:false;
  if not last_word then alu st SUB c c (R ck);
  (ck, -1)

(* r4-skip: a send whose first item is short (under 16 bits) and whose
   later fields are expressions: their words are worked out before the
   first item, so only OUTs follow it (i2s's clocks: WS's first bit, then
   23 bits worked out from k and tdm in that bit). The frame reads nothing
   and assigns nothing, so the values are those at its start. In order, as
   long as 3 registers stay free; an equal expression once. *)
and presend_prepare st fr (its : node list) =
  let rec plain = function
    | Field { into = None; _ } | Reserved _ | Expect _ | Skip _ -> true
    | Branch (_, a, b) -> List.for_all plain a && List.for_all plain b
    | _ -> false
  in
  let short = function
    | Field { x; bits = None; into = None; order = None } -> x.width < 16
    | Reserved c | Expect (c, _) -> c.width < 16
    | _ -> false
  in
  let rec fields = function
    | Field { x; bits = None; into = None; order = None } -> (match x.e with Reg _ | Const _ -> [] | _ -> [ x ])
    | Branch (_, a, b) -> List.concat_map fields a @ List.concat_map fields b
    | _ -> []
  in
  match its with
  | first :: rest when (not fr.recv) && fr.soft = None && fr.chars = None && List.for_all plain its && short first ->
      List.iter
        (fun (x : expr) ->
          if presend_find x = None && List.length st.free >= chunks x.width + 3 then presend := (x, eval st x) :: !presend)
        (List.concat_map fields rest)
  | _ -> ()

and presend_release st =
  List.iter (fun (_, (v : v)) -> release_ws st v.ws) !presend;
  presend := []

(* before the frame: the counts of its run-time count fields that the
   frame does not write (rt_field_rx then has only the loops between its
   bits) *)
and rt_prepare st fr its =
  let written = frame_writes its in
  let rec walk l =
    List.iter
      (fun (n : node) ->
        match n with
        | Field { x; bits = Some nb; _ } when const_value nb = None && not (List.exists (fun i -> List.mem i written) (Rm.reg_ids nb)) ->
            let vn = eval st nb in
            let c = owned st (List.hd vn.ws) in
            release_ws st (List.tl vn.ws);
            clamp st c x.width ~up:false;
            let nw = chunks x.width in
            let order = List.init nw (fun k -> if fr.lsb then k else nw - 1 - k) in
            (* c <= the width: the last word's count is what is left (c) *)
            let regs = List.mapi (fun i k -> if i = nw - 1 then (c, -1) else rt_count st c (top_bits x.width k) ~last_word:false) order in
            rt_pre := (n, regs) :: !rt_pre
        | Crc { over; _ } | By_receiver over | Monitored { over; _ } | Arbitration { over; _ } -> walk over
        | _ -> () (* not in a branch's arms: a path that skips the field would keep its registers *))
      l
  in
  walk its

(* r4-skip: a CRC's bits are read after what it covers *)
and crc_items st fr ~sending over =
  let rf = !reads_follow in
  if not sending then reads_follow := true;
  items st fr ~sending over;
  reads_follow := rf

and item1 st fr ~sending (n : node) =
  let c =
    match n with
    | Field _ -> if sending then "frame fields (send)" else "frame fields (receive)"
    | Expect _ | Reserved _ | Skip _ -> "constant bits"
    | Crc _ -> "CRC and parity"
    | Stuffed _ -> "stuffing (inline)"
    | Chars _ -> "characters (start, parity, stop)"
    | Stream _ -> "streams"
    | Branch _ -> "branches (tests)"
    | _ -> "frame other"
  in
  with_cat st c @@ fun () ->
  match n with
  (* lx-clock: field ~order: the field in its own bit order, its words
     their own items (the constant bits and a packed word before it go
     out first, in the line's order; the OUT / IN alignment then BREVs
     in the port's W stage at no op) *)
  | Field ({ order = Some o; _ } as f) when (o = Lsb_first) <> fr.lsb ->
      if fr.soft <> None || fr.chars <> None || lanes fr.line > 1 then
        unsupported "barrel: field ~order inside stuffed or chars, or on lanes (their bit builders keep the line's order)";
      flush_pending st fr;
      flush_pack st;
      let save = fr.lsb and pack = !use_pack in
      fr.lsb <- o = Lsb_first;
      (* not packed: its words are its own items anyway *)
      use_pack := false;
      Fun.protect ~finally:(fun () -> fr.lsb <- save; use_pack := pack) (fun () ->
          item st fr ~sending (Field { f with order = None });
          flush_pending st fr;
          flush_pack st)
  (* /lx-clock *)
  | Field { x; bits; into; order = _ } ->
      if sending then (
        flush_skip st fr;
        (* read back: these words are keep items (their results are the IN's below) *)
        if into <> None then (flush_pending st fr; fr.keep <- true);
        let nw = chunks x.width in
        let order = List.init nw (fun k -> if fr.lsb then k else nw - 1 - k) in
        (* a var's words load one at a time; an expression is worked out whole *)
        let pre = presend_find x (* r4-skip *) in
        let whole = match pre with Some (_, v) -> Some v | None -> (match x.e with Reg _ -> None | _ -> Some (eval st x)) in
        let word k = match (whole, x.e) with Some v, _ -> List.nth v.ws k | None, Reg (_, _, id) -> load_word st id k | _ -> assert false in
        let done_ w = if whole = None then release_w st w in
        (match bits with
        | None ->
            List.iter
              (fun k ->
                let w = word k and n = top_bits x.width k in
                (match w with
                | Wi c when fr.soft = None && fr.chars = None && fr.crcs = [] && fr.pars = [] ->
                    let bits = List.init n (fun i -> c land (1 lsl i) <> 0) in
                    fr.pending <- List.rev_append (if fr.lsb then bits else List.rev bits) fr.pending
                | _ ->
                    flush_pending st fr;
                    (if fr.crcs <> [] || fr.pars <> [] then
                       let r, own = reg_of st w in
                       crc_feed st fr r n;
                       if own then release st r);
                    put_word st fr w n);
                done_ w)
              order
        | Some nb ->
            (* the first nb bits in wire order: a run-time count *)
            flush_pending st fr;
            List.iteri
              (fun i k ->
                let n = top_bits x.width k in
                (* c := clamp (nb - 16 i, 0, n), nb worked out again each word *)
                let vn = eval st nb in
                let c = owned st (List.hd vn.ws) in
                if i > 0 then (
                  (* below 0: 0 (the borrow) *)
                  alu st SUB c c (I (16 * i));
                  let z = alloc st in
                  emit st (Ldi { rd = z; imm = 0 });
                  alux st SEL c z (R c) 1;
                  release st z);
                clamp st c n ~up:false;
                let w = word k in
                (match into with
                | None -> put_word_rt st fr w c n
                | Some d ->
                    (* the read-back of a run-time count: the IN takes the
                       OUT's count (c bits, right-aligned), 0 when none *)
                    if fr.soft <> None || fr.chars <> None then unsupported "barrel: a read-back (~into) of a run-time count of stuffed or character bits";
                    if fr.line.inverted then unsupported "barrel: a read-back (~into) of a run-time count on a line ~inverted" (* lx-alpha *);
                    let id = match dest_parts d with [ { e = Reg (_, _, id); _ } ] -> id | _ -> unsupported "barrel: ~into a part of a var" in
                    let r = alloc st in
                    emit st (Ldi { rd = r; imm = 0 });
                    put_word_rt st fr w c n ~after:(fun () ->
                        drain_flush st;
                        emit st (In { r; p = fr.port; n = Nr c; al = al fr });
                        event_ev st Ev_rd n);
                    store_word st id k (Wr (r, true));
                    release st r);
                release st c;
                done_ w)
              order);
        (match whole with Some v when pre = None -> release_ws st v.ws | _ -> ());
        if into <> None then (flush_pending st fr; fr.keep <- false);
        match into with
        | Some _ when bits <> None -> () (* read back word by word above *)
        | Some d ->
            (* read back what was sent (cap): IN the same bits *)
            (match dest_parts d with
            | [ { e = Reg (_, _, id); _ } ] ->
                List.iter
                  (fun k ->
                    let r = port_in st fr (top_bits x.width k) in
                    store_word st id k (Wr (r, true));
                    release st r)
                  order
            | _ -> ())
        | None -> ())
      else if (match bits with Some nb -> const_value nb = None && rt_plain fr | None -> false) then rt_field_rx st fr n x (Option.get bits)
      else (
        flush_pending st fr;
        flush_skip st fr;
        (* read into the var's parts *)
        let parts = match x.e with Concat _ -> dest_parts x | _ -> [ x ] in
        let parts = if fr.lsb then List.rev parts else parts in
        List.iter
          (fun (p : expr) ->
            match p.e with
            | Reg (_, _, id) ->
                let nw = chunks p.width in
                let ks = List.init nw (fun k -> k) in
                let ks = if fr.lsb then ks else List.rev ks in
                List.iter
                  (fun k ->
                    let nb = top_bits p.width k in
                    let into = match home st id k with Hreg h when fr.nrzi = None -> Some h | _ -> None in
                    let r = get_word ?into st fr nb in
                    crc_feed st fr r nb;
                    store_word st id k (Wr (r, true));
                    release st r)
                  ks;
                sflag_update st id
            | _ -> unsupported "barrel: a field read into %s" (show_cond p))
          parts)
  | Expect (c, else_) ->
      if sending then put_const st fr c
      else (
        flush_pending st fr;
        flush_skip st fr;
        let bits = const_bits fr c in
        let n = List.length bits in
        let vs = const_words (Option.get (const_value c)) c.width in
        let l = else_label st fr else_ in
        let rec go k =
          if k < chunks n then (
            let nb = top_bits n k in
            let r = get_word st fr nb in
            crc_feed st fr r nb;
            let cv = match List.nth vs k with Wi x -> x | _ -> 0 in
            alu st CMP 0 r (I cv);
            emit st (B { cc = NZ; target = l });
            release st r;
            go (k + 1))
        in
        go 0)
  | Reserved c ->
      if sending then put_const st fr c
      (* lx-data: in our send, bits the receiver drives that nothing reads
         (an ACK slot): released items, as a send's skip (the read of them
         had no item: its IN never returned) *)
      else if !lx_rsv_only && (not fr.recv) && (not fr.oe) && fr.crcs = [] && fr.pars = [] && fr.soft = None && fr.chars = None && fr.preclk = 0 && lanes fr.line = 1 then (
        flush_pending st fr;
        flush_skip st fr;
        let rec go n =
          if n > 0 then (
            let k = min 16 n in
            out_item st fr ~f:B.no_flags 0 (N k);
            event_ev st Ev_out k;
            go (n - k))
        in
        go c.width)
      (* /lx-data *)
      else if fr.crcs = [] && fr.pars = [] && fr.soft = None && fr.chars = None then fr.pend_skip <- fr.pend_skip + c.width
      else (
        flush_skip st fr;
        let rec go n =
          if n > 0 then (
            let k = min 16 n in
            let r = get_word st fr k in
            crc_feed st fr r k;
            release st r;
            go (n - k))
        in
        go c.width)
  | Skip x -> (
      flush_pending st fr;
      match const_value x with
      | Some b ->
          let n = int_of_string ("0b" ^ b) in
          (* a clock sent ahead is this skip's first: its captured bit is drained *)
          let n =
            if sending && fr.preclk > 0 && n > 0 then (
              fr.preclk <- fr.preclk - 1;
              (st.drain <-
                 match st.drain with
                 | Some (x, p, k) -> Some (x, p, k + 1)
                 | None -> Some ((match st.cur with Some x -> x | None -> assert false), fr.port, 1));
              n - 1)
            else n
          in
          if sending then (
            let oe = fr.oe in
            fr.oe <- false;
            let rec go n =
              if n > 0 then (
                let k = min 16 n in
                (* released, not returned: the word's data is not used *)
                out_item st fr ~f:B.no_flags 0 (N k);
                event_ev st Ev_out k;
                go (n - k))
            in
            go n;
            fr.oe <- oe)
          else fr.pend_skip <- fr.pend_skip + n
      | None ->
          (* run-time: <= 16 a word, a loop *)
          let v = eval st x in
          let nr = owned st (List.hd v.ws) in
          let lp = label st and dn = label st in
          if not sending then rx_item st fr 1;
          place st lp;
          !on_loop st lp n false;
          emit st (Bi { kind = Beq; ra = nr; imm = 0; target = dn });
          let r = alloc st in
          if sending then (
            out_item st fr ~f:B.no_flags 0 (N 1);
            (* r3-a: the loop, for the send's end (mark) *)
            (match st.c.rev with C.Op (Out _ as o) :: _ -> st.skip_loops <- (lp, dn, o) :: st.skip_loops | _ -> ());
            (* /r3-a *)
            event_ev st Ev_out 1)
          else (
            emit st (In { r; p = fr.port; n = N 1; al = Lsb });
            event_ev st Ev_in 1);
          release st r;
          alu st SUB nr nr (I 1);
          emit st (Jmp { target = lp });
          place st dn;
          release st nr)
  | Stream _ -> stream st fr ~sending n
  | Crc { width; poly; init; xor_out; ok; over } ->
      flush_pending st fr;
      flush_skip st fr;
      if width = 1 then (
        let p = alloc st in
        emit st (Ldi { rd = p; imm = init land 1 });
        fr.pars <- p :: fr.pars;
        crc_items st fr ~sending over;
        flush_pending st fr (* r4-fuzzfix D6: its own bits, fed, before it *);
        fr.pars <- List.filter (( <> ) p) fr.pars;
        if xor_out land 1 = 1 then alu st XOR p p (I 1);
        if sending then put_word st fr (Wr (p, false)) 1
        else (
          let r = get_word st fr 1 in
          alu st CMP 0 r (R p);
          (match ok with
          | Some { e = Reg (_, _, id); _ } ->
              set_cc st r Z;
              store_word st id 0 (Wr (r, true))
          | _ -> ());
          release st r);
        release st p)
      else
        let wide = width > 16 in
        let pi = poly_ix st width poly in
        (* r3-de: the CRC op's state (Bisa section 3): a pair rd:rd+1 has
           its high half in rd + 1; MSB first, the state is MSB-aligned
           (in the register, or the pair), so it sits [sh] bits up while
           the frame runs, and comes down after it (LSB first it is
           LSB-aligned) *)
        let rd, hi = if wide then (let a, b = alloc_pair st in (a, Some b)) else (alloc st, None) in
        let sh = if fr.lsb then 0 else (if wide then 32 else 16) - width in
        (* r4-usbfs: LSB first the op's state is the reflected form (Bisa
           section 3: bit 0 is x^(width-1), the bit sent first), so init,
           xor_out and the residue go in reflected, and the check bits are
           sent / compared as they are on the wire (no BREV) *)
        let rf v = if fr.lsb then reflect ~width v else v in
        let ini = (rf init lsl sh) land 0xFFFFFFFF in
        (match hi with
        | Some h ->
            emit st (Ldi { rd = h; imm = (ini lsr 16) land 0xFFFF });
            emit st (Ldi { rd; imm = ini land 0xFFFF })
        | None -> emit st (Ldi { rd; imm = ini land 0xFFFF }));
        let cr = rd in
        fr.crcs <- (cr, pi, wide) :: fr.crcs;
        let counted = List.exists (function Stream { count = Some _; _ } -> true | _ -> false) over in
        let cell = ref None in
        let saved_tail = !crc_tail in
        crc_tail := (if (not sending) && (not wide) && (not counted) && fr.lsb && !hw_line_on && (match !eop_latch with Some (p, _) -> p = fr.port | None -> false) then Some (over, width, cell) else None);
        Fun.protect ~finally:(fun () -> crc_tail := saved_tail) (fun () -> crc_items st fr ~sending over);
        flush_pending st fr (* r4-fuzzfix D6: its own bits, fed, before it *);
        fr.crcs <- List.filter (fun (r, _, _) -> r <> cr) fr.crcs;
        (if sh > 0 then
           match hi with
           | None -> alu st SHR rd rd (I sh)
           | Some h ->
               let t = alloc st in
               alu st SHR rd rd (I sh);
               alu st SHL t h (I (16 - sh));
               alu st OR rd rd (R t);
               alu st SHR h h (I sh);
               release st t);
        (* high word first (LSB first: low word first, bit 0 goes first) *)
        let regs = if fr.lsb then rd :: Option.to_list hi else Option.to_list hi @ [ rd ] in
        (* /r3-de *)
        (* value: reg xor xor_out, x^(width-1) first: MSB-first words *)
        let xr = rf xor_out in
        let hi_first = not fr.lsb in
        let xo k = if wide then if (k = 0) = hi_first then (xr lsr 16) land 0xFFFF else xr land 0xFFFF else xr land 0xFFFF in
        let wbits k = if wide then if (k = 0) = hi_first then width - 16 else 16 else width in
        if sending then
          List.iteri
            (fun k r ->
              if xo k <> 0 then alu st XOR r r (I (xo k));
              let nb = wbits k in
              put_word st fr (Wr (r, false)) nb)
            regs
        else if counted then (
          (* the residue over the whole words read *)
          (match ok with
          | Some { e = Reg (_, _, id); _ } ->
              let res = rf (residue ~width ~poly ~init ~xor_out) in
              List.iteri (fun k r -> alu st (if k = 0 then CMP else CMPC) 0 r (I (if wide && (k = 0) = hi_first then res lsr 16 else res land 0xFFFF))) regs;
              let t = alloc st in
              set_cc st t Z;
              store_word st id 0 (Wr (t, true));
              release st t
          | _ -> ()))
        else (
          let t = alloc st in
          List.iteri
            (fun k r ->
              let nb = wbits k in
              let g = match !cell with Some g -> g | None -> get_word st fr nb in
              if xo k <> 0 then alu st XOR r r (I (xo k));
              alu st (if k = 0 then CMP else CMPC) 0 g (R r);
              release st g)
            regs;
          (match ok with
          | Some { e = Reg (_, _, id); _ } ->
              set_cc st t Z;
              store_word st id 0 (Wr (t, true))
          | _ -> ());
          release st t);
        List.iter (release st) regs;
        (* r4-ahead: the frame's last read was the check's (crc_tail): the
           hunt queued behind the EOP (its registers free again) *)
        if (not sending) && !cell <> None then (match !ah_hook with Some f when !item_cont = [] && not !ah_hooked -> f () | _ -> ())
  (* lx-alpha *)
  | (Stuffed _ | Monitored _ | Arbitration _) when fr.line.inverted ->
      unsupported "barrel: stuffed, monitored or arbitration items on a line ~inverted (the port has no invert bit: docs/studies/lang-ext.md, ask 9)"
  (* /lx-alpha *)
  (* r4-usbfs: the port stuffs (x6) and checks (flag mis): the items as
     they are; a receive's ~else_ on mis, read once at the end (PSTAT;
     the lend stream's exit reads it there) *)
  | Stuffed { over; else_; _ } when !hw_stuff_port = Some fr.port ->
      hw_stuff_port := None;
      let el = match else_ with Some steps when not (sending && fr.oe) -> Some (else_label st fr steps) | _ -> None in
      hw_stuff_else := el;
      hw_lend_done := false;
      items st fr ~sending over;
      hw_stuff_else := None;
      (match el with
      | Some l when not !hw_lend_done ->
          flush_pending st fr;
          flush_skip st fr;
          let t = alloc st in
          emit st (Pstat { r = t; p = fr.port });
          latch_save st fr.port t;
          (* C := bit 2 (mis) *)
          alu st SHR t t (I 3);
          emit st (B { cc = C; target = l });
          release st t
      | _ -> ());
      hw_lend_done := false
  (* /r4-usbfs *)
  | Stuffed { after; value; over; else_ } ->
      flush_pending st fr;
      flush_skip st fr;
      let value = match value with Some { e = Const b; _ } -> Some (b = "1") | Some _ -> Some true | None -> None in
      let s = if sending && fr.oe then soft_tx st fr ~after ~value else soft_rx st fr ~after ~value in
      (* init: acc := sentinel, run := 0, last := idle *)
      let acc = List.nth s.s_regs 1 and run = List.nth s.s_regs 2 in
      ignore acc;
      if sending && fr.oe then soft_init st s (* r4-slots *);
      emit st (Ldi { rd = run; imm = 0 });
      if value = None then emit st (Ldi { rd = List.nth s.s_regs 3; imm = 1 });
      let outer = fr.soft and outer_stuff = fr.stuff in
      fr.soft <- Some s;
      fr.stuff <- Some (after, value);
      items st fr ~sending over;
      fr.stuff <- outer_stuff;
      if sending && fr.oe then flush_soft_partial st fr
      else (
        (* stuff error check once at the end, and after each word read: run = 0xFF *)
        match else_ with
        | Some steps ->
            let l = else_label st fr steps in
            emit st (Bi { kind = Beq; ra = run; imm = 0xFF; target = l })
        | None -> ());
      fr.soft <- outer;
      List.iter (release st) s.s_regs
  | Chars { parity; stop; ok; over; else_; data } ->
      flush_pending st fr;
      flush_skip st fr;
      (* lx-alpha *)
      if data < 5 || data > 9 then unsupported "barrel: chars ~data:%d (5 to 9 lowered)" data;
      let outer_data = !char_data in
      char_data := data;
      (* /lx-alpha *)
      let okr = match ok with Some _ when not sending -> let r = alloc st in emit st (Ldi { rd = r; imm = 1 }); Some r | _ -> None in
      let el = match else_ with Some steps when not sending -> Some (else_label ~keep:true st fr steps (* r4-chip2 *)) | _ -> None in
      let outer = fr.chars in
      fr.chars <- Some (parity, stop, okr, el);
      Fun.protect ~finally:(fun () -> char_data := outer_data (* lx-alpha *)) (fun () -> items st fr ~sending over);
      fr.chars <- outer;
      (match (ok, okr) with
      | Some { e = Reg (_, _, id); _ }, Some r ->
          store_word st id 0 (Wr (r, true));
          release st r
      | _ -> ())
  | By_receiver l when (match fr.line.timing with Pulses _ -> true | _ -> false) -> !pulses_byrx_ref st fr l
  | By_receiver l ->
      flush_pending st fr;
      flush_skip st fr;
      let oe = fr.oe in
      (* the receiver drives these bits *)
      if fr.recv then (
        (* lx-data: the receiver's ACK on a timed line: the repeating RX
           item reads on into the next word unless an item is queued
           before the byte's last bit (its IN returns at its last read,
           mid-bit, too late; tport section 2). So the ACK's item and a
           held level after it (DRV: the pin rests at the ACK's last bit
           until the next read's item, queued behind it, or through the
           transaction's end, as the interpreter's pin) go in around the
           byte's IN (the item before it, the DRV after it), with a temp no
           op since the IN touches. *)
        let lx_ack =
          match l with
          | [ Reserved c ] when fr.rxn <> None && fr.soft = None && fr.chars = None && fr.crcs = [] && fr.pars = [] && lanes fr.line = 1
                                && c.width <= 16 && const_value c <> None
                                && (match fr.line.timing with Period _ -> true | _ -> false) -> (
              (* the ops since this port's last IN (latest first), none a
                 port op, jump or label *)
              let rec since acc = function
                | C.Op (In { p; _ } as o) :: rest when p = fr.port -> Some (List.rev acc, o, rest)
                | (C.Op o as i) :: rest when (not (B.jumps o)) && (match o with Out _ | In _ | At _ | Drv _ | Pcfg _ | Pabort _ | Outc _ | Inc _ | Pstat _ | Rdp _ | Call _ | Ret | Done | Fail _ | On _ | Off _ | Wait _ -> false | _ -> true) -> since (i :: acc) rest
                | _ -> None
              in
              match since [] st.c.rev with
              | None -> None
              | Some (after, inop, rest) ->
                  let touched = List.concat_map (function C.Op o -> let e = B.effects o in e.r @ e.w | C.Lab _ -> []) after @ (let e = B.effects inop in e.r @ e.w) in
                  match List.find_opt (fun r -> not (List.mem r touched)) st.free with
                  | None -> None
                  | Some r -> Some (c, after, inop, rest, r))
          | _ -> None
        in
        fr.oe <- true;
        match lx_ack with
        | Some (c, after, inop, rest, r) ->
            flush_pending st fr;
            let v = int_of_string ("0b" ^ Option.get (const_value c)) in
            let lastb = if fr.lsb then (v lsr (c.width - 1)) land 1 else v land 1 in
            let od = match fr.line.tx with Some p -> p.kind = Open_drain | None -> false in
            let ack = [ B.Ldi { rd = r; imm = v }; B.Out { p = fr.port; r; n = N c.width; f = { (flags fr) with keep = false }; msb = msb fr } ] in
            (* the DRV after the IN: no item is taken while the byte's result is held *)
            let drv = B.Drv { p = fr.port; level = (if lastb = 0 then 0 else if od then 2 else 1) } in
            (* st.c.rev is latest first: after, the DRV, the IN, the ACK, the rest *)
            st.c.rev <- after @ (C.Op drv :: C.Op inop :: List.rev_map (fun o -> C.Op o) ack) @ rest;
            List.iter (fun o -> st.attr <- (o, st.cat) :: st.attr) (drv :: ack);
            event_ev st Ev_out c.width;
            fr.rxn <- None;
            lx_ack_end := true
        | None ->
        (* /lx-data *)
        items st fr ~sending:true l;
        (* r4-tvfix (TV bug O): the bits we sent were TX items, which end
           the repeating RX item (tport: a queued item takes over from a
           rep word): the next read queues its own (can's ACK delimiter
           after the ACK) *)
        fr.rxn <- None)
      else (
        fr.oe <- false;
        (* release and read: OUT noe cap, then IN *)
        (* lx-data *)
        let only = List.for_all (function Reserved _ -> true | _ -> false) l in
        lx_rsv_only := only;
        Fun.protect ~finally:(fun () -> lx_rsv_only := false) (fun () ->
        (* /lx-data *)
        items st fr ~sending:false l));
      flush_pending st fr;
      fr.oe <- oe
  (* lx-data: an accumulator's state, from its var, in a register for the
     feed (a CRC's as the crc region has it: MSB first, at the top of its
     register or pair), back into its var after it *)
  | Feed { acc; over } ->
      flush_pending st fr;
      flush_skip st fr;
      let id = match acc.reg.e with Reg (_, _, id) -> id | _ -> unsupported "barrel: accumulator %s: not a var" acc.acc_name in
      let load_into k rd = match home st id k with Hreg h -> alu st MOV rd h (R 0) | Hpage off -> emit st (Ld { rd; off }) in
      (match acc.akind with
      | Crc_acc { width; poly; _ } ->
          let wide = width > 16 in
          let pi = poly_ix st width poly in
          let rd, hi = if wide then (let a, b = alloc_pair st in (a, Some b)) else (alloc st, None) in
          let sh = if fr.lsb then 0 else (if wide then 32 else 16) - width in
          load_into 0 rd;
          Option.iter (load_into 1) hi;
          (if sh > 0 then
             match hi with
             | None -> alu st SHL rd rd (I sh)
             | Some h ->
                 let t = alloc st in
                 alu st SHR t rd (I (16 - sh));
                 alu st SHL h h (I sh);
                 alu st OR h h (R t);
                 alu st SHL rd rd (I sh);
                 release st t);
          fr.crcs <- (rd, pi, wide) :: fr.crcs;
          items st fr ~sending over;
          fr.crcs <- List.filter (fun (r, _, _) -> r <> rd) fr.crcs;
          flush_pending st fr;
          (if sh > 0 then
             match hi with
             | None -> alu st SHR rd rd (I sh)
             | Some h ->
                 let t = alloc st in
                 alu st SHR rd rd (I sh);
                 alu st SHL t h (I (16 - sh));
                 alu st OR rd rd (R t);
                 alu st SHR h h (I sh);
                 release st t);
          store_word st id 0 (Wr (rd, false));
          Option.iter (fun h -> store_word st id 1 (Wr (h, false))) hi;
          release st rd;
          Option.iter (release st) hi
      | Sum_acc { width; unit; op; _ } ->
          if width > 16 then unsupported "barrel: sum accumulator %s: over 16 bits" acc.acc_name;
          let rd = alloc st in
          load_into 0 rd;
          fr.crcs <- (rd, sum_code ~width ~unit op, false) :: fr.crcs;
          items st fr ~sending over;
          fr.crcs <- List.filter (fun (r, _, _) -> r <> rd) fr.crcs;
          flush_pending st fr;
          store_word st id 0 (Wr (rd, false));
          release st rd);
      sflag_update st id
  (* the value (a CRC's x^(w-1) first: MSB-first words, high word first;
     a sum's as a field), sent (and fed to the accumulators the check is
     inside), or read, fed and compared: ok := equal, else_ after its last
     bit *)
  | Acc_check { acc; ok; else_ } ->
      flush_pending st fr;
      flush_skip st fr;
      let id = match acc.reg.e with Reg (_, _, id) -> id | _ -> unsupported "barrel: accumulator %s: not a var" acc.acc_name in
      let width, xor_out, crc = match acc.akind with Crc_acc { width; xor_out; _ } -> (width, xor_out, true) | Sum_acc { width; _ } -> (width, 0, false) in
      if (not crc) && width > 16 then unsupported "barrel: sum accumulator %s: over 16 bits" acc.acc_name;
      let ks = if width > 16 then [ 1; 0 ] else [ 0 ] in
      let wbits k = if width > 16 then if k = 1 then width - 16 else 16 else width in
      let xo k = (xor_out lsr (16 * k)) land 0xFFFF in
      let value k =
        let w = load_word st id k in
        let r = owned st w in
        release_w st w;
        if xo k <> 0 then alu st XOR r r (I (xo k));
        r
      in
      if sending then
        List.iter
          (fun k ->
            let r = value k and nb = wbits k in
            (* a CRC's MSB first: BREV on an LSB-first line *)
            if crc && fr.lsb then alux st BREV r r (R 0) (nb - 1);
            crc_feed st fr r nb;
            put_word st fr (Wr (r, false)) nb;
            release st r)
          ks
      else (
        let el = match else_ with Some steps -> Some (else_label st fr steps) | None -> None in
        List.iteri
          (fun j k ->
            let nb = wbits k in
            let g = get_word st fr nb in
            crc_feed st fr g nb;
            if crc && fr.lsb then alux st BREV g g (R 0) (nb - 1);
            let r = value k in
            alu st (if j = 0 then CMP else CMPC) 0 g (R r);
            release st r;
            release st g)
          (if crc || fr.lsb then ks else List.rev ks);
        (* the match into a register first: the ok store may set flags *)
        let t = alloc st in
        set_cc st t Z;
        (match ok with
        | Some { e = Reg (_, _, oid); _ } ->
            store_word st oid 0 (Wr (t, false));
            sflag_update st oid
        | _ -> ());
        (match el with Some l -> emit st (Bi { kind = Beq; ra = t; imm = 0; target = l }) | None -> ());
        release st t)
  (* /lx-data *)
  | (Monitored { over; _ } | Arbitration { over; _ }) when sending && fr.oe && (match fr.line.timing with Pulses _ -> true | _ -> false) ->
      (* software readback per bit: the checked pulse writer *)
      let handler = match n with Monitored { else_; _ } -> else_label st fr else_ | _ -> else_label st fr [ Fail 0 ] in
      (match n with Arbitration { won = { e = Reg (_, _, id); _ }; _ } -> store_word st id 0 (Wi 1) | _ -> ());
      let outer = fr.soft in
      (match (outer, fr.line.timing) with
      | Some s, Pulses { zero; one; read } when s.s_kind = Ev_drv ->
          let read = match read with Some r -> time_min r | None -> first_diff zero one in
          let pin = match fr.line.tx with Some p -> p | None -> Option.get fr.line.rx in
          fr.soft <- Some (!pulses_checked_ref st fr ~src:(List.hd s.s_regs) ~pin ~zero ~one ~check:(handler, read))
      | _ -> ());
      items st fr ~sending over;
      fr.soft <- outer
  | Monitored { over; else_ } ->
      flush_pending st fr;
      if sending && fr.oe then (
        let l = else_label st fr else_ in
        let e = st.ons in
        st.ons <- st.ons + 1;
        st.max_ons <- max st.max_ons st.ons;
        emit st (On { entry = min 3 e; src = B.src_port fr.port 2; target = l });
        let m = fr.mon in
        soft_switch st fr (fun () -> fr.mon <- true);
        items st fr ~sending over;
        flush_pending st fr;
        soft_switch st fr (fun () -> fr.mon <- m);
        drain_checked st fr;
        emit st (Off { mask = 1 lsl min 3 e });
        st.ons <- st.ons - 1)
      else items st fr ~sending over
  | Arbitration { won; over } ->
      flush_pending st fr;
      if sending && fr.oe then (
        (match won with { e = Reg (_, _, id); _ } -> store_word st id 0 (Wi 1) | _ -> ());
        let a = fr.arb in
        soft_switch st fr (fun () -> fr.arb <- true);
        (* the lost handler: the frame again as a receive, from the RX FIFO *)
        let l = label st in
        fr.lost <- Some l;
        let e = st.ons in
        st.ons <- st.ons + 1;
        st.max_ons <- max st.max_ons st.ons;
        emit st (On { entry = min 3 e; src = B.src_port fr.port 2; target = l });
        items st fr ~sending over;
        flush_pending st fr;
        soft_switch st fr (fun () -> fr.arb <- a);
        arb_split st fr l e over (* r4-B *);
        drain_checked st fr;
        emit st (Off { mask = 1 lsl min 3 e });
        st.ons <- st.ons - 1)
      else (
        (match won with { e = Reg (_, _, id); _ } -> store_word st id 0 (Wi 0) | _ -> ());
        items st fr ~sending over)
  | Branch (c, a, b) ->
      flush_pending st fr;
      flush_skip st fr;
      let l_else = label st and l_end = label st in
      (* r4-usbfs: a receive's arm that reads, the other reading nothing
         (usb's token after its PID): the arm's first RX item queued
         before the test, so it can follow the word in progress (the
         test's ops would make it late); the other arm leaves it running *)
      (if !hw_line_on && fr.recv && fr.soft = None && fr.chars = None && fr.hunted = 0 && lanes fr.line = 1 then
         let rec first (its : node list) =
           match its with
           | [] -> `None
           | (Crc { over; _ } | Monitored { over; _ }) :: rest -> (match first over with `None -> first rest | r -> r)
           | l when coalesce_run l <> None -> (match coalesce_run l with Some (_, n, _) -> `Read n | None -> `Other)
           | (Field { x = e; bits = None; into = None; _ } | Reserved e | Expect (e, _)) :: _ -> `Read (min 16 e.width)
           | (Assign _ | Push _ | Goto _ | Fail _) :: rest -> first rest
           | _ -> `Other
         in
         match (first a, first b, first !item_cont) with
         | `Read m, `None, (`None | `Read _) | `None, `Read m, (`None | `Read _) when (match first !item_cont with `Read m' -> m' = m | _ -> true) ->
             if fr.rxn <> Some m then rx_item st fr m
         | _ -> ());
      (* /r4-usbfs *)
      jump_false st c l_else;
      let pend = fr.pending in
      let r0 = fr.rxn and ra = ref None and h0 = fr.hunted in
      (* r4-ahead: an arm that ends the frame queues the hunt (ah_hook) *)
      let k0 = !ah_hooked and ka = ref false in
      let arm_end (x : node list) =
        (match !ah_hook with Some f when !item_cont = [] && (not !ah_hooked) && not (ah_jumps x) -> f () | _ -> ());
        !ah_hooked || ah_jumps x
      in
      fork st
        (fun () ->
          items st fr ~sending a;
          flush_pending st fr;
          flush_skip st fr;
          ka := arm_end a;
          ah_hooked := k0;
          ra := fr.rxn;
          if fr.hunted > 0 then unsupported "barrel: the hunt's word not read in a branch arm";
          emit st (Jmp { target = l_end }))
        (fun () ->
          place st l_else;
          fr.pending <- pend;
          fr.rxn <- r0;
          fr.hunted <- h0;
          items st fr ~sending b;
          flush_pending st fr;
          flush_skip st fr;
          ah_hooked := !ka && arm_end b;
          if fr.hunted > 0 then unsupported "barrel: the hunt's word not read in a branch arm");
      if !ra <> fr.rxn then fr.rxn <- None;
      place st l_end
  (* lx-alpha: a symbol sent on a pulses line (Barrel_model.lx_symbols):
     its segments inline (LDI, OUT seg each, as the bit subroutine's), one
     pulse-bit event of its length in shortest data symbols *)
  | Sym { syms = sym0 :: _ as syms; into; _ } when sending && fr.oe -> (
      flush_pending st fr;
      match (fr.soft, fr.line.timing) with
      | Some { s_kind = Ev_drv; s_regs = [ _; tr ]; _ }, Pulses { zero; one; _ } ->
          let u = match List.assoc_opt fr.port st.pconf with Some c -> tick_of_ext c.ext | None -> 1 in
          let segs sym =
            List.iter
              (fun (lv, t) ->
                let n = Rm.in_ticks u (time_min t) in
                if n > Rm.phase_max then issue st "a pulse segment over %d counts of its port's tick" Rm.phase_max;
                emit st (Ldi { rd = tr; imm = n land 0xFFF });
                emit st (Out { p = fr.port; r = tr; n = N 1; f = { B.no_flags with seg = true; tx = lv <> Released; keep = lv = High }; msb = false }))
              sym
          in
          let syms = match into with Some _ -> syms | None -> [ sym0 ] in
          (match (into, syms) with
          | Some v, _ :: _ :: _ ->
              (* syms ~into:v: a BNEI chain, v past the last: the last; the
                 arms' ops only (fork keeps the worst), one event after *)
              let x = eval st v in
              let r, own = reg_of st (List.hd x.ws) in
              let l_end = label st in
              let rec chain i = function
                | [ s ] -> segs s
                | s :: rest ->
                    let l_next = label st in
                    emit st (Bi { kind = Bne; ra = r; imm = i; target = l_next });
                    fork st
                      (fun () ->
                        segs s;
                        emit st (Jmp { target = l_end }))
                      (fun () ->
                        place st l_next;
                        chain (i + 1) rest)
                | [] -> ()
              in
              chain 0 syms;
              place st l_end;
              if own then release st r;
              release_ws st x.ws
          | _ -> segs sym0);
          let p = max 1 (min (sym_len zero) (sym_len one)) in
          event_ev st Ev_drv (List.fold_left (fun m s -> min m (max 1 (sym_len s / p))) max_int syms)
      | _ -> unsupported "barrel: a sym outside a pulses send (monitored or arbitration: not lowered)")
  | Sym _ -> unsupported "barrel: a sym read (only sent syms are lowered)"
  (* /lx-alpha *)
  (* lx-clock: park on a period line (a send): per bit a driven segment at
     its level to the read point (a), then a released one to the bit's end
     (b), from the port's configured a / b. The released one is queued as
     the driven one starts (the OUT replays until then) and the next item
     as it starts: in time at any slot count when a and b are 16 cycles or
     more (a slot's 8-cycle gap, the pipeline, the 2 before due) *)
  | Park c -> (
      let why m = unsupported "barrel: park %s (not lowered; docs/studies/lang-ext-clock.md)" m in
      (match fr.line.timing with
      | Period { resync = None; _ } -> ()
      | Clocked _ -> why "on our clock: a segment does not clock (clock-out holds the clock at its idle level in segments); hardware: a segment item that clocks, or a release at E_read"
      | Clocked_by _ -> why "on their clock: the release at the sample edge needs an item that starts at E_read (hardware: a release-at-E_read item flag)"
      | _ -> why "on this line (period lines only)");
      if not (sending && fr.oe) then why "in a receive or a by_receiver part";
      let rt = match fr.line.timing with Period { bit = Cycles_of _; _ } | Period { sample = Some (Cycles_of _); _ } -> true | _ -> false in
      if rt || fr.line.coding <> Nrz || lanes fr.line > 1 || fr.soft <> None || fr.chars <> None || fr.crcs <> [] || fr.pars <> [] || fr.mon || fr.arb || fr.keep || !de_cur <> None then
        why "with a run-time bit, a line code, lanes, stuffing, chars, a CRC, readback, arbitration or ~de";
      match List.assoc_opt fr.port st.pconf with
      | Some pc ->
          let u = tick_of_ext pc.ext in
          if pc.pa * u < 16 || pc.pb * u < 16 then why (Printf.sprintf "on a line whose read point (%d) or rest of the bit (%d) is under 16 cycles (the release segment must be queued inside the driven part at one slot)" (pc.pa * u) (pc.pb * u));
          flush_pending st fr;
          flush_skip st fr;
          flush_pack st;
          let ra = alloc st and rb = alloc st in
          emit st (Ldi { rd = ra; imm = pc.pa });
          emit st (Ldi { rd = rb; imm = pc.pb });
          List.iter
            (fun b ->
              emit st (Out { p = fr.port; r = ra; n = N 1; f = { B.no_flags with seg = true; tx = true; keep = b }; msb = false });
              emit st (Out { p = fr.port; r = rb; n = N 1; f = { B.no_flags with seg = true }; msb = false });
              (* the pair one bit (Barrel_time: due at the bit's start) *)
              event_ev st Ev_out 1;
              fr.last_out <- true)
            (const_bits fr c);
          release st ra;
          release st rb
      | None -> unsupported "barrel: internal: park: the port's configuration")
  (* /lx-clock *)
  | _ -> unsupported "barrel: a step inside a frame"

and flush_soft_partial_if st fr = if fr.soft <> None then flush_soft_partial st fr

and stream st fr ~sending (s : node) =
  match s with
  (* r4-skip: a receive's counted stream right after bits it drops (a
     reserved prefix, fb_rx's 1-bit keep word): the prefix and the first
     word are one item (k + w bits), the stream's repeating item queued
     behind it at once (tport takes no item behind a 1-bit keep word, and
     the count's test between left too little time after its IN); the
     prefix dropped from the word. No words: the prefix alone. *)
  | Stream { ch; words = Some wx; until = None; count = None; into; else_ = None; keep = false }
    when (not sending) && fr.recv && fr.pend_skip > 0 && fr.pend_skip + ch.chan_width <= 16 && !use_fused && fr.crcs = [] && fr.pars = []
         && fr.soft = None && fr.chars = None && fr.nrzi = None && lanes fr.line = 1 && (not fr.keep) && fr.preclk = 0 && fr.cport = None
         && fr.hunted = 0 && (not fr.bitwise)
         && not (Protodsl.Barrel_model.pairable st.unpaired ch into && fr.lsb) ->
      flush_pending st fr;
      let k = fr.pend_skip in
      fr.pend_skip <- 0;
      let w = ch.chan_width in
      let dst = match into with Some c -> chan_ix st c | None -> chan_ix st ch in
      let c =
        match const_value wx with
        | Some b ->
            let r = alloc st in
            emit st (Ldi { rd = r; imm = int_of_string ("0b" ^ b) });
            r
        | None ->
            let v = eval st wx in
            let r = owned st (List.hd v.ws) in
            release_ws st (List.tl v.ws);
            r
      in
      let zp = label st and dn = label st in
      emit st (Bi { kind = Beq; ra = c; imm = 0; target = zp });
      fork st
        (fun () ->
          rx_item st fr (k + w);
          rx_item st fr w;
          let r = alloc st in
          emit st (In { r; p = fr.port; n = N (k + w); al = al fr });
          event_ev st Ev_in (k + w);
          if fr.lsb then alu st SHR r r (I k) else alu st AND r r (I (mask w));
          emit st (Push { ch = dst; rd = r; pair = false });
          release st r;
          alu st SUB c c (I 1);
          emit st (Bi { kind = Beq; ra = c; imm = 0; target = dn });
          let lp = label st in
          place st lp;
          loop_trace st None (fun () ->
              emit st (Inc { ch = dst; p = fr.port; n = w; al = al fr });
              event_ev st Ev_in w;
              dec_branch st c lp);
          emit st (Jmp { target = dn }))
        (fun () ->
          place st zp;
          fr.pend_skip <- k;
          flush_skip st fr);
      place st dn;
      (* the paths leave items of two sizes *)
      fr.rxn <- None;
      release st c
  (* /r4-skip *)
  | Stream { ch; words; until; count; into; else_; keep = _ (* lx-data: stream ~keep *) } ->
      flush_pending st fr;
      flush_skip st fr;
      let ci = chan_ix st ch in
      let w = ch.chan_width in
      (* two bytes a channel word, low first: the line's first byte low, so
         not MSB first (a 16-bit msb item would send the high byte first) *)
      (* only on a packed channel: every stream over it a known even count
         (Barrel_model.unpaired_channels; a pair pass of a one-word stream
         would take two host words and send 16 bits) *)
      (* r4-tvfix (TV bug K): a [~count] var under 16 bits saturates at
         its top, and the words past it are read but not pushed (proto.mli
         stream); not paired then (the count is of words) *)
      let sat_top = match count with Some x when x.width < 16 -> Some ((1 lsl x.width) - 1) | _ -> None in
      let pair = Protodsl.Barrel_model.pairable st.unpaired ch into && fr.soft = None && fr.chars = None && (fr.lsb || lanes fr.line > 1) && sat_top = None in
      let el = match else_ with Some steps -> Some (else_label st fr steps) | None -> None in
      let iters, cnt =
        match words with
        | None when until = None -> (Some 1, None)
        | Some x when is_const x -> (Some (int_of_string ("0b" ^ Option.get (const_value x))), None)
        | Some x ->
            let v = eval st x in
            (None, Some (owned st (List.hd v.ws)))
        | None -> (None, None)
      in
      let counter = match count with Some _ -> Some (let r = alloc st in emit st (Ldi { rd = r; imm = 0 }); r) | None -> None in
      (* to [full] when the count is at its top (saturated) *)
      let if_full full =
        match (sat_top, counter) with
        | Some top, Some c when top <= 255 -> emit st (Bi { kind = Beq; ra = c; imm = top; target = full })
        | Some top, Some c ->
            let t = alloc st in
            emit st (Ldi { rd = t; imm = top });
            alu st CMP 0 c (R t);
            release st t;
            emit st (B { cc = Z; target = full })
        | _ -> ()
      in
      let usrc = match until with Some u -> event st u | None -> B.src_none in
      let unit_bits = if pair then 2 * w else w in
      let iters = match iters with Some n when pair -> Some (n / 2) | i -> i in
      let dn = label st in
      let one_pass () =
        let plain_words = !use_fused && fr.crcs = [] && fr.pars = [] && fr.soft = None && fr.chars = None && fr.nrzi = None && el = None && unit_bits <= 16 && lanes fr.line = 1 && not fr.line.inverted (* lx-alpha *) in
        (* r3-f (TV bug C): no OUTC for a send. OUTC blocks until its
           word is there, where the DSL's underrun (no [~else_]) sends a
           word of 0s; POP? (nowait: 0s when empty) and OUT do *)
        let outc = false in
        (* /r3-f *)
        if sending && fr.oe && plain_words && outc then (
          (* OUTC: the channel's word straight to the port *)
          flush_pending st fr;
          emit st (Outc { p = fr.port; ch = ci; n = unit_bits; f = flags fr; msb = msb fr });
          clock_item st fr (N unit_bits);
          event_ev st Ev_out unit_bits;
          fr.last_out <- true)
        else if (not (sending && fr.oe)) && plain_words && (not fr.keep) && fr.recv && fr.preclk = 0 && not fr.bitwise (* r4-skip; r4-fuzz2: any clock (dali's monitor) *) then (
          let dst = match into with Some c -> chan_ix st c | None -> ci in
          if until <> None then emit st (Wait { src0 = B.src_port fr.port 1; src1 = usrc; target = dn });
          (* INC: the port's word straight to the channel *)
          drain_flush st;
          rx_item st fr unit_bits;
          (* r3-b1: our clock's word (as port_in) *)
          clock_item st fr (N unit_bits);
          (* /r3-b1 *)
          let full, next = if sat_top <> None then (label st, label st) else (0, 0) in
          if_full full;
          emit st (Inc { ch = dst; p = fr.port; n = unit_bits; al = al fr });
          event_ev st Ev_in unit_bits;
          (match counter with Some c -> alu st ADD c c (I (if pair then 2 else 1)) | None -> ());
          if sat_top <> None then (
            emit st (Jmp { target = next });
            (* saturated: the word read, not pushed *)
            place st full;
            let t = alloc st in
            emit st (In { r = t; p = fr.port; n = N unit_bits; al = al fr });
            event_ev st Ev_in unit_bits;
            release st t;
            place st next))
        else if sending && fr.oe then (
          let r = alloc st in
          emit st (Pop { rd = r; ch = ci; pair; nowait = true });
          (match el with Some l -> emit st (B { cc = P; target = l }) | None -> ());
          (* a word over 16 bits: its entries (low first), sent in line
             order, each its own width *)
          (* r3-f (TV bug D): the rest of a word over 16 bits only if its
             first entry was there (one test: the first POP?'s P), else
             0s: a word the host completes between two POP?s of an
             underrun would put the stream out of step by an entry. With
             [~else_] the P branch above has left already. *)
          let extra = List.init (if unit_bits > 16 then chunks w - 1 else 0) (fun _ -> alloc st) in
          (if extra <> [] then (
             let skip = label st in
             if el = None then (
               List.iter (fun q -> emit st (Ldi { rd = q; imm = 0 })) extra;
               emit st (B { cc = P; target = skip }));
             List.iter (fun q -> emit st (Pop { rd = q; ch = ci; pair = false; nowait = true })) extra;
             place st skip));
          let rs = r :: extra in
          (* /r3-f *)
          crc_value_feed st fr { ws = List.map (fun q -> Wr (q, false)) rs; width = unit_bits };
          let parts = List.mapi (fun k q -> (q, min 16 (unit_bits - (16 * k)))) rs in
          List.iter (fun (q, n) -> put_word st fr (Wr (q, false)) n) (if fr.lsb then parts else List.rev parts);
          List.iter (release st) rs)
        else
          let dst = match into with Some c -> chan_ix st c | None -> ci in
          (* ~until: a word, or the condition (then out; the word in progress is dropped) *)
          if until <> None && fr.recv then emit st (Wait { src0 = B.src_port fr.port 1; src1 = usrc; target = dn });
          (* a word over 16 bits: its entries read in line order, pushed low first *)
          let ks = List.init (if unit_bits > 16 then chunks w else 1) Fun.id in
          let width k = min 16 (unit_bits - (16 * k)) in
          let got = List.map (fun k -> (k, get_word st fr (width k))) (if fr.lsb then ks else List.rev ks) in
          if until <> None && not fr.recv then emit st (B { cc = P; target = dn });
          List.iter (fun (k, r) -> crc_feed st fr r (width k)) got;
          let full = if sat_top <> None then label st else 0 in
          if_full full;
          List.iter (fun k -> emit st (Push { ch = dst; rd = List.assoc k got; pair })) ks;
          (match el with Some l -> emit st (B { cc = P; target = l }) | None -> ());
          (match counter with Some c -> alu st ADD c c (I (if pair then 2 else 1)) | None -> ());
          if sat_top <> None then place st full;
          List.iter (fun (_, r) -> release st r) got
      in
      (* r4-usbfs: the port's lend ends the stream (x9 end: the read
         that sees the ~until's net high deposits the partial word, flag
         lost; IN's P). A word whose result was still held then (flag
         over: the partial dropped) is the stream's last: taken after the
         loop. A stuff error (mis) goes to the stuffed region's ~else_. *)
      let lend = fr.recv && (not pair) && unit_bits <= 16 && fr.soft = None && fr.chars = None && (match (!hw_lend, until) with Some (p, u), Some u' -> p = fr.port && u == u' | _ -> false) in
      if lend then (
        hw_lend_done := true;
        let dst = match into with Some c -> chan_ix st c | None -> ci in
        let take r =
          crc_feed st fr r unit_bits;
          emit st (Push { ch = dst; rd = r; pair = false });
          (match el with Some l -> emit st (B { cc = P; target = l }) | None -> ());
          match counter with Some c -> alu st ADD c c (I 1) | None -> ()
        in
        rx_item st fr unit_bits;
        let lp = label st and ex = label st and skip = label st in
        let held = ref (-1) in
        place st lp;
        loop_trace st None (fun () ->
            let r = get_word st fr unit_bits in
            held := r;
            emit st (B { cc = P; target = ex });
            take r;
            emit st (Jmp { target = lp }));
        place st ex;
        with_cat st "line end (lend)" (fun () ->
            let r = !held in
            let t = alloc st and t2 = alloc st in
            emit st (Pstat { r = t; p = fr.port });
            latch_save st fr.port t;
            (match !hw_stuff_else with
            | Some l ->
                alu st SHR t2 t (I 3);
                emit st (B { cc = C; target = l })
            | None -> ());
            (* C := bit 1 (over): the held word is data *)
            alu st SHR t2 t (I 2);
            emit st (B { cc = NC; target = skip });
            release st t2;
            release st t;
            take r;
            place st skip;
            release st r))
      else
      (* /r4-usbfs *)
      (match (iters, cnt) with
      | Some 1, None -> one_pass ()
      | Some n, None when n <= 2 -> for _ = 1 to n do one_pass () done
      | _ ->
          let lp = label st in
          let c =
            match cnt with
            | Some c -> Some c
            | None -> (
                match iters with
                | Some n ->
                    let r = alloc st in
                    emit st (Ldi { rd = r; imm = n });
                    Some r
                | None -> None)
          in
          (match c with Some c -> emit st (Bi { kind = Beq; ra = c; imm = 0; target = dn }) | None -> ());
          (* a receive's RX item before the loop (each pass reads the same
             size); r4-skip: not after a software hunt on our clock
             without clock-out (bitwise: the hunt's 1-bit item reads on, a
             bit a read: sd's block after its start bit; the 1-bit word
             waits for our clock in its last bit, so no item can follow
             it), where each pass leaves the next bit's clock queued, as it
             found it *)
          let rf = !reads_follow in
          if fr.bitwise && fr.cport <> None then (
            if not rf then unsupported "barrel: a stream read bit by bit (after a software hunt) that ends its frame, on our clock without clock-out";
            reads_follow := true);
          (* r4-fuzz2 (dali_long): after a software hunt on any line, not
             only ours: an item of another size behind the hunt's
             repeating 1-bit word never went in (the port overran); the
             stream reads on bit by bit (port_in's bitwise) *)
          if fr.recv && not fr.bitwise then
            rx_item st fr
              (match (fr.soft, fr.chars) with
              | Some _, _ -> 1
              | None, Some (parity, stop, _, _) -> 1 + 8 + (if parity <> None then 1 else 0) + stop
              | None, None -> min 16 unit_bits);
          place st lp;
          !on_loop st lp s (c <> None);
          loop_trace st iters (fun () ->
              one_pass ();
              (match c with
              | Some c -> dec_branch st c lp
              | None ->
                  (* until: out above (the WAIT) *)
                  emit st (Jmp { target = lp }));
              ());
          (match c with Some c -> release st c | None -> ());
          reads_follow := rf);
      place st dn;
      (match (count, counter) with
      | Some { e = Reg (_, _, id); _ }, Some r ->
          store_word st id 0 (Wr (r, true));
          release st r
      | _ -> ())
  | _ -> assert false

(* ---------------- Pulses (software timed) ---------------- *)

let edge_to (p : pin) lvl = { e = (if lvl = Low then Falls p else Rises p); width = 1 }

(* a port's tick (cycles a count, its configuration here) *)
let port_tick st pn = match List.assoc_opt pn st.pconf with Some c -> tick_of_ext c.ext | None -> 1

(* TX: per bit, the symbol's drives at T, T advancing *)
let soft_pulses_tx ?src ?(check = None) st _fr ~(pin : pin) ~zero ~one =
  let key = Printf.sprintf "ptx %s %s" pin.pin_name (String.concat "," (List.map (fun (l, t) -> Printf.sprintf "%d:%d" (level_code l) (time_min t)) (zero @ one))) in
  let src = match src with Some r -> r | None -> alloc ~low:true st in
  let tr = alloc ~low:true st in
  let pn = pin_no st pin in
  let u = port_tick st pn in
  let key = key ^ string_of_int src ^ string_of_int tr ^ (match check with Some (l, _) -> Printf.sprintf " check%d" l | None -> "") ^ Printf.sprintf " u%d" u in
  (* readback (monitored, arbitration): the pin's level after the symbol is
     queued, compared with the bit sent (not at a defined time: open item) *)
  let readback bit : B.op list =
    match check with
    | Some (l, _) -> [ Rdp { rd = tr; p = pn }; Alu { f = CMP; rd = 0; ra = tr; b = I bit; aux = 0 }; B { cc = NZ; target = l } ]
    | None -> []
  in
  (* a segment item per segment: LDI its length, OUT seg (level, driven) *)
  let seg (lv, t) : B.op list =
    let n = Rm.in_ticks u (time_min t) in
    if n > Rm.phase_max then issue st "a pulse segment over %d counts of its port's tick" Rm.phase_max;
    [ Ldi { rd = tr; imm = n land 0xFFF }; Out { p = pn; r = tr; n = N 1; f = { B.no_flags with seg = true; tx = lv <> Released; keep = lv = High }; msb = false } ]
  in
  (* the bit sent is the symbol's (src is the word after its SHR) *)
  let sym bit l = List.concat_map seg l @ readback bit in
  match List.find_opt (fun s -> s.s_key = key) st.softs with
  | Some s -> s
  | None ->
      let l = label st in
      let gen () =
        in_sub st @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        let save = st.acc and cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st and z = label st and nx = label st in
        place st top;
        alu st SHR src src (I 1);
        emit st (B { cc = NC; target = z });
        List.iter (emit st) (sym 1 one);
        emit st (Jmp { target = nx });
        place st z;
        List.iter (emit st) (sym 0 zero);
        place st nx;
        emit st (Bi { kind = Bne; ra = src; imm = 1; target = top });
        emit st Ret;
        st.acc <- save;
        st.cur <- cur
      in
      st.pending_subs <- st.pending_subs @ [ gen ];
      let worst = if List.length zero >= List.length one then zero else one in
      let bit : B.op list =
        ((B.Alu { f = SHR; rd = src; ra = src; b = I 1; aux = 0 } :: B.B { cc = NC; target = 0 } :: sym 0 worst) @ [ Jmp { target = 0 }; Bi { kind = Bne; ra = src; imm = 1; target = 0 } ])
      in
      let s = { s_key = key; s_label = l; s_regs = [ src; tr ]; s_bit = bit; s_flush = []; s_cnt = None; s_kind = Ev_drv } in
      st.softs <- s :: st.softs;
      s

(* r3-a: the TX subroutine [s]'s variant for a send's last word: the
   last bit's last segment has last (no underrun after it), so the send
   needs no held level (a DRV, which would take the port's item ahead
   from the next send's first item). The same ops a bit: the test for
   the last bit (BEQI) in place of the loop's (BNEI). *)
let use_last_seg = ref (flag "JS_BARREL_LAST_SEG" true)

let soft_pulses_tx_last st (s : soft) ~(pin : pin) ~zero ~one =
  let key = s.s_key ^ " last" in
  let src, tr = match s.s_regs with [ a; b ] -> (a, b) | _ -> assert false in
  let pn = pin_no st pin in
  let u = port_tick st pn in
  let seg ?(last = false) (lv, t) : B.op list =
    [ Ldi { rd = tr; imm = Rm.in_ticks u (time_min t) land 0xFFF };
      Out { p = pn; r = tr; n = N 1; f = { B.no_flags with seg = true; tx = lv <> Released; keep = lv = High; last }; msb = false } ]
  in
  let split l = match List.rev l with x :: r -> (List.concat_map seg (List.rev r), x) | [] -> assert false in
  match List.find_opt (fun s' -> s'.s_key = key) st.softs with
  | Some s' -> s'
  | None ->
      let l = label st in
      let gen () =
        in_sub st @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        let save = st.acc and cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st and z = label st in
        place st top;
        alu st SHR src src (I 1);
        emit st (B { cc = NC; target = z });
        let sym l =
          let before, final = split l in
          let fin = label st in
          List.iter (emit st) before;
          emit st (Bi { kind = Beq; ra = src; imm = 1; target = fin });
          List.iter (emit st) (seg final);
          emit st (Jmp { target = top });
          place st fin;
          List.iter (emit st) (seg ~last:true final);
          emit st Ret
        in
        sym one;
        place st z;
        sym zero;
        st.acc <- save;
        st.cur <- cur
      in
      st.pending_subs <- st.pending_subs @ [ gen ];
      let worst = if List.length zero >= List.length one then zero else one in
      let before, final = split worst in
      let bit : B.op list =
        (B.Alu { f = SHR; rd = src; ra = src; b = I 1; aux = 0 } :: B.B { cc = NC; target = 0 } :: before)
        @ [ B.Bi { kind = Beq; ra = src; imm = 1; target = 0 } ] @ seg final @ [ B.Jmp { target = 0 } ]
      in
      let s' = { s with s_key = key; s_label = l; s_bit = bit } in
      st.softs <- s' :: st.softs;
      s'

(* the send's last CALL of [s] (only plain ops after it): to [s]'s
   last-word variant; its bits' events take the variant's ops. false: none
   such (a held level then) *)
let pulse_last_call st (s : soft) ~pin ~zero ~one =
  let last_lv l = match List.rev l with (lv, _) :: _ -> Some lv | [] -> None in
  let targets = lazy (List.filter_map (function C.Op o -> C.target o | C.Lab _ -> None) st.c.rev) in
  let rec find = function
    | C.Op (Call { target }) :: _ when target = s.s_label -> true
    | C.Op o :: rest when plain o -> find rest
    (* labels nothing jumps to *)
    | C.Lab l :: rest when not (List.mem l (Lazy.force targets)) -> find rest
    | _ -> false
  in
  let idle_ok = last_lv zero = last_lv one in
  match st.cur with
  | Some x when idle_ok && find st.c.rev -> (
      (* the trace: the call's loop of bits (its events), newest first *)
      match x.x_trace with
      | Loop { body = [ Ev e ]; iters } :: rest ->
          let v = soft_pulses_tx_last st s ~pin ~zero ~one in
          let call = B.Call { target = v.s_label } in
          let rec redirect = function
            | C.Op (Call { target }) :: r when target = s.s_label -> C.Op call :: r
            | i :: r -> i :: redirect r
            | [] -> []
          in
          st.c.rev <- redirect st.c.rev;
          st.attr <- (call, st.cat) :: st.attr;
          st.timed_ops <- call :: st.timed_ops;
          x.x_trace <- Loop { body = [ Ev { e with pre = v.s_bit } ]; iters } :: rest;
          true
      | _ -> false)
  | _ -> false
(* /r3-a *)

(* r3-b2: the cycles from an answer symbol's end (its port idle) to the next
   symbol's first OUT, at 1 slot (8 cycles an op): PCFG, BNEI, SHR, BNC,
   LDI, WAIT, and one for the edge's synchronisation *)
let answer_wake = 7 * 8

(* /r3-b2 *)

(* r3-b2: our answer in a pulse receive (by_receiver on the receiving
   side, proto.mli: "the receiver [sends] its own symbol from the start it
   sees"; 1-Wire's read slots): per bit, the symbol's segments as a send's
   (src: data LSB first | sentinel), the first written once the start is
   seen (WAIT pin low); then a wait until the port is idle (PCFG to no
   register), so the next bit's wait sees the other side's next start, not
   our own low *)
let soft_pulses_answer st ~(pin : pin) ~zero ~one =
  let src = alloc ~low:true st in
  let tr = alloc ~low:true st in
  let pn = pin_no st pin in
  let u = port_tick st pn in
  let key =
    Printf.sprintf "pans %s %s %d %d u%d" pin.pin_name (String.concat "," (List.map (fun (l, t) -> Printf.sprintf "%d:%d" (level_code l) (time_min t)) (zero @ one))) src tr u
  in
  let seg (lv, t) : B.op list =
    let n = Rm.in_ticks u (time_min t) in
    if n > Rm.phase_max then issue st "a pulse segment over %d counts of its port's tick" Rm.phase_max;
    [ Ldi { rd = tr; imm = n land 0xFFF }; Out { p = pn; r = tr; n = N 1; f = { B.no_flags with seg = true; tx = lv <> Released; keep = lv = High }; msb = false } ]
  in
  (* the symbol's last segment is marked last: the port goes idle after it
     (no underrun), and the wait for idle below ends there *)
  let last_seg (ops : B.op list) = match List.rev ops with B.Out o :: r -> List.rev (B.Out { o with f = { o.f with last = true } } :: r) | _ -> ops in
  (* the symbol's released tail only keeps the next bit's wait off this
     one's low; the interpreter's next start is the first one a symbol
     (min) after the start seen, and ours comes [answer_wake] later: the
     tail ends that much early, so the next wait is in place before the
     other side's next start (else each bit starts later, cumulatively) *)
  let shorten l =
    match List.rev l with
    | (Released, t) :: r -> List.rev ((Released, Cycles (max 8 (time_min t - answer_wake))) :: r)
    | _ -> l
  in
  let sym l = match last_seg (List.concat_map seg (shorten l)) with ld :: rest -> ld :: B.Wait { src0 = B.src_pin_low pn; src1 = B.src_none; target = 0 } :: rest | [] -> [] in
  let idle : B.op = Pcfg { p = pn; reg = 3; sub = Pm.x_wait; b = R 0 } in
  match List.find_opt (fun s -> s.s_key = key) st.softs with
  | Some s -> s
  | None ->
      let l = label st in
      let gen () =
        in_sub st @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        let save = st.acc and cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st and z = label st and nx = label st in
        place st top;
        alu st SHR src src (I 1);
        emit st (B { cc = NC; target = z });
        List.iter (emit st) (sym one);
        emit st (Jmp { target = nx });
        place st z;
        List.iter (emit st) (sym zero);
        place st nx;
        emit st idle;
        emit st (Bi { kind = Bne; ra = src; imm = 1; target = top });
        emit st Ret;
        st.acc <- save;
        st.cur <- cur
      in
      st.pending_subs <- st.pending_subs @ [ gen ];
      let worst = if List.length zero >= List.length one then zero else one in
      let bit : B.op list =
        ((B.Alu { f = SHR; rd = src; ra = src; b = I 1; aux = 0 } :: B.B { cc = NC; target = 0 } :: sym worst) @ [ Jmp { target = 0 }; idle; Bi { kind = Bne; ra = src; imm = 1; target = 0 } ])
      in
      let s = { s_key = key; s_label = l; s_regs = [ src; tr ]; s_bit = bit; s_flush = []; s_cnt = None; s_kind = Ev_drv } in
      st.softs <- s :: st.softs;
      s
(* /r3-b2 *)

(* RX: per bit, wait for the symbol's start, sample at start + read *)
let soft_pulses_rx st fr ~(pin : pin) ~zero ~one ~read ~answer =
  let first = match zero with (lv, _) :: _ -> lv | [] -> Low in
  let w = if first = Low then 0 else 1 in
  let pn = pin_no st pin in
  let b = alloc ~low:true st in
  let dacc = alloc ~low:true st in
  let u = port_tick st pn in
  let key = Printf.sprintf "prx %s %d %d %d %b u%d" pin.pin_name w read b answer u ^ string_of_int dacc in
  match List.find_opt (fun s -> s.s_key = key) st.softs with
  | Some s -> s
  | None ->
      let l = label st in
      (* the answer (by_receiver on the receiving side): our symbol from the start we see *)
      ignore w;
      let body : B.op list =
        if answer then
          (* the symbol's start seen (the pin low): hold it low to the read, release *)
          [ Wait { src0 = B.src_pin_low pn; src1 = B.src_none; target = 0 }; Ldi { rd = b; imm = Rm.in_ticks u (max 1 read) land 0xFFF };
            Out { p = pn; r = b; n = N 1; f = { B.no_flags with seg = true; tx = true }; msb = false }; Drv { p = pn; level = 2 };
            Alu { f = ADD; rd = dacc; ra = dacc; b = R dacc; aux = 0 } ]
        else
          (* a 1-bit RX word per symbol, started on its first edge (mode es), read a = read later *)
          [ In { r = b; p = pn; n = N 1; al = Lsb }; Alu { f = ADD; rd = dacc; ra = dacc; b = R dacc; aux = 0 }; Alu { f = OR; rd = dacc; ra = dacc; b = R b; aux = 0 } ]
      in
      let gen () =
        in_sub st @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        let save = st.acc and cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st in
        place st top;
        List.iter (emit st) body;
        emit st (B { cc = NC; target = top });
        emit st Ret;
        st.acc <- save;
        st.cur <- cur
      in
      st.pending_subs <- st.pending_subs @ [ gen ];
      ignore fr;
      ignore one;
      let s = { s_key = key; s_label = l; s_regs = [ b; dacc; b ]; s_bit = body @ [ B { cc = NC; target = 0 } ]; s_flush = []; s_cnt = None; s_kind = (if answer then Ev_drv else Ev_in) } in
      st.softs <- s :: st.softs;
      s

(* TX side of a by_receiver pulse: drive the 1's first level, sample at read *)
let soft_pulses_read st ~(pin : pin) ~one ~read =
  let pn = pin_no st pin in
  let b = alloc ~low:true st in
  let dacc = alloc ~low:true st in
  let u = port_tick st pn in
  let key = Printf.sprintf "prd %s %d %d %d u%d" pin.pin_name read b dacc u in
  match List.find_opt (fun s -> s.s_key = key) st.softs with
  | Some s -> s
  | None ->
      let l = label st in
      let len = sym_len one in
      let lv0, t0 = match one with x :: _ -> x | [] -> (Low, Cycles 1) in
      ignore len;
      (* the start segment, then a 1-bit RX word (the port's a = read - t0, b = len - read) *)
      let body : B.op list =
        [ Ldi { rd = b; imm = Rm.in_ticks u (time_min t0) land 0xFFF };
          Out { p = pn; r = b; n = N 1; f = { B.no_flags with seg = true; tx = lv0 <> Released; keep = lv0 = High }; msb = false };
          Out { p = pn; r = 0; n = N 1; f = B.rx_flags; msb = false }; In { r = b; p = pn; n = N 1; al = Lsb };
          Alu { f = ADD; rd = dacc; ra = dacc; b = R dacc; aux = 0 }; Alu { f = OR; rd = dacc; ra = dacc; b = R b; aux = 0 } ]
      in
      let gen () =
        in_sub st @@ fun () ->
        with_cat st "bit subroutines (stuffing, NRZI, pulses)" @@ fun () ->
        let save = st.acc and cur = st.cur in
        st.cur <- None;
        place st l;
        let top = label st in
        place st top;
        List.iter (emit st) body;
        emit st (B { cc = NC; target = top });
        emit st Ret;
        st.acc <- save;
        st.cur <- cur
      in
      st.pending_subs <- st.pending_subs @ [ gen ];
      let s = { s_key = key; s_label = l; s_regs = [ b; dacc; b ]; s_bit = body @ [ B { cc = NC; target = 0 } ]; s_flush = []; s_cnt = None; s_kind = Ev_drv } in
      st.softs <- s :: st.softs;
      s

(* ---------------- Transfers ---------------- *)

let line_mode (l : line) =
  match l.timing with
  | Period { bit; sample; _ } ->
      let p = time_min bit in
      (Tperiod, p, match sample with Some s -> time_min s | None -> Ir.read_point l.coding p)
  | Clocked { t_low; t_high; _ } -> (Tours, time_min t_low + time_min t_high, time_min t_low)
  | Clocked_by { min_period; _ } -> (Ttheirs, time_min min_period, time_min min_period / 2)
  | Pulses { zero; one; read } ->
      (Tsoft, min (sym_len zero) (sym_len one), match read with Some r -> time_min r | None -> first_diff zero one)
  | Symbols _ -> lx_refuse "Timing.pulses symbols"

(* the chip's port classes (bchip.ml): co on driving classes; the table and hs on uio and lead *)
let port_feat p = Js_asic.Bchip.pin_feat p (* p: the pin (with the pin mux, any port's features: Barrel_image allocates) *)

(* ---- F2 line ---- *)
(* The pins that may use the port's line features (tport.ml section 9):
   None every pin. With the pin mux only some ports have them (port 1 in
   the mux packages), so a program with more line-coded lines than those
   ports gives them to its first ones (Barrel.compile_program,
   [line_candidates]); the others keep the software path, and the image
   builder can place every pin. *)
let line_pins : int list option ref = ref None

let lfeat p =
  let f = port_feat p in
  if (match !line_pins with None -> true | Some l -> List.mem p l) then f else { f with stuff = false; nrzi = false; lend = false; pair = false; ahead = false }

(* the ports that have a line feature *)
let line_ports () =
  List.length
    (List.filter (fun k -> let f = Js_asic.Bchip.port_feat k in f.stuff || f.nrzi || f.lend || f.pair) (List.init Js_asic.Bchip.ports Fun.id))
(* ---- end F2 ---- *)

(* r4-h3e2: a line whose receives may run on its tx port (transfer's
   rx_tx): our clock by clock-out from the tx pin's port, the rx pin's port
   without clock-out; its sends read rx through a net (rnet) too, so both
   have one configuration *)
let use_rx_tx = ref (flag "JS_BARREL_RX_TX" true)

let rx_via_tx st (l : line) =
  !use_rx_tx && !clock_out
  &&
  match (l.tx, l.rx, l.timing) with
  | Some t, Some r, Clocked _ when t.pin_id <> r.pin_id && lanes l = 1 -> (
      match (Hashtbl.find_opt st.pins t.pin_id, Hashtbl.find_opt st.pins r.pin_id) with
      | Some tp, Some rp when tp >= 0 && rp >= 0 -> (port_feat tp).co && not (port_feat rp).co
      | _ -> false)
  | _ -> false
(* /r4-h3e2 *)

let rec first_item = function
  | (Crc { over; _ } | Stuffed { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: _ -> first_item over
  | x :: _ -> Some x
  | [] -> None

(* ---- port configuration ---- *)

(* bits a send reads back (keep items) *)
let rec reads_back (l : node list) =
  List.exists
    (function
      (* a monitored region compares with the rx pin's level (rnet when
         the rx pin is not the tx pin), as arbitration does *)
      | Field { into = Some _; _ } | By_receiver _ | Arbitration _ | Monitored _ -> true
      | Stream { into = Some _; _ } -> true
      | Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } -> reads_back over
      | Branch (_, a, b) -> reads_back a || reads_back b
      | _ -> false)
    l

let idle_mode (l : line) ~drives = if not drives then 0 else match wire_idle l (* lx-alpha *) with Low -> Pm.idle_drv | High -> Pm.idle_drv lor Pm.idle_lvl | Released -> 0
let edge_bit = function Rise -> Pm.erise | Fall -> Pm.efall | Both -> lx_refuse "~sample:Both"

(* a period line with a run-time bit time or read point *)
let runtime_period (l : line) =
  let rt = function Cycles_of _ -> true | Cycles _ -> false in
  match l.timing with Period { bit; sample; _ } -> rt bit || (match sample with Some s -> rt s | None -> false) | _ -> false

(* r3-de: an open-drain clock's high phase starts where the clock reads
   high (proto.mli timings): at least the release's drive and the
   synchroniser after it, so t_high + 3 when no one stretches it. The port
   counts its phase from the release (tport cod): it takes the 3. A
   stretch or an early pull (clock synchronisation) the port does not
   follow. *)
let od_rise (clock : pin) = if clock.kind = Open_drain then Limits.latency_out + Limits.latency_in else 0
(* /r3-de *)

(* lx-timing: the anchors' page words, of the lowering [st] *)
let lx_pages : (Obj.t * (int, int) Hashtbl.t) option ref = ref None
(* lx-timing: a receive ~on_edge's edge (Pm.erise / Pm.efall) while it is lowered *)
let lx_es : int option ref = ref None
(* lx-timing: a transfer whose start lx_timed times (an AT of its own): no start delay *)
let lx_no_lead = ref false
(* /lx-timing *)

(* The data port's configuration for a transfer, and (our clock without
   clock-out) the clock port's, with the clock word. *)
let line_conf st (l : line) ~recv ~chars ~readback =
  let pin = line_pin l ~recv in
  (* r3-b1: the chip's lanes are 4, on its lead port (uio0, the qspi
     group: uio1..3 its partners); on any other port the lanes bit does
     nothing and only the lead pin moves (lanes: uo2 never driven) *)
  (if lanes l > 1 then
     let ps = List.concat_map (fun (q : pin) -> match q.kind with Lanes ms -> List.map (pin_no st) ms | _ -> [ pin_no st q ]) (List.filter_map Fun.id [ l.tx; l.rx ]) in
     if lanes l <> 4 || List.exists (fun p -> p < 0 || p >= 8) ps then
       unsupported "barrel: %d lanes on %s: the chip's lanes are 4, led by uio0 (uio0..3)" (lanes l) pin.pin_name);
  (* /r3-b1 *)
  (* rev-tport 2: the lanes share one output enable, so they are push-pull
     (tport: lanes not with od) *)
  (if lanes l > 1 && List.exists (fun (q : pin) -> q.kind = Open_drain) (List.concat_map T.members (List.filter_map Fun.id [ l.tx; l.rx ])) then
     unsupported "barrel: lanes on %s with an open-drain lane: the chip's lanes are push-pull" pin.pin_name);
  (* the tx pin, or (lanes) its lead lane *)
  let drives = match l.tx with Some t -> t.pin_id = pin.pin_id || List.exists (fun (q : pin) -> q.pin_id = pin.pin_id) (T.members t) | None -> false in
  let base =
    idle_mode l ~drives lor (if pin.kind = Open_drain then Pm.od else 0) lor (if l.coding = Manchester then Pm.manch else 0) lor if lanes l > 1 then Pm.lanes else 0
  in
  (* a send on a line with its own rx pin reads that pin through a net *)
  let rnet = match (l.tx, l.rx) with Some t, Some r when (not recv) && readback && t.pin_id <> r.pin_id -> [ (Pm.x_rnet, 1 lor (net_of st r lsl 1)) ] | _ -> [] in
  match l.timing with
  | Period { bit; sample; resync } ->
      let p = time_min bit in
      (* r4-oracles: a Manchester receive's a = 3p/4, floored (Ir.read_point),
         stays: the port takes the first edge MORE than a cycles after the
         last middle (edges at +1..+a are ignored), so its threshold is
         3p/4 + 1, = the interpreter's (3p+3)/4 (manchester_gap) at
         eth10's 6 cycles (5); measured on the RTL with the oracle's
         jitter sweep (docs/verification-oracles.md: a = 5 made it fail
         from +-4 ns). At p = 4k+0 the port's threshold is one cycle
         later than the interpreter's (3k + 1 vs 3k): both separate a
         boundary (+2k) from a middle (+4k). *)
      let a = match sample with Some s -> time_min s | None -> if recv then Ir.read_point l.coding p else p / 2 (* a send reads back half way *) in
      let es = if chars then Pm.es lor (if wire_idle l (* lx-alpha *) = Low then Pm.erise else Pm.efall) else 0 in
      (* lx-timing: receive ~on_edge: its RX word starts on that edge *)
      let es = match !lx_es with Some e when recv && not chars -> Pm.es lor e | _ -> es in
      (* /lx-timing *)
      let rsy = if resync <> None then Pm.rsy lor Pm.efall else 0 in
      (* phases over 4095 cycles: the port's tick select (x8), constant
         lengths only (run-time ones are set in cycles) *)
      let pa, pb, tick =
        let a = max 1 a and b = max 1 (p - a) in
        if runtime_period l then (a, b, [])
        else
          match Rm.tick_for [ a; b ] with
          | Some (0, _) -> (a, b, [])
          | Some (k, u) -> (Rm.in_ticks u a, Rm.in_ticks u b, [ (Pm.x_tick, k) ])
          | None -> unsupported "a bit phase over %d x 256 cycles" Rm.phase_max
      in
      ({ mode = base lor es lor rsy; pa; pb; ext = rnet @ tick }, None)
  | Clocked { clock; sample; idle = cidle; t_low; t_high; t_hold; read } ->
      let tl = time_min t_low and th = time_min t_high + od_rise clock in
      let idle_ph, act_ph = if cidle = High then (th, tl) else (tl, th) in
      (* the leading edge leaves the idle level *)
      let lead = if cidle = High then Fall else Rise in
      (* lx-clock: clocked ~read, a receive: the clock port's words, and the
         data port a plain timer whose RX word starts on the clock's first
         edge (es; edges from the clock pin's net: nsel, csel) and reads
         the data pin's net (rnet): an edge on the wire at c is seen at
         c + 2, the word's E_read a later samples the net as of c + a, so
         a = t from the bit's first edge (less the first phase when that
         phase is at the clock's idle level: its first edge is then the
         one after it). Exact whatever the two items' write times. *)
      let read_t = match read with Some t when recv -> Some (time_min t) | _ -> None in
      if read <> None && (not recv) && readback then unsupported "barrel: clocked ~read: a send that reads (into, by_receiver, monitored) (not lowered: its reads would be at the sample edge)";
      (match read_t with
      | Some t ->
          let rt = function Cycles_of _ -> true | Cycles _ -> false in
          if rt t_low || rt t_high then unsupported "barrel: clocked ~read with a run-time t_low / t_high (not lowered)";
          if clock.kind = Open_drain then unsupported "barrel: clocked ~read on an open-drain clock (the high phase starts where the clock reads high: the data port's timer cannot follow it)";
          if sample = Both then unsupported "barrel: clocked ~read on ~sample:Both (not lowered)";
          if t + 3 >= tl + th || t + 3 > 4095 then unsupported "barrel: clocked ~read:%d: the read (3 + t into the bit) must be inside the bit (%d cycles)" t (tl + th)
      | None -> ());
      (* /lx-clock *)
      if !clock_out && (port_feat (pin_no st pin)).co && read_t = None then
        let dp = pin_no st pin in
        (match Hashtbl.find_opt st.pins clock.pin_id with
        | Some cp when cp >= 0 -> if not (List.mem (cp, dp) st.co_pins) then st.co_pins <- st.co_pins @ [ (cp, dp) ]
        | _ -> unsupported "clock pin %s is not placed on a port pin" clock.pin_name);
        let cpha = sample <> lead in
        let a, b = if cpha then (act_ph, idle_ph) else (idle_ph, act_ph) in
        let co = 1 lor (if cidle = High then 2 else 0) lor (if cpha then 4 else 0) lor if clock.kind = Open_drain then 8 else 0 in
        ({ mode = base; pa = max 1 a; pb = max 1 b; ext = rnet @ [ (Pm.x_co, co) ] }, None)
      else
        (* clocked by the clock pin's net; the clock port sends a Manchester word per data word *)
        let k = net_of st clock in
        let data = { mode = base lor Pm.ck lor Pm.csel k lor edge_bit sample; pa = time_min t_hold; pb = 1; ext = rnet } in
        (* lx-clock *)
        let data =
          match read_t with
          | Some t ->
              let fp, first_high = if sample = Rise then (tl, false) else (th, true) in
              let at_start = first_high <> (cidle = High) in
              let a, eb =
                if at_start then (t, if first_high then Pm.erise else Pm.efall)
                else (t - fp, if first_high then Pm.efall else Pm.erise)
              in
              if a < 1 then unsupported "barrel: clocked ~read:%d at or before the clock's first edge (%d cycles into the bit: the first phase is at the idle level) (not lowered)" t fp;
              let nsel = 0x20 in
              { mode = base lor Pm.es lor nsel lor Pm.csel k lor eb; pa = a; pb = tl + th - a; ext = [ (Pm.x_rnet, 1 lor (net_of st pin lsl 1)) ] }
          | None -> data
        in
        (* /lx-clock *)
        let cmode = Pm.manch lor Pm.idle_drv lor (if cidle = High then Pm.idle_lvl else 0) lor if clock.kind = Open_drain then Pm.od else 0 in
        (* r3-b1: a bit is the phase before its sample edge, then the one
           after (proto.mli), whatever the idle level: Rise low then high
           (Manchester ones: ~1 for a, 1 for b), Fall high then low (zeros).
           It was the idle phase first: modes 1 and 3 (idle not the first
           phase's level) had a leading idle phase, the edges half a bit
           late (spi_mode1's controller) *)
        let first_low = sample = Rise in
        (data, Some ({ mode = cmode; pa = max 1 (if first_low then tl else th); pb = max 1 (if first_low then th else tl); ext = [] }, if first_low then 0xFFFF else 0))
        (* /r3-b1 *)
  | Clocked_by { clock; sample; t_hold; _ } ->
      (* r4-netf: an open-drain clock (I2C's SCL) through the filter *)
      let k = net_of ~filt:(Cond_net.clock_filt clock) st clock in
      ({ mode = base lor Pm.ck lor Pm.csel k lor edge_bit sample; pa = time_min t_hold; pb = 1; ext = rnet }, None)
  | Pulses _ -> assert false
  | Symbols _ -> lx_refuse "Timing.pulses symbols"

(* The registers a line sets at run time (after its configuration):
   (length, port, register 1 = a / 2 = b). *)
let runtime_regs (l : line) ~port ~cport =
  let rt = function Cycles_of _ -> true | Cycles _ -> false in
  match l.timing with
  | Period { bit; sample; _ } -> if rt bit || (match sample with Some s -> rt s | None -> false) then [ (port, 1); (port, 2) ] else []
  | Clocked { t_low; t_high; idle = cidle; sample; _ } ->
      let lead = if cidle = High then Fall else Rise in
      (* which register holds the idle and the active phase *)
      let p, idle_r, act_r =
        match cport with
        | Some cp -> (cp, 1, 2)
        | None -> if sample <> lead then (port, 2, 1) else (port, 1, 2)
      in
      let low_r, high_r = if cidle = High then (act_r, idle_r) else (idle_r, act_r) in
      (* r3-b1: the clock port's a is the bit's first phase (line_conf) *)
      let low_r, high_r = match cport with Some _ -> if sample = Rise then (1, 2) else (2, 1) | None -> (low_r, high_r) in
      (* /r3-b1 *)
      (if rt t_low then [ (p, low_r) ] else []) @ if rt t_high then [ (p, high_r) ] else []
  | Clocked_by { t_hold; _ } -> if rt t_hold then [ (port, 1) ] else []
  | Pulses _ -> []
  | Symbols _ -> lx_refuse "Timing.pulses symbols"

(* PCFG each register (LDI, PCFG), unless the port has this configuration
   on every path here; [skip]: registers set at run time just after *)
let configure ?(skip = []) st port (c : pconf) =
  let c = { c with pa = (if List.mem (port, 1) skip then -1 else c.pa); pb = (if List.mem (port, 2) skip then -1 else c.pb) } in
  (match List.assoc_opt port st.pinned with
  | Some pc when pc <> c -> unsupported "barrel: internal: port %d pinned to another configuration" port
  | _ -> ());
  if not (List.mem_assoc port st.boot) then st.boot <- (port, c) :: st.boot;
  (let m, x = Option.value ~default:(0, []) (List.assoc_opt port st.pneeds) in
   let x = List.sort_uniq compare (x @ List.concat_map (fun (k, v) -> if k = Pm.x_line then k :: Pm.line_needs v else [ k ]) c.ext) in
   st.pneeds <- (port, (m lor c.mode, x)) :: List.remove_assoc port st.pneeds);
  if List.assoc_opt port st.pconf <> Some c then (
    with_cat st "port configuration" @@ fun () ->
    let set reg sub v =
      if v >= 0 then
        if !use_pcfgi && (reg < 3 || sub < 4) then emit st (Pcfg { p = port; reg; sub; b = I (v land 0xFFFF) })
        else (
          let t = alloc st in
          emit st (Ldi { rd = t; imm = v land 0xFFFF });
          emit st (Pcfg { p = port; reg; sub; b = R t });
          release st t)
    in
    let old = List.assoc_opt port st.pconf in
    (match old with Some o when o.mode = c.mode -> () | _ -> set 0 0 c.mode);
    (match old with Some o when o.pa = c.pa -> () | _ -> set 1 0 c.pa);
    (match old with Some o when o.pb = c.pb -> () | _ -> set 2 0 c.pb);
    List.iter (fun (k, v) -> match old with Some o when List.assoc_opt k o.ext = Some v -> () | _ -> set 3 k v) c.ext;
    (* an extended register the old configuration set and this one does not: back to 0 *)
    (match old with
    | Some o -> List.iter (fun (k, _) -> if not (List.mem_assoc k c.ext) then set 3 k 0) o.ext
    | None -> if List.mem port st.co_ports && not (List.mem_assoc Pm.x_co c.ext) then set 3 Pm.x_co 0 (* r4-i2c *));
    st.pconf <- (port, c) :: List.remove_assoc port st.pconf)

let merge_conf a b = List.filter (fun (p, c) -> List.assoc_opt p b = Some c) a

(* the run-time lengths of a line, set per transfer (after its configuration) *)
let line_setup st port ~cport (l : line) =
  with_cat st "port configuration" @@ fun () ->
  let value x b =
    let v = eval st x in
    let r = owned st (List.hd v.ws) in
    (match b with Some b -> clamp st r (time_min b) ~up:true | None -> ());
    (* not the head: [owned] may have returned it *)
    release_ws st (List.tl v.ws);
    r
  in
  let cfg reg r = emit st (Pcfg { p = port; reg; sub = 0; b = R r }) in
  match l.timing with
  | Period { bit = Cycles_of (x, b); sample; _ } ->
      let r = value x b in
      let t = alloc st in
      (match sample with
      | Some (Cycles_of (y, c)) ->
          let s = value y c in
          alu st MOV t s (R 0);
          release st s
      | Some s -> emit st (Ldi { rd = t; imm = time_min s })
      | None -> alu st SHR t r (I (if l.coding = Manchester then 1 else 1)));
      cfg 1 t;
      alu st SUB r r (R t);
      cfg 2 r;
      release st t;
      release st r
  | Period { sample = Some (Cycles_of (y, c)); bit; _ } ->
      let s = value y c in
      cfg 1 s;
      let t = alloc st in
      emit st (Ldi { rd = t; imm = time_min bit });
      alu st SUB t t (R s);
      cfg 2 t;
      release st t;
      release st s
  | Clocked { t_low; t_high; clock; _ } ->
      (* runtime_regs lists t_low's register first when both are run-time *)
      let regs = ref (runtime_regs l ~port ~cport) in
      List.iteri
        (fun k t ->
          match t with
          | Cycles_of (x, b) ->
              let p, reg = List.hd !regs in
              regs := List.tl !regs;
              let r = value x b in
              (* r3-de: t_high (k = 1) *)
              if k = 1 && od_rise clock > 0 then alu st ADD r r (I (od_rise clock));
              (* /r3-de *)
              emit st (Pcfg { p; reg; sub = 0; b = R r });
              release st r
          | Cycles _ -> ())
        [ t_low; t_high ]
  | Clocked_by { t_hold = Cycles_of (x, b); _ } ->
      let r = value x b in
      cfg 1 r;
      release st r
  | _ -> ()

(* WAIT [src] or n cycles (T := now + n): src jumps to [ok], the timeout
   falls through; over Barrel_model.t_max (T is a 16-bit compare: less than
   2^15 ahead) a loop of chunks *)
(* lx-timing: T set from an anchor (lx_timed) in place of now + n *)
let lx_tset : (unit -> unit) option ref = ref None
(* /lx-timing *)

let long_timer ?(base = 1) st n ~src ~ok =
  let wait () = emit st (Wait { src0 = B.src_t; src1 = src; target = ok }) in
  let tm = Rm.t_max in
  match !lx_tset with
  | Some f (* lx-timing *) ->
      lx_tset := None;
      f ();
      wait ()
  | None ->
  if n <= tm then (
    emit st (Addt { b = I n; base });
    wait ())
  else
    let k = (n + tm - 1) / tm in
    let c = alloc st in
    emit st (Ldi { rd = c; imm = k });
    (* r3-b1: each chunk from the last T (ADDT T+), the remainder first
       (now+): exactly n cycles. Each chunk was now+n/k, after the
       WAIT's exit and the loop's ops: k (late + 2 issues) cycles late and
       n mod k short (wiegand's 25 ms: 46 chunks, ~550 cycles late, the
       report missed) *)
    emit st (Addt { b = I (n mod k); base });
    let lp = label st in
    place st lp;
    emit st (Addt { b = I (n / k); base = 0 });
    (* /r3-b1 *)
    wait ();
    if !use_dbnz then emit st (Dbnz { ra = c; target = lp })
    else (
      alu st SUB c c (I 1);
      emit st (B { cc = NZ; target = lp }));
    release st c

(* WAIT [src] or r cycles (a run-time count in register r, clobbered when
   [wide]): T := now + r; a 16-bit r in two halves (T := now + r/2, then T
   += the rest: each at most 2^15 ahead of its ADDT, T's compare range) *)
let runtime_wait st r ~wide ~src ~ok =
  let wait () = emit st (Wait { src0 = B.src_t; src1 = src; target = ok }) in
  if wide then (
    let h = alloc st in
    alu st SHR h r (I 1);
    alu st SUB r r (R h);
    emit st (Addt { b = R h; base = 1 });
    wait ();
    emit st (Addt { b = R r; base = 0 });
    release st h)
  else emit st (Addt { b = R r; base = 1 });
  wait ()

(* r3-c: a send ends when its frame is through (the DSL's step); the code
   after it runs once its last item is queued. That is early only where an
   armed ~on can cut the frame and the code changes state the handler
   sees (a var, a FIFO): before such a step (Assign, Push, Pop) right
   after the send (through branches, up to any other step; not into a
   machine state), each such send's port is waited for (PCFG to no
   register: blocks while busy; the ~on fires while it waits). The ports
   of those sends: *)
let open_sends : int list ref = ref []

let wait_sends st =
  List.iter (fun p -> emit st (Pcfg { p; reg = 3; sub = Pm.x_wait; b = R 0 })) (List.sort compare !open_sends)
(* /r3-c *)

(* r3-g: a long [stable c ~for_:n] a wait watches alone (Cond_net
   [long_stable]: its entries), counted in software, exact. The deadline
   is where one held entry of n - 1 cycles over c would rise: an anchor
   (a tbase: a stamp or TIME) and the cycles after it, rem (32 bits: hi,
   lo). Then T := anchor + r0 and K chunks of [soft_chunk] (ADDT base T:
   no drift), r0 + K x chunk = rem, r0 in 1..chunk; T is never more than
   a chunk ahead, nor more than a run of 4096 behind. Over pins, after
   each chunk H's level is checked: H low lasts at least its 32768 cycles
   after any break, so a break in a chunk is still seen at its end; then
   the wait starts again from the top (H's next rise).
   - Lpin (H = held c, 128 ticks of 256 = hh): at the top, a fired H is
     taken (CIN: its stamp, saved in a page word: the fired bit is only
     cleared here, so with H high and no fired the saved stamp is H's last
     rise). H low: CIN waits for its rise; anchor = the stamp, rem = n - 1 -
     hh. H high: anchor = TIME; E = cycles since the rise, (TIME - stamp)
     mod 2^16 put in the window [cnt x 256 - hh - 1024, + 65535] (cnt =
     H's counter, run / 256, read a few cycles after TIME); rem = n - 1 -
     hh - E. A counter at 4095 (a run past 1,048,575 as the wait starts)
     makes E a lower bound: the wait ends late by what is past it.
   - Lvar (P, Y; c over vars only, restarted by this thread's stores):
     c false now: false for good (no store while waiting): WAIT never.
     Else CIN P: the stamp of its latest pulse; Y = its count; P's fired
     again since (a pulse while reading): read again. The pulse was at
     run Y x 4096 - 2: anchor = the stamp, rem = n + 1 - Y x 4096. *)
let soft_chunk = 16384

let soft_stable st (l : Cond_net.long) (c : expr) =
  let top = label st and fin = label st in
  (* rem = hi:lo from anchor a, then the chunks; [h]: H's level checked after each *)
  let tail a hi lo ~h =
    let t = alloc st in
    alux st TST 0 hi (I 0x8000) 0;
    emit st (B { cc = NZ; target = fin });
    alu st OR t hi (R lo);
    emit st (B { cc = Z; target = fin });
    alu st SUB lo lo (I 1);
    alu st SUBC hi hi (I 0);
    (* K = (rem - 1) >> 14 into hi (rem < 2^30), r0 = ((rem - 1) & (chunk - 1)) + 1 *)
    alu st SHR t lo (I 14);
    alu st SHL hi hi (I 2);
    alu st OR hi hi (R t);
    release st t;
    alu st AND lo lo (I (soft_chunk - 1));
    alu st ADD lo lo (I 1);
    alu st ADD a a (R lo);
    release st lo;
    emit st (Sett { ra = a });
    release st a;
    let kc = hi in
    alu st ADD kc kc (I 1);
    let more = label st and lp = label st in
    emit st (Jmp { target = lp });
    place st more;
    emit st (Addt { b = I soft_chunk; base = 0 });
    place st lp;
    emit st (Wait { src0 = B.src_t; src1 = B.src_none; target = lp });
    (match h with
    | Some h ->
        let r = alloc st in
        emit st (Evt { rd = r; src = B.src_level h });
        emit st (Bi { kind = Beq; ra = r; imm = 0; target = top });
        release st r
    | None -> ());
    dec_branch st kc more;
    release st kc
  in
  (match l with
  | Lpin { h; n } ->
      let sv = match home st (-1 - h) 0 with Hpage o -> o | Hreg _ -> assert false in
      let r0 = n - 1 - (Cond_net.long_thr * 256) in
      place st top;
      let nof = label st and high = label st and common = label st in
      let r = alloc st in
      emit st (Evt { rd = r; src = B.src_fired h });
      alu st CMP 0 r (I 0);
      emit st (B { cc = Z; target = nof });
      emit st (Cin { r; k = h; cnt = false });
      emit st (St { rd = r; off = sv });
      place st nof;
      emit st (Evt { rd = r; src = B.src_level h });
      alu st CMP 0 r (I 0);
      release st r;
      emit st (B { cc = NZ; target = high });
      (* H low: its next rise *)
      let a = alloc st in
      emit st (Cin { r = a; k = h; cnt = false });
      emit st (St { rd = a; off = sv });
      let hi = alloc st and lo = alloc st in
      emit st (Ldi { rd = hi; imm = r0 lsr 16 });
      emit st (Ldi { rd = lo; imm = r0 land 0xFFFF });
      emit st (Jmp { target = common });
      (* H high: the cycles since its rise *)
      place st high;
      emit st (Time { rd = a });
      emit st (Ld { rd = lo; off = sv });
      alu st SUB lo a (R lo) (* d = (now - stamp) mod 2^16 *);
      emit st (Cin { r = hi; k = h; cnt = true });
      let t = alloc st in
      alu st SHL t hi (I 8);
      alu st SHR hi hi (I 8);
      let k0 = (Cond_net.long_thr * 256) + 1024 in
      alu st SUB t t (I k0);
      alu st SUBC hi hi (I 0) (* base = cnt x 256 - k0: hi:t *);
      alu st SUB lo lo (R t);
      alu st ADD t t (R lo);
      alu st ADDC hi hi (I 0) (* E = base + ((d - base) mod 2^16) *);
      emit st (Ldi { rd = lo; imm = r0 land 0xFFFF });
      alu st SUB lo lo (R t);
      emit st (Ldi { rd = t; imm = r0 lsr 16 });
      alu st SUBC t t (R hi);
      alu st MOV hi t (R 0);
      release st t;
      place st common;
      tail a hi lo ~h:(Some h)
  | Lvar { p; y; n } ->
      let go = label st in
      let cc = test st c in
      emit st (B { cc; target = go });
      emit st (Wait { src0 = B.src_none; src1 = B.src_none; target = go });
      place st go;
      place st top;
      let a = alloc st and yv = alloc st in
      emit st (Cin { r = a; k = p; cnt = false });
      emit st (Cin { r = yv; k = y; cnt = true });
      let r = alloc st in
      emit st (Evt { rd = r; src = B.src_fired p });
      alu st CMP 0 r (I 0);
      emit st (B { cc = NZ; target = top });
      let rc = n + 1 in
      alu st SHL r yv (I 12);
      alu st SHR yv yv (I 4);
      let lo = alloc st in
      emit st (Ldi { rd = lo; imm = rc land 0xFFFF });
      alu st SUB lo lo (R r);
      emit st (Ldi { rd = r; imm = rc lsr 16 });
      alu st SUBC r r (R yv);
      release st yv;
      let hi = r in
      tail a hi lo ~h:None);
  place st fin

(* the ops the checker charges (Barrel_model: words; after the last WAIT) *)
(* /r3-g *)

(* a receive left running on its port: STOP before the port's next use *)
let stop_rx st port =
  (* r4-ahead: the receive-ahead's items are open whatever rx_open says *)
  let live = match (!ahead, !ah_state) with Some a, Some _ when a.ah_port = port -> true | _ -> false in
  if live then ah_state := None;
  if List.mem port st.rx_open || live then (
    emit st (Pabort { p = port });
    st.rx_open <- List.filter (( <> ) port) st.rx_open;
    st.rxq <- List.remove_assoc port st.rxq)

let use_hs = ref (flag "JS_BARREL_HS" true) (* the port's pattern hunt (mode hs) *)

(* The port's hunt (mode hs) serves a receive whose first read takes at
   least the pattern's width (the n bits after the pattern are the hunt
   item's own word): a plain field, or a stream of words that wide, in
   every arm of a first branch; not under stuffing, characters or NRZI. *)
let hw_hunt_ok ?(nrzi = false) (line : line) (h : hunt) its =
  let w = h.pattern.width in
  let const x = match const_value x with Some _ -> true | None -> false in
  let rec first = function
    | (Crc { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: _ -> first over
    | x :: _ -> Some x
    | [] -> None
  in
  !use_hs && w >= 1 && w <= 16 && const h.pattern && (line.coding <> Nrzi || nrzi (* r4-usbfs: the port's *)) && lanes line = 1
  && (match line.timing with Period { bit; _ } -> time_min bit <= 4095 | Clocked _ | Clocked_by _ -> true | Pulses _ | Symbols _ -> false)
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

(* The size of the read after the hunt's w bits, if every path agrees: the
   reads in order (16-bit chunks), through regions and both arms *)
let next_read_after its w =
  let rec reads its =
    match its with
    | [] -> Some []
    | (Crc { over; _ } | Monitored { over; _ } | Arbitration { over; _ }) :: rest -> cat (reads over) (fun () -> reads rest)
    | (Field { x = e; bits = None; _ } | Reserved e | Expect (e, _)) :: rest ->
        let rec chunks k = if k <= 0 then [] else min 16 k :: chunks (k - 16) in
        cat (Some (chunks e.width)) (fun () -> reads rest)
    | Branch (_, a, b) :: rest -> (
        match (reads a, reads b) with
        | Some x, Some y when x = y -> cat (Some x) (fun () -> reads rest)
        | Some x, Some y ->
            (* the common start, then unknown *)
            let rec common a b = match (a, b) with p :: a', q :: b' when p = q -> p :: common a' b' | _ -> [] in
            let c = common x y in
            Some (c @ [ -1 ])
        | _ -> None)
    | _ -> Some [ -1 ]
  and cat a b = match a with Some l when List.mem (-1) l -> Some l | Some l -> Option.map (fun r -> l @ r) (b ()) | None -> None in
  match reads its with
  | Some (r1 :: _) when r1 > w -> Some (r1 - w)
  | Some (r1 :: r2 :: _) when r1 = w && r2 > 0 -> Some r2
  | _ -> None

(* The port's hunt: an RX item with the pattern as its data (newest bit
   at bit 0), repeating its width; ~within: a timer on rxv (the pattern
   and its word in [within + w + 1] bit times), else STOP and the else. *)
let hunt_hw st fr (h : hunt) ~p ~next_read =
  with_cat st "hunt (port)" @@ fun () ->
  let w = h.pattern.width in
  let pat = int_of_string ("0b" ^ Option.get (const_value h.pattern)) in
  let rev v = List.fold_left (fun a i -> if v land (1 lsl i) <> 0 then a lor (1 lsl (w - 1 - i)) else a) 0 (List.init w Fun.id) in
  let wire = if fr.lsb then rev pat else pat in
  (* r4-ahead: queued before (ah_arm): the same items, in the trace *)
  let pre = !ah_pre in
  ah_pre := false;
  if not pre then (
  let r = alloc st in
  emit st (Ldi { rd = r; imm = wire });
  emit st (Out { p = fr.port; r; n = N w; f = { B.rx_flags with rep = true }; msb = false });
  release st r);
  event_ev st Ev_item w;
  fr.rxn <- Some w;
  (* the next read's RX item, queued now (before the timeout's wait): it
     must be there by the end of the hunt's word *)
  (match next_read with
  | Some m when m <> w ->
      if not pre then emit st (Out { p = fr.port; r = 0; n = N m; f = { B.rx_flags with rep = true }; msb = false });
      event_ev st Ev_item m;
      fr.rxn <- Some m
  | _ -> ());
  fr.hunted <- w;
  let p = max 1 p in
  let rxv = B.src_port fr.port 1 in
  match h.within with
  | None -> ()
  | Some x ->
      let ok = label st in
      (match const_value x with
      | Some b -> long_timer st ((int_of_string ("0b" ^ b) + w + 1) * p) ~src:rxv ~ok
      | None ->
          (* n = within + w + 1 bit times from now, T-based (no drift): 16
             bits a pass, then one bit a pass *)
          let v = eval st x in
          let n = owned st (List.hd v.ws) in
          release_ws st (List.tl v.ws);
          alu st ADD n n (I (w + 1));
          let c = alloc st in
          alu st SHR c n (I 4);
          emit st (Addt { b = I 0; base = 1 });
          let pass cnt step =
            let lp = label st and dn = label st in
            emit st (Bi { kind = Beq; ra = cnt; imm = 0; target = dn });
            place st lp;
            emit st (Addt { b = I step; base = 0 });
            emit st (Wait { src0 = B.src_t; src1 = rxv; target = ok });
            dec_branch st cnt lp;
            place st dn
          in
          pass c (16 * p);
          release st c;
          alu st AND n n (I 15);
          pass n p;
          release st n);
      emit st (Pabort { p = fr.port });
      emit st (Jmp { target = else_label ?cont:!within_cont st fr h.else_ (* r3-b2: ?cont *) });
      place st ok

(* A software hunt: 1-bit RX words, shifted into a register and compared
   (a 1-bit pattern: one test a bit); ~within bits, then the else. *)
let hunt st fr (h : hunt) =
  with_cat st "hunt (software)" @@ fun () ->
  let w = h.pattern.width in
  let pat =
    match const_value h.pattern with
    | Some b -> int_of_string ("0b" ^ b)
    | None -> unsupported "barrel: a hunt pattern that is not constant"
  in
  if w > 16 then unsupported "barrel: a hunt pattern over 16 bits";
  (* the register holds the newest bit at bit 0: the pattern in wire order, the first bit highest *)
  let rev v = List.fold_left (fun a i -> if v land (1 lsl i) <> 0 then a lor (1 lsl (w - 1 - i)) else a) 0 (List.init w Fun.id) in
  let wire = if fr.lsb then rev pat else pat in
  let cnt =
    match h.within with
    | None -> None
    | Some x ->
        let v = eval st x in
        let r = owned st (List.hd v.ws) in
        release_ws st (List.tl v.ws);
        Some r
  in
  let el = match h.within with Some _ -> Some (else_label ?cont:!within_cont st fr h.else_ (* r3-b2: ?cont *)) | None -> None in
  rx_item st fr 1;
  let b = alloc st in
  let acc = if w > 1 then Some (alloc st) else None in
  (match acc with Some a -> emit st (Ldi { rd = a; imm = 0 }) | None -> ());
  let top = label st and found = label st in
  if st.acc <> [] then event_ev st Ev_out 0;
  place st top;
  (* r4-slots: on an NRZI line the hunt is over the decoded bits (the
     interpreter's: 1 = no change): each raw bit's change from the level,
     compared against the pattern's complement; the level follows *)
  let wire = match fr.nrzi with Some _ -> lnot wire land mask w | None -> wire in
  (* our clock without clock-out: a clock bit a hunted bit, one ahead (the
     last pass leaves the next bit's queued: ck_ahead) *)
  if fr.cport <> None then clock_item st fr (N 1);
  loop_trace st None (fun () ->
      if fr.cport <> None then clock_item st fr (N 1);
      emit st (In { r = b; p = fr.port; n = N 1; al = Lsb });
      event_ev st Ev_in 1;
      (match fr.nrzi with
      | Some lv ->
          let t2 = alloc st in
          alu st XOR t2 b (R lv);
          alu st SHR b b (I 1);
          alu st SUBC lv lv (R lv);
          alu st AND b t2 (I 1);
          release st t2
      | None -> ());
      (* /r4-slots *)
      (match acc with
      | None -> emit st (Bi { kind = (if wire = 1 then Bne else Beq); ra = b; imm = 0; target = found })
      | Some a ->
          alu st ADD a a (R a);
          alu st OR a a (R b);
          let t = if w < 16 then (let t = alloc st in alu st AND t a (I (mask w)); t) else a in
          alu st CMP 0 t (I wire);
          if t <> a then release st t;
          emit st (B { cc = Z; target = found }));
      match cnt with
      | Some c ->
          if !use_dbnz then emit st (Dbnz { ra = c; target = top })
          else (
            alu st SUB c c (I 1);
            emit st (B { cc = NZ; target = top }))
      | None -> emit st (Jmp { target = top }));
  (match el with Some l -> emit st (Jmp { target = l }) | None -> ());
  place st found;
  if h.within = None && fr.nrzi = None && fr.cport = None then !on_shunt st top found fr.port w wire;
  fr.bitwise <- true (* r4-slots *);
  if fr.cport <> None then fr.ck_ahead <- 1;
  release st b;
  (match acc with Some a -> release st a | None -> ());
  match cnt with Some c -> release st c | None -> ()

(* A send's start delay: d cycles cover, at one slot, the ops up to the
   first 16 bits queued (or the first read, or the end); dropped when the
   first item has 16 bits or is the only one before a read. *)
(* r3-a: a send's start delay taken out (ADDT, AT): its ops and its
   Ev_at, whose ops go to the next event (as fix_lead's drop) *)
let use_lead_free = ref (flag "JS_BARREL_LEAD_FREE" true)

(* r4-arm: the setup hoisted over a wait takes ALU ops, and goes up to an untimed start *)
let use_hoist_alu = ref (flag "JS_BARREL_HOIST_ALU" true)

(* the timing model's check (Barrel_time sets it): the send with its
   delay [x] and without [x'] (traces): without fits wherever with does *)
let lead_free_ref : (crc_wide:(int -> bool) -> xfer -> xfer -> bool) ref = ref (fun ~crc_wide:_ _ _ -> false)

let without_lead x a at =
  let rec split pre = function
    | (Ev { kind = Ev_at; _ } as e) :: rest -> Some (List.rev pre, e, rest)
    | e :: rest -> split (e :: pre) rest
    | [] -> None
  in
  match split [] (List.rev x.x_trace) with
  | Some (before, Ev at_ev, after) ->
      let pre = List.filter (fun o -> not_lead a at o) at_ev.pre in
      let after = match after with Ev e :: r -> Ev { e with pre = pre @ e.pre } :: r | r -> (if pre <> [] then [ Ev { kind = Ev_out; bits = 0; pre } ] else []) @ r in
      Some (List.rev (before @ after))
  | _ -> None

let drop_lead st x a at =
  match without_lead x a at with
  | Some tr ->
      st.c.rev <- List.filter (function C.Op o -> not_lead a at o | _ -> true) st.c.rev;
      st.timed_ops <- List.filter (fun o -> o != a) st.timed_ops;
      x.x_trace <- tr
  | None -> ()

let crc_wide_of st i = match List.nth_opt st.polys i with Some (w, _) -> w > 16 | None -> false
(* /r3-a *)

let fix_lead st x a at =
  let rec split pre = function
    | (Ev { kind = Ev_at; _ } as e) :: rest -> Some (List.rev pre, e, rest)
    | e :: rest -> split (e :: pre) rest
    | [] -> None
  in
  match split [] (List.rev x.x_trace) with
  | Some (before, Ev at_ev, after) ->
      (* soft bits go out as 16-bit words, each with the flush's ops
         (Barrel_time.group_soft) *)
      let rec walk ops bits nout = function
        | Ev { kind = Ev_out | Ev_cap | Ev_drv | Ev_soft as k; bits = b; pre } :: rest when b > 0 ->
            let ops = ops + List.length pre + (if k = Ev_soft && (bits + b) mod 16 = 0 then List.length x.x_flush else 0) and bits = bits + b in
            if bits >= 16 then (ops, nout + 1) else walk ops bits (nout + 1) rest
        | Ev { kind = Ev_out | Ev_soft | Ev_ops; bits = 0; pre } :: rest -> walk (ops + List.length pre) bits nout rest
        | _ -> (ops, nout)
      in
      let first16 = match List.filter (function Ev { kind = Ev_ops; _ } -> false | _ -> true) after with Ev { kind = Ev_out | Ev_cap | Ev_drv; bits = b; _ } :: _ -> b >= 16 | _ -> false in
      (* loops as they run (Barrel_time.flat: a count up to 64, else 8 passes) *)
      let rec flat l =
        List.concat_map
          (function
            | Ev _ as e -> [ e ]
            | Loop { body; iters } ->
                let n = match iters with Some n when n <= 64 -> n | _ -> 8 in
                let b = flat body in
                List.concat (List.init n (fun _ -> b)))
          l
      in
      let ops, nout = walk 0 0 0 (flat after) in
      (* r3-f: a line clocked by its peer (Ttheirs) starts at the peer's
         next edge, wherever its first item is written: a delay there only
         loses edges, and the port may still be busy with the send before
         (the reserved bit of i2s), where an AT is late (tport's guard) *)
      let theirs = x.x_mode = Ttheirs in
      (* /r3-f *)
      (* lx-clock: line ~de: the DE port's AT counts in the delay; where
         the delay goes (or resolve_junctions drops it), its AT goes too,
         and DE leads tx by one issue (<= 8 cycles at one slot) at both
         ends. Keeping it for DE alone would delay the first bit by ~50
         cycles (e2e's start slack is 3 bits). *)
      let has_de = List.exists (fun (k, _) -> k == at) !de_ats in
      let ops = if has_de then ops + 1 else ops in
      (* /lx-clock *)
      if first16 || nout <= 1 || theirs then (
        st.c.rev <- List.filter (function C.Op o -> not_lead a at o | _ -> true) st.c.rev;
        let pre = List.filter (fun o -> not_lead a at o) at_ev.pre in
        let after = match after with Ev e :: r -> Ev { e with pre = pre @ e.pre } :: r | r -> (if pre <> [] then [ Ev { kind = Ev_out; bits = 0; pre } ] else []) @ r in
        x.x_trace <- List.rev (before @ after))
      else
        (* AT's guard: T - w <= 4098 (Barrel_model.at_max) *)
        let d = min Rm.at_max (((ops + 2) * 8) + 8) in
        let a' = B.Addt { b = I d; base = 1 } in
        st.c.rev <- List.map (function C.Op o when o == a -> C.Op a' | i -> i) st.c.rev;
        st.attr <- (a', "transfer setup") :: st.attr;
        st.timed_ops <- a' :: st.timed_ops;
        x.x_trace <- List.rev (before @ [ Ev { at_ev with bits = d; pre = List.map (fun o -> if o == a then a' else o) at_ev.pre } ] @ after);
        (* r3-a: none where the timing model finds the send fits without
           it at every slot count it fits with it (the items' one-ahead
           waits keep them in time); else kept, unless the send follows
           another transfer on its port (resolve_junctions) *)
        let x' = { x with x_trace = x.x_trace } in
        (match without_lead x a' at with Some tr -> x'.x_trace <- tr | None -> ());
        if !use_lead_free && !lead_free_ref ~crc_wide:(crc_wide_of st) x x' then drop_lead st x a' at else st.leads <- (x, a', at) :: st.leads
        (* /r3-a *)
  | _ -> ()

(* A send on a pulse line (no read) as words through the port's line-code
   table (tport section 7), when its symbols fit one: two segments with
   the same levels whose lengths take two values (2 phases, a length
   each), or one period whose symbols differ in a middle part (3 phases);
   then the line as a period line, its a / b and table registers. *)
let use_table = ref (flag "JS_BARREL_TABLE" true)

(* lx-alpha: items with a sym (inline segments: not through the table, not pinned) *)
let has_sym its = let f = ref false in List.iter (T.iter_node (function Sym _ -> f := true | _ -> ())) its; !f
(* /lx-alpha *)

let pulse_table (line : line) =
  let module K = Js_asic.Tport.Code in
  match line.timing with
  | Pulses { zero = [ (l1, x0); (l2, y0) ]; one = [ (m1, x1); (m2, y1) ]; read = None }
    when !use_table && l1 = m1 && l2 = m2 && l1 <> l2 && line.coding <> Manchester -> (
      let od = match line.tx with Some p -> p.kind = Open_drain | None -> false in
      let lv = function High -> Some K.lvl1 | Low -> Some K.lvl0 | Released -> if od then Some K.lvl1 else None in
      let x0 = time_min x0 and y0 = time_min y0 and x1 = time_min x1 and y1 = time_min y1 in
      let two_len l = match List.sort_uniq compare l with [ a ] -> Some (a, a) | [ a; b ] -> Some (a, b) | _ -> None in
      match (lv l1, lv l2) with
      | Some v1, Some v2 ->
          (* r4-lowerfix (rev-lower 5): the line's coding stays (NRZI:
             the software's prefix xor picks the symbol, as the
             interpreter codes the bit before its symbol) *)
          let as_period (t : K.t) a b = Some ({ line with timing = Period { bit = Cycles (min (x0 + y0) (x1 + y1)); sample = None; resync = None } }, (a, b, K.regs t)) in
          let three =
            (* one period; the symbols part at t0 / t1 *)
            if x0 + y0 <> x1 + y1 || x0 = x1 then None
            else
              let p0 = min x0 x1 and p1 = abs (x0 - x1) and p2 = x0 + y0 - max x0 x1 in
              match two_len [ p0; p1; p2 ] with
              | Some (a, b) when p2 > 0 ->
                  let len p = p = b && a <> b in
                  (* the middle: the symbol that switches first is at l2 there *)
                  let mid0 = if x0 < x1 then v2 else v1 and mid1 = if x1 < x0 then v2 else v1 in
                  let t = { K.k3 = true; ph = [ K.both (K.e ~b:(len p0) v1); (K.e ~b:(len p1) mid0, K.e ~b:(len p1) mid1); K.both (K.e ~b:(len p2) v2) ]; lut = 0 } in
                  as_period t a b
              | _ -> None
          in
          (match three with
          | Some r -> Some r
          | None -> (
              match two_len [ x0; y0; x1; y1 ] with
              | Some (a, b) ->
                  let len p = p = b && a <> b in
                  let t = K.two (K.e ~b:(len x0) v1, K.e ~b:(len x1) v1) (K.e ~b:(len y0) v2, K.e ~b:(len y1) v2) in
                  as_period t a b
              | None -> None))
      | _ -> None)
  | _ -> None

(* r4-usbfs: the line features a transfer uses (tport.ml section 9; the
   port's class has them: the package's tokens +stuff +nrzi +lend +pair,
   port 1 in the mux packages; Bchip.pin_feat):
   - nrzi (x9 rel inv): an Nrzi period line's coding, with the line's idle
     level (idle_lvl) the level before a frame; a receive tracks every
     edge (rsy erise efall: the host's clock, USB 7.1.15.1);
   - stuff (x6): a frame that is one stuffed region (no readback, no
     characters, no lanes), value 1 (k ones, a 0) or none (k equal bits,
     the complement), after 1..7;
   - lend (x9 end, esel): a receive whose stream ends on ~until: the
     condition's net (the until's own, or a stable's base: the first read
     that sees it, not its length) ends the RX word;
   - pair (x9 pair): a send whose tx pin the program copies inverted to
     another pin (the copy pin from the port's aux, the clock net). *)
let copies : copy list ref = ref [] (* the program's (Barrel.compile_program) *)

let phys_of st (p : pin) = List.find_map (fun ((q : pin), ph) -> if q.pin_id = p.pin_id then Some ph else None) st.inst.pins

(* the copy that drives pin p *)
let copy_of st (p : pin) = match phys_of st p with Some ph -> List.find_opt (fun (c : copy) -> c.pin = ph) !copies | None -> None

let pair_copied st (l : line) =
  match l.tx with Some t -> (match phys_of st t with Some ph -> List.exists (fun (c : copy) -> c.from = ph && c.inverted) !copies | None -> false) | None -> false

let rec find_until (its : node list) =
  List.find_map
    (function
      | Stream { until = Some u; _ } -> Some u
      | Crc { over; _ } | Stuffed { over; _ } | Monitored { over; _ } | Arbitration { over; _ } | Chars { over; _ } -> find_until over
      | Branch (_, a, b) -> (match find_until a with Some u -> Some u | None -> find_until b)
      | _ -> None)
    its

let rec plain_items (its : node list) =
  List.for_all
    (function
      | Monitored _ | Arbitration _ | By_receiver _ | Chars _ | Stuffed _ -> false
      | Field { into = Some _; _ } | Stream { into = Some _; _ } -> false
      | Crc { over; _ } -> plain_items over
      | Branch (_, a, b) -> plain_items a && plain_items b
      | _ -> true)
    its

type lfeat = { l_mode : int; l_ext : (int * int) list; l_nrzi : bool; l_stuff : bool; l_lend : expr option; l_eop : expr option (* a receive's port ends words on this net (lend) *) }

let no_lfeat = { l_mode = 0; l_ext = []; l_nrzi = false; l_stuff = false; l_lend = None; l_eop = None }

(* the transfers on a line: (receive, hunt, items) *)
let line_uses st (line : line) =
  let l = ref [] in
  T.process_nodes st.inst.process (function
    | Send (l', its) when T.same_line l' line -> l := (false, None, its) :: !l
    | Receive (l', h, its) when T.same_line l' line -> l := (true, h, its) :: !l
    | _ -> ());
  List.rev !l

(* the stuff register of a frame that is one plain stuffed region *)
let stuff_reg (its : node list) =
  match its with
  | [ Stuffed { after; value; over; _ } ] when after >= 1 && after <= 7 && plain_items over -> (
      match value with
      | None -> Some Js_asic.Tport.(1 lor (1 lsl xs_eq) lor (after lsl xs_k))
      | Some { e = Const "1"; _ } -> Some (1 lor (after lsl Js_asic.Tport.xs_k))
      | Some _ -> None)
  | _ -> None

(* the net a stream's ~until ends on (the lend's esel): a stable's own
   held entry when its LUT is the base condition (one piece; bchip's net
   k is entry k's LUT, whatever its mode), else a plain entry; None past
   4 nets *)
let lend_net st (u : expr) =
  let base = match u.e with Stable (c, _) -> c | _ -> u in
  let ent () =
    let f = Cond_net.comb st.cn base in
    let a, b, lut = Cond_net.lut_of f in
    let own =
      match u.e with
      | Stable (c, len) -> (
          match Cond_net.stable st.cn c len with
          | Cond_net.Ent e ->
              let x = Cond_net.entry st.cn e in
              if x.lut = lut && Cond_net.same x.a a && Cond_net.same x.b b then Some e else None
          | _ -> None)
      | _ -> None
    in
    match own with Some e -> e | None -> Cond_net.plain st.cn f
  in
  match (try Some (ent ()) with Cond_net.Unsupported _ -> None) with
  | None -> None
  | Some e ->
      if (not (List.mem e st.cn.net)) && List.length st.cn.net < 4 then st.cn.net <- st.cn.net @ [ e ];
      (match List.find_index (( = ) e) st.cn.net with Some k when k < 4 -> Some k | _ -> None)

(* A line whose every transfer can take one configuration (USB: each
   frame one stuffed region, each receive a port hunt, one ~until): its
   features the same in all of them (a send's mode has the receive's rsy
   and hs, a receive without the stream the lend), so a machine pins the
   port (machine_pins) and no transfer reconfigures it. A receive without
   the stream that a short packet ends early waits for the next hunt. *)
type uline = { u_stuff : int option; u_lend : (expr * int) option; u_hs : bool }

let uniform st (line : line) port =
  let ft = lfeat port in
  let uses = line_uses st line in
  let nrzi = line.coding = Nrzi && ft.nrzi in
  let stuffs = List.map (fun (_, _, its) -> stuff_reg its) uses in
  let u_stuff = match stuffs with Some v :: rest when ft.stuff && List.for_all (( = ) (Some v)) rest -> Some v | _ -> None in
  let inner its = match its with [ Stuffed { over; _ } ] when u_stuff <> None -> over | _ -> its in
  let recvs = List.filter (fun (r, _, _) -> r) uses in
  let untils = List.filter_map (fun (_, _, its) -> find_until its) recvs in
  let u_lend =
    match untils with
    (* F2: only for a line that pins (u_stuff): lend_net takes a net *)
    | u :: rest when ft.lend && u_stuff <> None && List.for_all (fun u' -> u' == u || (try u' = u with Invalid_argument _ -> false)) rest -> Option.map (fun k -> (u, k)) (lend_net st u)
    | _ -> None
  in
  let u_hs =
    ft.hs && !use_hs && recvs <> []
    && List.for_all (fun (_, h, its) -> match h with Some h -> (match first_item its with Some (Chars _) -> false | _ -> true) && hw_hunt_ok ~nrzi line h (inner its) | None -> false) recvs
  in
  if uses = [] || u_stuff = None then None else Some { u_stuff; u_lend; u_hs }

let line_feats st (line : line) ~recv ~continuing its port =
  let ft = lfeat port in
  let period = match line.timing with Period _ -> true | _ -> false in
  let one = period && lanes line = 1 in
  let nrzi = one && line.coding = Nrzi && ft.nrzi in
  let pair = one && ft.pair && pair_copied st line in
  let un = if one && (nrzi || pair || ft.stuff) then uniform st line port else None in
  let stuff = match un with Some u -> u.u_stuff | None -> if ft.stuff && one && not continuing then stuff_reg its else None in
  let lend =
    match un with
    | Some u -> u.u_lend
    (* F2: lend only on a line-coded transfer (nrzi or the port's
       stuffing): elsewhere a ~until stays the software end it was (its
       net would be one more condition entry: ethernet's rx) *)
    | None -> if not (recv && one && ft.lend && (nrzi || stuff <> None)) then None else Option.bind (find_until its) (fun u -> Option.map (fun k -> (u, k)) (lend_net st u))
  in
  (* the stream this transfer's lend ends: its own ~until only *)
  let l_lend = match (lend, find_until its) with Some (u, _), Some u' when recv && (u == u' || (try u = u' with Invalid_argument _ -> false)) -> Some u' | _ -> None in
  let xl =
    (if nrzi then 3 else 0)
    lor (match lend with Some (_, k) -> (1 lsl Js_asic.Tport.xl_end) lor (k lsl Js_asic.Tport.xl_esel) | None -> 0)
    lor (if pair then 1 lsl Js_asic.Tport.xl_pair else 0)
    (* r4-ahead: the machine's receive-ahead port: a lend end keeps the queue *)
    lor match (!ahead, lend) with Some a, Some _ when a.ah_port = port -> 1 lsl Js_asic.Tport.xl_keep | _ -> 0
  in
  let rsy = nrzi && (recv || un <> None) in
  {
    l_mode =
      (if nrzi && line.idle <> Low then Pm.idle_lvl else 0)
      lor (if rsy then Pm.rsy lor Pm.erise lor Pm.efall else 0)
      lor (match un with Some { u_hs = true; _ } -> Pm.hs | _ -> 0);
    l_ext = (match stuff with Some v -> [ (Pm.x_stuff, v) ] | None -> []) @ if xl <> 0 then [ (Pm.x_line, xl) ] else [];
    l_nrzi = nrzi;
    l_stuff = stuff <> None;
    l_lend;
    l_eop = (match lend with Some (u, _) when recv -> Some u | _ -> None);
  }
(* /r4-usbfs *)

(* ---- F2 line ---- *)
(* An instance's pins (chip pin numbers, [phys_index]) of the lines that
   could take a line feature: one-lane period lines with NRZI coding or a
   stuffed region in a transfer (Barrel.compile_program's [line_pins]) *)
let line_candidates (inst : instance) =
  let acc = ref [] in
  let pin_of (p : pin) = List.find_map (fun ((q : pin), ph) -> if q.pin_id = p.pin_id then Some (phys_index ph) else None) inst.pins in
  let rec stuffed (its : node list) = List.exists (fun n -> (match n with Stuffed _ -> true | _ -> false) || List.exists stuffed (T.arms n)) its in
  let add (l : line) its =
    let period = match l.timing with Period _ -> true | _ -> false in
    if period && lanes l = 1 && (l.coding = Nrzi || stuffed its) then
      List.iter (fun p -> match Option.bind p pin_of with Some k when k >= 0 && not (List.mem k !acc) -> acc := !acc @ [ k ] | _ -> ()) [ l.tx; l.rx ]
  in
  T.process_nodes inst.process (function Send (l, its) | Receive (l, _, its) -> add l its | _ -> ());
  !acc
(* ---- end F2 ---- *)

(* Shared clocks: the process's clock-out data ports by clock pin; each
   port's peers are the others on its pin (jtag: tap and scan; qspi: spi
   tx, spi rx, quad). The chip merges their clock nets (bchip's pin driver
   1 + j or 3), which is right only while one of them clocks at a time. *)
let ck_peers (inst : instance) pins =
  let port (p : pin) = match Hashtbl.find_opt pins p.pin_id with Some n when n >= 0 -> Some n | _ -> None in
  let by = Hashtbl.create 4 in
  let add (l : line) ~recv =
    match l.timing with
    | Clocked { clock; _ } when !clock_out -> (
        match (port clock, (try port (line_pin l ~recv) with T.Unsupported _ -> None)) with
        | Some cp, Some dp when (port_feat dp).co ->
            let ds = Option.value ~default:[] (Hashtbl.find_opt by cp) in
            if not (List.mem dp ds) then Hashtbl.replace by cp (ds @ [ dp ])
        | _ -> ())
    | _ -> ()
  in
  T.process_nodes inst.process (function Send (l, _) -> add l ~recv:false | Receive (l, _, _) -> add l ~recv:true | _ -> ());
  Hashtbl.fold (fun _ ds acc -> List.map (fun d -> (d, List.filter (( <> ) d) ds)) ds @ acc) by []
  |> List.filter (fun (_, o) -> o <> [])

(* r4-i2c: the data ports with clock-out somewhere in the process. A
   configuration of one at an unknown state (a transaction's start) sets
   co (x1) even when it does not use it: else the boot's (the first
   configuration's) co stays on, and a target on the same port drives
   SCL (i2c: the controller's line first, then the target's clocked_by). *)
let co_ports (inst : instance) pins =
  let port (p : pin) = match Hashtbl.find_opt pins p.pin_id with Some n when n >= 0 -> Some n | _ -> None in
  let acc = ref [] in
  let add (l : line) ~recv =
    match l.timing with
    | Clocked { clock; _ } when !clock_out -> (
        match (port clock, (try port (line_pin l ~recv) with T.Unsupported _ -> None)) with
        | Some _, Some dp when (port_feat dp).co -> if not (List.mem dp !acc) then acc := dp :: !acc
        | _ -> ())
    | _ -> ()
  in
  T.process_nodes inst.process (function Send (l, _) -> add l ~recv:false | Receive (l, _, _) -> add l ~recv:true | _ -> ());
  !acc

(* An open-drain clock pin with clock-out is driven by the clock net from
   its data port (bchip's pin driver), not by its own port: a [drive] of
   it is that port's co (x1): low = co on (the clock rests low), released
   = co off. Only where the clock rests low (cpol 0). *)
let co_clocks (inst : instance) pins =
  let port (p : pin) = match Hashtbl.find_opt pins p.pin_id with Some n when n >= 0 -> Some n | _ -> None in
  let acc = ref [] in
  let add (l : line) ~recv =
    match l.timing with
    | Clocked { clock; sample; idle = cidle; _ } when !clock_out && clock.kind = Open_drain && cidle = Low -> (
        match (port clock, (try port (line_pin l ~recv) with T.Unsupported _ -> None)) with
        | Some _, Some dp when (port_feat dp).co && not (List.mem_assoc clock.pin_id !acc) ->
            let cpha = sample <> Rise in
            acc := (clock.pin_id, (dp, 1 lor (if cpha then 4 else 0) lor 8)) :: !acc
        | _ -> ())
    | _ -> ()
  in
  T.process_nodes inst.process (function Send (l, _) -> add l ~recv:false | Receive (l, _, _) -> add l ~recv:true | _ -> ());
  !acc

let ours_tail : int option ref = ref None (* r4-ps2: the port of a receive just lowered that ends in our bits *)
let drive_pcfgs : B.op list ref = ref [] (* the co PCFGs of drives: they stay in place (the setup hoist) *)
(* /r4-i2c *)

(* A transfer on [port] whose clock pin other data ports share: unless it
   goes on from a transfer on the same port, each peer is stopped (a
   receive it may have left running) and waited for (PCFG to no register
   blocks while the port is busy), so the pin's clock is the new port's
   alone from its first edge. *)
let hand_over st port ~continuing =
  match List.assoc_opt port st.ck_peers with
  | Some peers when not (continuing && st.last_port = Some port) ->
      List.iter
        (fun q ->
          stop_rx st q;
          emit st (Pcfg { p = q; reg = 3; sub = Pm.x_wait; b = R 0 }))
        peers
  | _ -> ()

(* r4-h3fix: the steps after a send start after its last bit's read
   (proto.mli, End), but the thread goes on once the send's last item is
   queued, up to two items before that. A fresh transfer on another port,
   or a drive of another pin, right after a send (only a run between) so
   waits for the send's port to go idle (PCFG to no register), once per
   send: its first edge then comes after the send's end, not during it
   (the port's last phase after the read, b, late: SNES's latch, b = 1). *)
let send_waited : xfer option ref = ref None

let wait_send_end st ~port ~cport =
  match (st.last_line, st.last_port) with
  | Some (_, x0), Some p0 when (not x0.x_recv) && p0 <> port && Some p0 <> cport && not (match !send_waited with Some x -> x == x0 | None -> false) ->
      send_waited := Some x0;
      (* r4-tvfix (bug M): a receive left running on p0 since (sd's
         response, its repeating RX word) is never idle: stop it first
         (bug A's class), else the PCFG blocks for ever *)
      stop_rx st p0;
      emit st (Pcfg { p = p0; reg = 3; sub = Pm.x_wait; b = R 0 });
      Some p0
  | _ -> None
(* /r4-h3fix *)

let rec transfer ?tab st name (line : line) ~recv (hunt_ : hunt option) (its : node list) =
  let code0 = List.length st.c.rev (* r4-i2c *) in
  let mode, p, sample = line_mode line in
  let continuing = match st.last_line with Some (l, x) when T.same_line l line && x.x_mode = mode -> Some x | _ -> None in
  (* r4-h3e2: a receive that continues a send's grid on our clock, its
     clock driven by the send's port (clock-out) and its rx pin's port
     without one: on the send's port, reading rx through a net (rnet; the
     send's configuration has it too: rx_via_tx), so it queues behind the
     send and the clock goes on. On the rx pin's own port it started at
     once, reading the send's own bits, and its clock port's words never
     reached the clock pin, which the chip routes from the send's port
     (endat's position after the mode command). *)
  let rx_tx = recv && continuing <> None && rx_via_tx st line && (match continuing with Some x -> st.last_port = Some x.x_port | None -> false) in
  (* /r4-h3e2 *)
  (* lx-clock: ~release_at_edge: a transfer that goes on with the line takes the edge as its own *)
  (match !rae_wait with Some p when continuing <> None && st.last_port = Some p -> rae_wait := None | Some _ -> rae_flush st | None -> ());
  (* /lx-clock *)
  (* r3-a: the held level of the send this one continues: not needed *)
  (match (st.held, continuing) with
  | Some (_, _, x0, _), Some x' when x0 == x' && not recv -> st.held <- None
  | _ -> flush_held st);
  (* /r3-a *)
  let x =
    match continuing with
    | Some x -> x
    | None ->
        st.acc <- [];
        let x =
          { x_name = name; x_mode = mode; x_p = p; x_sample = sample; x_recv = recv; x_trace = []; x_flush = []; x_port = -1; x_tail = 0; x_from = []; x_in = List.map (fun (s, g) -> (s, List.rev g)) st.pend; x_armed = None (* r3-a *); x_wake = None (* r3-b2 *); x_soft_first = 16 }
        in
        (* r3-b2: configured before the wait for its edge *)
        (match !wake_next with Some d when recv -> x.x_wake <- Some d | _ -> ());
        wake_next := None;
        (* /r3-b2 *)
        st.xfers <- x :: st.xfers;
        x
  in
  (* a gap ends here (continuing: its work is in the trace) *)
  st.pend <- [];
  st.cur <- Some x;
  let taking = if recv then [] else takes st its in
  List.iter (fun ch -> emit st (Chk { ch = chan_ix st ch; sub = Mark })) taking;
  (match line.timing with
  | Pulses { zero; one; read } -> pulses_transfer st line ~recv ~continuing:(continuing <> None) zero one read its
  | _ ->
      let port = port_of st line ~recv:(recv && not rx_tx) (* r4-h3e2 *) in
      x.x_port <- port;
      rx_self_end := List.filter (( <> ) port) !rx_self_end (* r4-h3e2: new items *);
      inverted_ok line ~hunt:(hunt_ <> None) (* lx-alpha *);
      let chars = recv && match first_item its with Some (Chars _) -> true | _ -> false in
      let conf, cconf = line_conf st line ~recv:(recv && not rx_tx) ~chars ~readback:(rx_tx || ((not recv) && (reads_back its || rx_via_tx st line))) (* r4-h3e2: rx_tx *) in
      (* r4-lowerfix (rev-lower 5): the tick from the table's phases, not
         the synthetic period's (its x16 with the raw lengths in 12 bits) *)
      let conf =
        match tab with
        | Some (a, b, ext) ->
            let pa, pb, tick =
              match Rm.tick_for [ a; b ] with
              | Some (0, _) -> (a, b, [])
              | Some (k, u) -> (Rm.in_ticks u a, Rm.in_ticks u b, [ (Pm.x_tick, k) ])
              | None -> unsupported "a bit phase over %d x 256 cycles" Rm.phase_max
            in
            { conf with pa; pb; ext = List.filter (fun (x, _) -> x <> Pm.x_tick) conf.ext @ tick @ ext }
        | None -> conf
      in
      (* r4-usbfs *)
      let lf = if tab = None then line_feats st line ~recv ~continuing:(continuing <> None) its port else no_lfeat in
      let conf = { conf with mode = conf.mode lor lf.l_mode; ext = conf.ext @ lf.l_ext } in
      (* the hunt's first read: inside the region the port stuffs *)
      let hits = match its with [ Stuffed { over; _ } ] when lf.l_stuff -> over | _ -> its in
      (* /r4-usbfs *)
      let hw_hunt = match hunt_ with Some h -> recv && continuing = None && (not chars) && (port_feat port).hs && hw_hunt_ok ~nrzi:lf.l_nrzi line h hits | None -> false in
      let conf = if hw_hunt then { conf with mode = conf.mode lor Pm.hs } else conf in
      let cport = match (line.timing, cconf) with Clocked { clock; _ }, Some _ -> let cp = pin_no st clock in note_port st line cp; Some cp | _ -> None in
      (* a receive left running here: stopped, unless this receive goes on with it *)
      (* r3-a: armed by the machine: it goes on *)
      let armed_here = recv && continuing = None && hunt_ = None && (match List.assoc_opt port st.armed with Some n -> List.assoc_opt port st.rxq = Some n && List.mem port st.rx_open | None -> false) in
      if armed_here then x.x_armed <- List.assoc_opt port st.armed;
      (* /r3-a *)
      if not (recv && (continuing <> None || armed_here || !ah_pre (* r4-ahead *))) then stop_rx st port;
      (* r4-fuzz2: a fresh transfer on another port stops a receive left
         running (its repeating RX word overran during a long send);
         the machine's armed ports stay, as at a wait (stop_open), and the
         hunt queued ahead (r4-ahead) *)
      if continuing = None then List.iter (fun p -> if p <> port && not (List.mem_assoc p st.armed || ah_kept p) then stop_rx st p) st.rx_open;
      let skip = runtime_regs line ~port ~cport in
      configure ~skip st port conf;
      (match (cport, cconf) with Some cp, Some (c, _) -> configure ~skip st cp c | _ -> ());
      (* lx-clock: line ~de: the DE port, as the data port's timer (idle low) *)
      let de_port =
        match line.de with
        | None -> None
        | Some _ when recv ->
            let rec drives = function
              | By_receiver _ :: _ -> true
              | (Crc { over; _ } | Stuffed { over; _ } | Chars { over; _ } | Monitored { over; _ } | Arbitration { over; _ } | Feed { over; _ } | Coded { over; _ }) :: r -> drives over || drives r
              | Branch (_, a, b) :: r -> drives a || drives b || drives r
              | _ :: r -> drives r
              | [] -> false
            in
            if drives its then unsupported "barrel: line ~de: a receive with bits this side drives (by_receiver): the DE port would have to follow the receive's words (not lowered)";
            None
        | Some dp ->
            (match line.timing with
            | Period _ when not (runtime_period line) -> ()
            | _ -> unsupported "barrel: line ~de on a line not timed by a constant period: the DE port mirrors the data port's words on its own timer (period lines only)");
            let rec bad = function
              | (Stuffed _ | Arbitration _ | Raw _ | Sym _ | Coded _) :: _ -> true
              | (Crc { over; _ } | Chars { over; _ } | Monitored { over; _ } | Feed { over; _ } | By_receiver over) :: r -> bad over || bad r
              | Branch (_, a, b) :: r -> bad a || bad b || bad r
              | _ :: r -> bad r
              | [] -> false
            in
            if bad its || lanes line > 1 || line.coding <> Nrz then
              unsupported "barrel: line ~de with stuffing, arbitration, cells, symbols, a line code or lanes (their words are not the port items the DE port mirrors)";
            let pde = pin_no st dp in
            note_port st line pde;
            if pde = port then unsupported "barrel: line ~de on the tx pin";
            configure st pde { mode = Pm.idle_drv; pa = conf.pa; pb = conf.pb; ext = List.filter (fun (k, _) -> k = Pm.x_tick) conf.ext };
            Some pde
      in
      (* /lx-clock *)
      (* r3-a: not when the machine's start set them (pinned) *)
      if continuing = None && not (match List.assoc_opt port st.pin_setup with Some l -> T.same_line l line && cport = None | None -> false) then line_setup st port ~cport line;
      (* /r3-a *)
      (* after the new port's own configuration, which the peer's tail overlaps *)
      hand_over st port ~continuing:(continuing <> None);
      (* r4-h3fix: a fresh transfer on another port starts after the send before it *)
      if continuing = None then ignore (wait_send_end st ~port ~cport);
      (* /r4-h3fix *)
      let ckr =
        match cconf with
        | Some (_, w) ->
            let r = alloc st in
            emit st (Ldi { rd = r; imm = w });
            r
        | None -> 0
      in
      (* lx-clock: clocked ~read (a receive): its code from here *)
      let rd_lead =
        match (line.timing, cport) with
        | Clocked { read = Some _; _ }, Some _ when recv ->
            if continuing <> None || armed_here || hunt_ <> None || List.exists (function By_receiver _ -> true | _ -> false) its then unsupported "barrel: clocked ~read: a receive that goes on with the line, is armed, hunts or has bits this side drives (not lowered)";
            Some st.c.rev
        | _ -> None
      in
      (* /lx-clock *)
      (* lx-clock: line ~de: its registers *)
      (match de_port with
      | Some pde ->
          let ones = alloc st in
          emit st (Ldi { rd = ones; imm = 0xFFFF });
          let zeros = if reads_back its then (let z = alloc st in emit st (Ldi { rd = z; imm = 0 }); z) else -1 in
          de_cur := Some (pde, ones, zeros)
      | None -> de_cur := None);
      (* /lx-clock *)
      (* r4-usbfs: flags left by the port's last use (an RX item that ran
         on: over) would end the lend stream or take the ~else_ *)
      if recv && (lf.l_stuff || lf.l_lend <> None) && continuing = None then (
        let t = alloc st in
        emit st (Pstat { r = t; p = port });
        release st t;
        match lf.l_eop with Some u -> eop_latch := Some (port, u) | None -> ());
      (* /r4-usbfs *)
      let nrzi =
        if line.coding = Nrzi && not lf.l_nrzi then (
          let r = alloc ~low:true st in
          (* r3-de: a fresh receive starts from the level read just before
             its first bit (proto.mli coding; the interpreter's level at the
             step's start): RDP *)
          if recv && continuing = None then (
            emit st (Rdp { rd = r; p = port });
            (* 0 / 1 -> 0 / 0xFFFF: C := bit 0, r := 0 - 0 - C *)
            emit st (Alu { f = SHR; rd = r; ra = r; b = I 1; aux = 0 });
            emit st (Alu { f = SUBC; rd = r; ra = r; b = R r; aux = 0 }))
          else if continuing <> None then
            (* r4-fuzz2: a transfer that continues the grid carries the
               level on (proto.mli Grid): the one the transfer before kept *)
            emit st (Ld { rd = r; off = nrzi_word st port })
          else (* /r3-de *)
          emit st (Ldi { rd = r; imm = (if line.idle = Low then 0 else 0xFFFF) });
          Some r)
        else None
      in
      let fr =
        { line; port; recv; lsb = line.bit_order = Lsb_first; mon = false; arb = false; oe = not recv; crcs = []; pars = []; pending = []; pend_skip = 0; soft = None;
          soft_regs = []; chars = None; char_bits = []; nrzi; last_out = false; lost = None; lost2 = []; stuff = None; preclk = 0; hunted = 0; bitwise = false; ck_ahead = 0; cport; ckr;
          rxn = (if recv && (continuing <> None || armed_here (* r3-a *)) then List.assoc_opt port st.rxq else None); keep = false; seg0 = 0 (* r3-de *) }
      in
      (* r4-skip: run-time counts worked out before the frame (on our clock
         without clock-out and no hunt: after its first clock, below) *)
      let rt_here = recv && continuing = None && rt_plain fr && has_rt_field its && not (hunt_ <> None && hw_hunt) in
      let rt_after = rt_here && hunt_ = None && cport <> None in
      if rt_here && not rt_after then rt_prepare st fr its;
      (match hunt_ with Some h when recv && continuing = None -> if hw_hunt then hunt_hw st fr h ~p ~next_read:(next_read_after hits h.pattern.width) else hunt st fr h | _ -> ());
      (* r4-skip: a run-time count read on our clock without clock-out: the
         whole frame bit by bit from its first read (rt_field_rx) *)
      if rt_after then (
        rx_item st fr 1;
        fr.bitwise <- true;
        (* the first bit's clock, then the counts during that bit *)
        clock_item st fr (N 1);
        fr.ck_ahead <- 1;
        rt_prepare st fr its);
      (* r4-usbfs: a new frame: an EOP flagged before it is another's (after
         the hunt's items: they are due by the SYNC's end) *)
      (match lf.l_eop with Some _ when recv && continuing = None -> store_word st (latch_id port) 0 (Wi 0) | _ -> ());
      (* r3-de: a fresh receive with resync starts at once, its first bit
         from the step (proto.mli Grid; the interpreter's c_seen = now): the
         port's rsy would hold an RX word from idle for the next edge (hard
         sync; the edge a wait just took is gone), so a release
         segment goes first, and the RX word follows it, not idle *)
      (match line.timing with
      | Period { resync = Some _; _ } when recv && continuing = None && hunt_ = None && not chars ->
          (* next to the RX item (rx_item), as long as an op's distance
             (8 cycles at 1 slot): the item must follow by its end *)
          let u = port_tick st port in
          fr.seg0 <- (Rm.resync_seg + u - 1) / u
      | _ -> ());
      (* /r3-de *)
      (* a send's start: a delay (ADDT, AT) so the port starts once the
         first 16 bits are queued (fixed up below, or dropped) *)
      let lead =
        if (not recv) && continuing = None && not !lx_no_lead (* lx-timing *) then (
          let a = B.Addt { b = I 0; base = 1 } and at = B.At { p = port } in
          emit st a;
          emit st at;
          event_ev st Ev_at 0;
          (* lx-clock: line ~de: its first word at the same T (after the
             event: Barrel_time takes the op before the AT as the ADDT) *)
          (match de_port with
          | Some pde ->
              let dat = B.At { p = pde } in
              emit st dat;
              de_ats := (at, dat) :: !de_ats
          | None -> ());
          (* /lx-clock *)
          Some (a, at))
        else None
      in
      co_byrx := recv && List.exists (function By_receiver _ -> true | _ -> false) its (* r3-c *);
      reads_follow := false (* r4-skip *);
      if (not recv) && continuing = None then presend_prepare st fr its;
      (* r4-usbfs *)
      hw_stuff_port := if lf.l_stuff then Some port else None;
      hw_lend := Option.map (fun u -> (port, u)) lf.l_lend;
      item_cont := [];
      hw_line_on := lf.l_ext <> [] || lf.l_mode <> 0;
      Fun.protect ~finally:(fun () -> hw_stuff_port := None; hw_lend := None; hw_line_on := false) @@ fun () ->
      (* /r4-usbfs *)
      items st fr ~sending:(not recv) its;
      presend_release st (* r4-skip *);
      co_byrx := false (* r3-c *);
      flush_pack st;
      flush_pending st fr;
      flush_skip st fr;
      flush_pack st;
      (* after the flushes: the delay covers the ops they add too *)
      (match lead with Some (a, at) -> fix_lead st x a at | None -> ());
      (* lx-clock: clocked ~read: its one RX word (one IN) not repeating and
         last (on its own timer a repeat would re-arm on the next edge of
         the clock's next words; no underrun at its end) *)
      (match rd_lead with
      | Some mark ->
          let rec since acc l = if l == mark then acc else match l with i :: r -> since (i :: acc) r | [] -> acc in
          let prog = since [] st.c.rev in
          let rxs = List.filter_map (function C.Op (Out { p; f; _ } as o) when p = port && f.keep && not f.tx -> Some o | _ -> None) prog in
          let ins = List.filter (function C.Op (In { p; _ }) -> p = port | _ -> false) prog in
          (match rxs with
          | [ (Out { p; r; n; f; msb } as o0) ] when List.length ins = 1 ->
              let o1 = B.Out { p; r; n; f = { f with rep = false; last = true }; msb } in
              if List.memq o0 st.timed_ops then st.timed_ops <- o1 :: st.timed_ops;
              st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
              st.c.rev <- List.map (function C.Op o when o == o0 -> C.Op o1 | i -> i) st.c.rev;
              st.rxq <- List.remove_assoc port st.rxq
          | _ -> unsupported "barrel: clocked ~read: a receive of one port word (16 bits) only (not lowered)")
      | None -> ());
      (* /lx-clock *)
      (* the lost-arbitration handler: the frame as a receive *)
      (match fr.lost with
      | Some l ->
          let after = label st in
          emit st (Jmp { target = after });
          let save = st.acc and cur = st.cur in
          st.cur <- None;
          place st l;
          rewinds st;
          (* r3-c: the lost word is already a repeating RX word (tport:
             arbitration), so the first read takes it with no new item (a
             new one could not be queued while that word is in its last
             bit and its result held: the handler hung, the word repeated,
             overrun); right when the loss is in the frame's first word *)
          let first_n =
            let rec go seen = function
              | C.Op (On { target; _ }) :: _ when target = l -> seen
              | C.Op (Out { p; n = N k; f; _ }) :: rest when p = port && f.arb -> go (Some k) rest
              | _ :: rest -> go seen rest
              | [] -> None
            in
            go None st.c.rev
          in
          (* /r3-c *)
          let handler first_n drop =
            let fr2 = { fr with recv = true; oe = false; mon = false; arb = false; pending = []; pend_skip = 0; soft = None; chars = None; char_bits = []; crcs = []; pars = []; lost = None; lost2 = []; rxn = first_n } in
            let rec as_recv = function
              | Arbitration { won; over } ->
                  (* r4-B: from the region's second word: its first item's bits as sent *)
                  let over = match (drop, over) with Some d, x :: rest when x == d -> rest | _ -> over in
                  Arbitration { won; over = List.map as_recv over }
              | Stream s -> Stream { s with words = s.words }
              | n -> n
            in
            in_sub st (fun () -> with_cat st "lost arbitration (the frame again as a receive)" (fun () -> items st fr2 ~sending:false (List.map as_recv its)));
            flush_skip st fr2;
            emit st (Pabort { p = port })
          in
          handler first_n None;
          (* r4-B: the handlers of a loss in a later word *)
          List.iter
            (fun (l1, n1, first) ->
              emit st (Jmp { target = after });
              place st l1;
              rewinds st;
              handler (Some n1) (Some first))
            fr.lost2;
          (* /r4-B *)
          st.acc <- save;
          st.cur <- cur;
          place st after
      | None -> ());
      (* the end: a send's last item has last (no underrun), else a held level *)
      if not recv then (
        let rec mark = function
          | C.Op (Out o as o0) :: rest when o.p = port ->
              let o1 = B.Out { o with f = { o.f with last = true } } in
              st.timed_ops <- o1 :: st.timed_ops;
              st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
              Some (C.Op o1 :: rest)
          | C.Op (Outc o as o0) :: rest when o.p = port ->
              let o1 = B.Outc { o with f = { o.f with last = true } } in
              st.timed_ops <- o1 :: st.timed_ops;
              st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
              Some (C.Op o1 :: rest)
          | (C.Op (Out o) as c) :: rest when Some o.p = cport -> Option.map (fun r -> c :: r) (mark rest)
          (* a checked region's end (drain_checked): its IN and OFF; the
             word before them may be the last (else, on a timer line, the
             port would underrun after it, and the sticky flag would set
             off a handler still armed) *)
          | (C.Op (In _ as o) as c) :: rest when List.memq o st.drain_ins -> Option.map (fun r -> c :: r) (mark rest)
          | (C.Op (On _ as o) as c) :: rest when List.memq o st.drain_ins -> Option.map (fun r -> c :: r) (mark rest) (* r4-B *)
          (* r3-a: the send's reads of its own words (keep): the last OUT
             before them may be the last; else a held level (DRV) would
             take the item ahead from the next send's first item *)
          | (C.Op (In { p; _ }) as c) :: rest when p = port && !use_last_seg -> Option.map (fun r -> c :: r) (mark rest)
          (* /r3-a *)
          | (C.Op (Off _) as c) :: rest -> Option.map (fun r -> c :: r) (mark rest)
          (* r3-a: a run-time skip loop that ends the send: its OUT has
             last (each pass's: a late pass idles the pin, as the skip's
             bits do, with no flag), and so has the item before it (no
             pass) *)
          | C.Lab l :: rest when !use_last_seg && List.exists (fun (_, dn, o) -> dn = l && (match o with B.Out { p; _ } -> p = port | _ -> false)) st.skip_loops -> (
              let lp, _, lo = List.find (fun (_, dn, _) -> dn = l) st.skip_loops in
              let rec body acc = function
                | C.Lab l' :: r when l' = lp -> Some (List.rev (C.Lab l' :: acc), r)
                | i :: r -> body (i :: acc) r
                | [] -> None
              in
              match body [] rest with
              | Some (loop, before) when List.exists (function C.Op o -> o == lo | _ -> false) loop ->
                  let lo1 = match lo with B.Out o -> B.Out { o with f = { o.f with last = true } } | o -> o in
                  st.timed_ops <- lo1 :: st.timed_ops;
                  st.attr <- (lo1, (match List.assq_opt lo st.attr with Some c -> c | None -> st.cat)) :: st.attr;
                  let loop = List.map (function C.Op o when o == lo -> C.Op lo1 | i -> i) loop in
                  Option.map (fun r -> (C.Lab l :: loop) @ r) (mark before)
              | _ -> None)
          (* /r3-a *)
          (* past ops of other ports and labels nothing jumps to *)
          | (C.Op o as c) :: rest when (not (B.jumps o)) && not (touches o) -> Option.map (fun r -> c :: r) (mark rest)
          | (C.Lab l as c) :: rest when not (List.mem l (Lazy.force targets)) -> Option.map (fun r -> c :: r) (mark rest)
          | _ -> None
        and touches (o : B.op) =
          match o with
          | Out { p; _ } | In { p; _ } | At { p } | Drv { p; _ } | Pcfg { p; _ } | Pabort { p } | Outc { p; _ } | Inc { p; _ } | Pstat { p; _ } | Rdp { p; _ } -> p = port
          | Call _ | Ret | Done | Fail _ | On _ | Off _ -> true
          | _ -> false
        and targets = lazy (List.filter_map (function C.Op o -> C.target o | C.Lab _ -> None) st.c.rev) in
        match mark st.c.rev with
        | Some rev -> st.c.rev <- rev
        (* r3-a: held until the next step shows whether the line goes on *)
        | None when !use_defer_held -> st.held <- Some (port, (if line.tx = None then 2 else level_code (wire_idle line) (* lx-alpha *)), x, 0)
        (* /r3-a *)
        | None -> emit st (Drv { p = port; level = (if line.tx = None then 2 else level_code (wire_idle line) (* lx-alpha *)) }))
      else (
        (* r4-ps2: a receive whose last item is ours (by_receiver: ps2's
           ACK) leaves no RX word open: the port idles after it; a STOP at
           the next wait would cut the ACK off before its bit *)
        let rec last_ours = function
          | C.Op (Out { p; f; _ }) :: _ when p = port -> f.tx && (not f.rep) && not f.keep
          | C.Op (In { p; _ } | Pabort { p } | Pcfg { p; _ } | Drv { p; _ } | At { p } | Outc { p; _ } | Inc { p; _ }) :: _ when p = port -> false
          | C.Op o :: rest when not (B.jumps o) -> last_ours rest
          | _ -> false
        in
        let ends_ours = match List.rev its with By_receiver _ :: _ -> true | _ -> false in
        if ends_ours || last_ours st.c.rev then (
          st.rx_open <- List.filter (( <> ) port) st.rx_open;
          st.rxq <- List.remove_assoc port st.rxq;
          (* its last items (one per branch arm: i2c's ACK or NACK) have
             last: the port idles after them with no underrun *)
          let n = List.length st.c.rev - code0 in
          let rec mark k = function
            | rest when k <= 0 -> rest
            | C.Op (Out ({ p; f; _ } as o) as o0) :: rest when p = port && f.tx && (not f.keep) && not f.rep ->
                let o1 = B.Out { o with f = { f with last = true } } in
                st.timed_ops <- o1 :: st.timed_ops;
                st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
                C.Op o1 :: mark (k - 1) rest
            | C.Op (Out { p; _ } | In { p; _ } | Pabort { p } | Pcfg { p; _ } | Drv { p; _ } | At { p } | Outc { p; _ } | Inc { p; _ }) :: _ as rest when p = port -> rest
            | x :: rest -> x :: mark (k - 1) rest
            | [] -> []
          in
          st.c.rev <- mark n st.c.rev;
          ours_tail := Some port)
        else (
        (* lx-data: a receive that ends with our ACK (its last item: no
           RX item queued after it) leaves nothing running: no PABORT at
           the end, the pin rests at the ACK's level (as the interpreter's) *)
        if not (fr.rxn = None && !lx_ack_end) then
        if not (List.mem port st.rx_open) then st.rx_open <- port :: st.rx_open;
        st.rxq <- (match fr.rxn with Some n -> (port, n) :: List.remove_assoc port st.rxq | None -> List.remove_assoc port st.rxq));
        (* /r4-ps2 *)
        lx_ack_end := false;
        (* r3-c: on our clock the receive's clock stops at its end (a late
           next item is a pause, tport section 3): its last RX item, read by
           one IN after it in straight code, does not repeat (a repeat would
           clock a word nobody reads: an overrun while the thread is slow;
           a label between them may be a loop's) *)
        if x.x_mode = Tours && cport = None then (
          let rec find ins = function
            | C.Op (Out { p; r; n; f; msb } as o0) :: _ when p = port && f.keep && f.rep && (not f.tx) && ins = 1 -> Some (B.Out { p; r; n; f = { f with rep = false }; msb }, o0)
            | C.Op (In { p; _ } | Inc { p; _ }) :: rest when p = port -> find (ins + 1) rest
            | C.Op o :: rest when plain o || (match o with Push _ | Pop _ -> true | _ -> false) -> find ins rest
            | C.Op (Out { p; _ } | Pcfg { p; _ }) :: rest when p <> port -> find ins rest
            | C.Lab _ :: rest when ins = 0 -> find ins rest (* the stream's end, after its read *)
            | _ -> None
          in
          match find 0 st.c.rev with
          | Some (o1, o0) ->
              st.c.rev <- List.map (function C.Op o' when o' == o0 -> C.Op o1 | i -> i) st.c.rev;
              if List.memq o0 st.timed_ops then st.timed_ops <- o1 :: st.timed_ops;
              st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
              st.rxq <- List.remove_assoc port st.rxq;
              rx_self_end := port :: List.filter (( <> ) port) !rx_self_end (* r4-h3e2 *);
              (* r4-lowerfix: and it is not left open: the port ends it,
                 its clock's last phase included (the interpreter's bit);
                 a STOP at a goto cut that phase short (a mode-0 read's
                 last SCK high: 7 cycles for 20) *)
              st.rx_open <- List.filter (( <> ) port) st.rx_open
          | None -> ())
        (* /r3-c *));
      (* r3-c: a send under an armed ~on: not through yet ([open_sends]) *)
      if (not recv) && st.ons > 0 then open_sends := port :: List.filter (( <> ) port) !open_sends;
      (* /r3-c *)
      if cport <> None then release st ckr;
      (* lx-clock: ~release_at_edge: the last bit driven by this side *)
      (match line.timing with
      | Clocked_by { release_at_edge = true; _ } ->
          let last_driven = match List.rev its with By_receiver _ :: _ -> recv | _ :: _ -> not recv | [] -> false in
          if last_driven then (
            (if recv then
               (* the driven word behind the last RX word, before its IN (a
                  pending item is taken at the word's last read, and starts at
                  the change edge after it); that RX word not repeating (a
                  repeat would take the edge) *)
               (* [ack OUT; its LDI rd; plain ops; the IN; ...]: the LDI and
                  the OUT go before the IN; the ops between, after it, see
                  what they saw if they do not read rd, or the IN wrote rd *)
               let rec mid rd acc = function
                 | C.Op (In { p = pi; r = ir; _ } as o_in) :: rest when pi = port ->
                     let ok o = ir = rd || not (List.mem rd (B.effects o).r) in
                     if List.for_all (function C.Op o -> ok o | C.Lab _ -> false) acc then Some (List.rev acc, o_in, rest) else None
                 | C.Op o :: rest when plain o -> mid rd (C.Op o :: acc) rest
                 | _ -> None
               in
               let rec fix = function
                 | C.Op (Out { p = q; r = rr; n = rn; f = g; msb } as o0) :: r when q = port && g.keep && not g.tx ->
                     let o1 = B.Out { p = q; r = rr; n = rn; f = { g with rep = false }; msb } in
                     if List.memq o0 st.timed_ops then st.timed_ops <- o1 :: st.timed_ops;
                     st.attr <- (o1, (match List.assq_opt o0 st.attr with Some c -> c | None -> st.cat)) :: st.attr;
                     Some (C.Op o1 :: r)
                 | (C.Op o as c) :: r when plain o || (match o with Out { p = q; _ } | Pcfg { p = q; _ } -> q <> port | _ -> false) -> Option.map (fun r -> c :: r) (fix r)
                 | _ -> None
               in
               let refuse () = unsupported "barrel: ~release_at_edge: the driven last bits must be one constant word right after one RX word of their own (not lowered)" in
               match st.c.rev with
               | C.Op (Out { p; f; _ } as o_ack) :: C.Op (Ldi { rd; _ } as ldi) :: rest when p = port && f.tx && not f.keep -> (
                   match mid rd [] rest with
                   | Some (between, o_in, rest) -> (
                       match fix rest with
                       | Some rest' ->
                           (* last: it ends the port's run (no underrun at the edge) *)
                           let o_ack1 = match o_ack with B.Out o -> B.Out { o with f = { o.f with last = true } } | o -> o in
                           if List.memq o_ack st.timed_ops then st.timed_ops <- o_ack1 :: st.timed_ops;
                           st.attr <- (o_ack1, (match List.assq_opt o_ack st.attr with Some c -> c | None -> st.cat)) :: st.attr;
                           st.c.rev <- between @ (C.Op o_in :: C.Op o_ack1 :: C.Op ldi :: rest');
                           st.rxq <- List.remove_assoc port st.rxq
                       | None -> refuse ())
                   | None -> refuse ())
               | _ -> refuse ());
            rae_wait := Some port)
      | _ -> ());
      (* lx-clock *)
      (match !de_cur with
      | Some (_, ones, zeros) ->
          release st ones;
          if zeros >= 0 then release st zeros;
          de_cur := None
      | None -> ());
      (* /lx-clock *)
      (* r4-fuzz2: the level kept for a transfer that continues the grid *)
      (match nrzi with Some r -> emit st (St { rd = r; off = nrzi_word st port }); release st r | None -> ()));
  List.iter (fun ch -> emit st (Chk { ch = chan_ix st ch; sub = Commit })) taking;
  st.cur <- None;
  (* r4-h3e2: a send's frame may still run (open_tx) *)
  (if not recv then match Hashtbl.find_opt st.pins (line_pin line ~recv:false).pin_id with Some p when p >= 0 -> open_tx := p :: List.filter (( <> ) p) !open_tx | _ -> ());
  (* /r4-h3e2 *)
  st.last_line <- Some (line, x);
  st.last_port <- (match line.timing with Pulses _ -> None | _ -> if rx_tx then Some x.x_port (* r4-h3e2 *) else Some (port_of st line ~recv));
  (* a gap starts: the ops since its last event (a held level) are its first *)
  st.pend <- [ (Jx x, List.map (fun o -> Gop o) st.acc) ]

and pulses_transfer st line ~recv ~continuing zero one read its =
  let read = match read with Some r -> time_min r | None -> first_diff zero one in
  let pin = if recv then (match line.rx with Some p -> p | None -> Option.get line.tx) else match line.tx with Some p -> p | None -> Option.get line.rx in
  let pn = pin_no st pin in
  note_port st line pn;
  (match st.cur with
  | Some x ->
      x.x_port <- pn;
      let last l = match List.rev l with (_, t) :: _ -> time_min t | [] -> 0 in
      if not recv then x.x_tail <- min (last zero) (last one)
  | None -> ());
  if not (recv && continuing) then stop_rx st pn;
  (* the port: a receive's 1-bit words start on the symbol's first edge (es) and read at [read];
     a send's reads (by_receiver) are 1-bit words after the start segment *)
  let first = match zero with (lv, _) :: _ -> lv | [] -> Low in
  let lv0, t0 = match one with (lv, t) :: _ -> (lv, time_min t) | [] -> (Low, 1) in
  let drives = match line.tx with Some t -> t.pin_id = pin.pin_id | None -> false in
  let mode = idle_mode line ~drives lor (if pin.kind = Open_drain then Pm.od else 0) lor if recv then Pm.es lor (if first = Low then Pm.efall else Pm.erise) else 0 in
  let pa, pb = if recv then (max 1 read, 1) else (max 1 (read - t0), max 1 (sym_len one - read)) in
  ignore lv0;
  (* phases over 4095 cycles (cec, ir_nec's receiver): the tick select *)
  (* lx-alpha: and the segments of the syms it sends *)
  let sym_segs = ref [] in
  List.iter (T.iter_node (function Sym { syms; _ } -> sym_segs := List.concat syms @ !sym_segs | _ -> ())) its;
  let pa, pb, ext =
    match Rm.tick_for (pa :: pb :: List.map (fun (_, t) -> time_min t) (zero @ one @ !sym_segs)) with
    | Some (0, _) -> (pa, pb, [])
    | Some (k, u) -> (Rm.in_ticks u pa, Rm.in_ticks u pb, [ (Pm.x_tick, k) ])
    | None -> unsupported "a pulse phase over %d x 256 cycles" Rm.phase_max
  in
  configure st pn { mode; pa; pb; ext };
  let fr =
    { line; port = pn; recv; lsb = line.bit_order = Lsb_first; mon = false; arb = false; oe = not recv; crcs = []; pars = []; pending = []; pend_skip = 0; soft = None;
      soft_regs = []; chars = None; char_bits = []; nrzi = None; last_out = false; lost = None; lost2 = []; stuff = None; preclk = 0; hunted = 0; bitwise = false; ck_ahead = 0; cport = None; ckr = 0;
      rxn = (if recv && continuing then List.assoc_opt pn st.rxq else None); keep = false; seg0 = 0 (* r3-de *) }
  in
  if recv then rx_item st fr 1;
  let s =
    if recv then soft_pulses_rx st fr ~pin ~zero ~one ~read ~answer:false
    else soft_pulses_tx st fr ~pin ~zero ~one
  in
  fr.soft <- Some s;
  let txp = line.tx and rxp = match line.rx with Some p -> Some p | None -> line.tx in
  pulses_byrx_ref :=
    (fun st fr l ->
      let s =
        (* r3-b2: our answer sends our symbols (was: a read of them) *)
        if fr.recv then soft_pulses_answer st ~pin:(Option.get (if txp <> None then txp else rxp)) ~zero ~one
        else soft_pulses_read st ~pin:(Option.get (if rxp <> None then rxp else txp)) ~one ~read
      in
      let outer = fr.soft in
      fr.soft <- Some s;
      (* r3-b2: our answer in a receive: the RX item (1-bit words on each
         fall, mode es) stops first, else it takes the falls we answer
         (overrun) and holds the answer's segment behind its word; re-armed
         after, for the reads that may follow *)
      let rearm = fr.recv && fr.rxn <> None in
      if rearm then (
        emit st (Pabort { p = fr.port });
        fr.rxn <- None);
      (* /r3-b2 *)
      (* the receiver drives these bits (as By_receiver on other lines) *)
      let oe = fr.oe in
      if fr.recv then fr.oe <- true;
      items st fr ~sending:fr.recv l;
      fr.oe <- oe;
      if rearm then rx_item st fr 1;
      (* /r3-b2 *)
      fr.soft <- outer;
      List.iter (release st) (List.sort_uniq compare s.s_regs));
  items st fr ~sending:(not recv) its;
  fr.soft <- None;
  List.iter (release st) (List.sort_uniq compare s.s_regs);
  if recv then (
    if not (List.mem pn st.rx_open) then st.rx_open <- pn :: st.rx_open;
    st.rxq <- (match fr.rxn with Some n -> (pn, n) :: List.remove_assoc pn st.rxq | None -> List.remove_assoc pn st.rxq))
  else if
    (* r3-a: the last segment marked last, when it is the idle level *)
    not
      (let rest_lv = if pin.kind = Open_drain then [ Released; High ] else [ line.idle ] in
       let ends l = match List.rev l with (lv, _) :: _ -> List.mem lv rest_lv | [] -> false in
       !use_last_seg && ends zero && ends one && pulse_last_call st s ~pin ~zero ~one)
    (* /r3-a *)
  then
    (* the end: a held idle level (no underrun) *)
    emit st (Drv { p = pn; level = (if pin.kind = Open_drain then 2 else level_code line.idle) })

(* ---------------- Steps ---------------- *)

let rec scope_lines acc (n : node) =
  let acc = match n with Send (l, _) | Receive (l, _, _) -> (match l.timing with Pulses _ -> acc | _ -> if List.mem (line_key l) acc then acc else line_key l :: acc) | _ -> acc in
  List.fold_left (List.fold_left scope_lines) acc (T.arms n)

(* The receive split (study section 6): a branch on the first bit of a
   field just read from their clock (MSB first, in its register) decides
   after that bit. The field's RX item becomes two (1 bit, then n - 1
   repeating): IN 1, the test, and the other bits are read in each arm
   (after a send's first word on the line; split_flush). With its own tx
   pin, the line's tx port gets a released n-bit word queued with them
   (configured for the send), so a send in an arm starts right after the
   field. *)
let use_split = ref (flag "JS_BARREL_SPLIT" true)

(* The ports every transfer in [body] configures the same way (no hunt,
   no run-time lengths, no pulses, no clock port), with that configuration *)
let use_pin = ref (flag "JS_BARREL_PIN" true)

(* r3-a: machine_pins' second result: the pinned ports' run-time setups *)
let machine_setups : (int * line) list ref = ref []
(* /r3-a *)

(* r3-a: pulse lines (their segment configuration, or the line-code
   table's), lines with run-time lengths from params only (the lengths
   then set once, at the machine's start: [machine_setups]) and our clock
   lines are pinned too; a port's setup is the same only on one line *)
let use_pin_more = ref (flag "JS_BARREL_PIN_MORE" true)

(* an expression fixed while a transaction runs (params, constants) *)
let rec param_only (x : expr) = (match x.e with Reg ((Var | Result), _, _) -> false | _ -> true) && List.for_all param_only (T.sub_exprs x)

(* pulses_transfer's configuration of the port it uses *)
let pulse_conf st (line : line) ~recv zero one read =
  let read = match read with Some r -> time_min r | None -> first_diff zero one in
  let pin = if recv then (match line.rx with Some p -> p | None -> Option.get line.tx) else match line.tx with Some p -> p | None -> Option.get line.rx in
  let pn = pin_no st pin in
  let first = match zero with (lv, _) :: _ -> lv | [] -> Low in
  let t0 = match one with (_, t) :: _ -> time_min t | [] -> 1 in
  let drives = match line.tx with Some t -> t.pin_id = pin.pin_id | None -> false in
  let mode = idle_mode line ~drives lor (if pin.kind = Open_drain then Pm.od else 0) lor if recv then Pm.es lor (if first = Low then Pm.efall else Pm.erise) else 0 in
  let pa, pb = if recv then (max 1 read, 1) else (max 1 (read - t0), max 1 (sym_len one - read)) in
  match Rm.tick_for (pa :: pb :: List.map (fun (_, t) -> time_min t) (zero @ one)) with
  | Some (0, _) -> Some (pn, { mode; pa; pb; ext = [] })
  | Some (k, u) -> Some (pn, { mode; pa = Rm.in_ticks u pa; pb = Rm.in_ticks u pb; ext = [ (Pm.x_tick, k) ] })
  | None -> None
(* /r3-a *)

let machine_pins st (body : node list) =
  let seen = Hashtbl.create 8 in
  let bad p = Hashtbl.replace seen p None in
  let note p c = match Hashtbl.find_opt seen p with None -> Hashtbl.replace seen p (Some c) | Some (Some c') when c' = c -> () | Some _ -> bad p in
  (* r3-a: the line each port's run-time lengths come from *)
  let rt_line = Hashtbl.create 8 in
  (* /r3-a *)
  let rec walk (n : node) =
    (match n with
    | Send (line, its) | Receive (line, _, its) -> (
        let recv, hunt = match n with Receive (_, h, _) -> (true, h) | _ -> (false, None) in
        (* r3-a: a pulse send through the line-code table: its period line *)
        let line, tab =
          match (n, pulse_table line) with
          | Send (_, its), Some (l, tab) when !use_pin_more && (match line.tx with Some p -> (port_feat (pin_no st p)).code | None -> false) && not (has_sym its) (* lx-alpha *) -> (l, Some tab)
          | _ -> (line, None)
        in
        (* /r3-a *)
        match line.timing with
        (* r3-a *)
        | Pulses { zero; one; read } when !use_pin_more -> (
            let used = if recv then (match line.rx with Some p -> p | None -> Option.get line.tx) else match line.tx with Some p -> p | None -> Option.get line.rx in
            List.iter (fun (pin : pin) -> if pin.pin_id <> used.pin_id then bad (pin_no st pin)) (Option.to_list line.tx @ Option.to_list line.rx);
            match pulse_conf st line ~recv zero one read with Some (pn, c) when not (match n with Send (_, its) -> has_sym its | _ -> false) (* lx-alpha *) -> note pn c | _ -> bad (pin_no st used))
        (* /r3-a *)
        | Pulses _ -> List.iter (fun (pin : pin) -> bad (pin_no st pin)) (Option.to_list line.tx @ Option.to_list line.rx)
        | _ ->
            let port = port_of st line ~recv in
            let chars = recv && match first_item its with Some (Chars _) -> true | _ -> false in
            let conf, cconf = line_conf st line ~recv ~chars ~readback:((not recv) && (reads_back its || rx_via_tx st line (* r4-h3e2 *))) in
            (* r3-a: the table's phases and registers, as transfer sets them *)
            (* r4-lowerfix (rev-lower 5): the tick from the table's phases, not
         the synthetic period's (its x16 with the raw lengths in 12 bits) *)
      let conf =
        match tab with
        | Some (a, b, ext) ->
            let pa, pb, tick =
              match Rm.tick_for [ a; b ] with
              | Some (0, _) -> (a, b, [])
              | Some (k, u) -> (Rm.in_ticks u a, Rm.in_ticks u b, [ (Pm.x_tick, k) ])
              | None -> unsupported "a bit phase over %d x 256 cycles" Rm.phase_max
            in
            { conf with pa; pb; ext = List.filter (fun (x, _) -> x <> Pm.x_tick) conf.ext @ tick @ ext }
        | None -> conf
      in
            (* /r3-a *)
            (match line.timing with Clocked { clock; _ } -> bad (pin_no st clock) | _ -> ());
            (* r3-a: run-time lengths from params: the configuration without
               them (configure's skip), the line's setup at the start *)
            let rt = runtime_regs line ~port ~cport:None in
            let rt_ok =
              !use_pin_more && rt <> [] && cconf = None
              && List.for_all param_only (List.concat_map T.time_exprs (T.timing_times line.timing))
              && match Hashtbl.find_opt rt_line port with Some l -> T.same_line l line | None -> Hashtbl.replace rt_line port line; true
            in
            let conf = if rt_ok then { conf with pa = (if List.mem (port, 1) rt then -1 else conf.pa); pb = (if List.mem (port, 2) rt then -1 else conf.pb) } else conf in
            if rt = [] && Hashtbl.mem rt_line port then bad port;
            (* /r3-a *)
            (* r4-usbfs: the line features, as transfer adds them; a line
               of one configuration (uniform) pins with its hunts *)
            let lf = if tab = None then line_feats st line ~recv ~continuing:false its port else no_lfeat in
            let conf = { conf with mode = conf.mode lor lf.l_mode; ext = conf.ext @ lf.l_ext } in
            let hunt = if lf.l_mode land Pm.hs <> 0 then None else hunt in
            (* /r4-usbfs *)
            if hunt <> None || cconf <> None || (rt <> [] && not rt_ok) then bad port else note port conf)
    | _ -> ());
    List.iter (List.iter walk) (T.arms n)
  in
  if not !use_pin then []
  else (
    List.iter walk body;
    (* r3-a: the setups of the pinned ports with run-time lengths *)
    machine_setups := Hashtbl.fold (fun p l acc -> match Hashtbl.find_opt seen p with Some (Some _) -> (p, l) :: acc | _ -> acc) rt_line [] |> List.sort compare;
    (* /r3-a *)
    Hashtbl.fold (fun p c acc -> match c with Some c -> (p, c) :: acc | None -> acc) seen [] |> List.sort compare)

(* r3-b1: the split's first word is 3 bits, not 1: tport takes no item
   while a keep word is in its last bit (the result needs the buffer),
   and a 1-bit word is in it from its start, so the rest's item queued
   behind a 1-bit word blocked until the IN after it took the result: the
   thread hung and the port underran (spi_read, spi_write, spi_pair).
   Behind a 3-bit word it goes in during the first two bits (behind 2,
   by the end of bit 0: late after a wait at 16 cycles to the first
   edge); the decision comes 2 bits later (the reply's first bit is n - 3
   bits after it). *)
let split_first = 3
(* /r3-b1 *)

let split_item p n (ipre : B.op list) =
  match List.rev ipre with
  | (B.Out { p = q; n = N k; f; _ } as o) :: _ when q = p && k = n && f.keep && f.rep && not f.tx -> Some o
  | _ -> None

let split_point st (c : expr) =
  if not !use_split then None
  else
    match (c.e, st.last_line, st.c.rev, st.split) with
    | Select ({ e = Reg (_, _, id); width }, h, l), Some (line, x), C.Op (In { r; p; n = N n; _ }) :: _, None
      when h = l && h = n - 1 && n > split_first && width = n && line.bit_order = Msb_first && line.coding = Nrz && x.x_recv && x.x_mode = Ttheirs && st.acc = []
           && home st id 0 = Hreg r -> (
        match x.x_trace with
        | Ev { kind = Ev_in; bits; pre } :: Ev { kind = Ev_item; bits = ib; pre = ipre } :: _
          when bits = n && ib = n && (match List.rev pre with B.In i :: _ -> i.r = r | _ -> false) && split_item p n ipre <> None ->
            Some { sx = x; sline = line; sp = p; sr = r; rest = n - split_first }
        | _ -> None)
    | _ -> None

let split_apply st s =
  match (st.c.rev, s.sx.x_trace) with
  | C.Op (In i as o0) :: rest, Ev e :: Ev ie :: tr ->
      let item = Option.get (split_item s.sp (s.rest + split_first) ie.pre) in
      let o1 = B.In { i with n = N split_first } in
      let i1 = B.Out { p = s.sp; r = 0; n = N split_first; f = B.rx_flags; msb = false } in
      let i2 = B.Out { p = s.sp; r = 0; n = N s.rest; f = { B.rx_flags with rep = true }; msb = false } in
      (* the tx port's released word, configured as the line's send *)
      let tx_ops =
        match s.sline.tx with
        | Some t
          when (match s.sline.rx with Some r -> r.pin_id <> t.pin_id | None -> false)
               && !use_pcfgi
               &&
               let conf, _ = line_conf st s.sline ~recv:false ~chars:false ~readback:false in
               match List.assoc_opt (pin_no st t) st.pinned with Some c -> c = conf | None -> true ->
            let tp = pin_no st t in
            note_port st s.sline tp;
            let conf, _ = line_conf st s.sline ~recv:false ~chars:false ~readback:false in
            let cfg reg sub v = B.Pcfg { p = tp; reg; sub; b = I v } in
            let ops =
              (match List.assoc_opt tp st.pconf with
              | Some c when c = conf -> []
              | _ -> [ cfg 0 0 conf.mode; cfg 1 0 conf.pa; cfg 2 0 conf.pb ] @ List.map (fun (k, v) -> cfg 3 k v) conf.ext)
              @ [ B.Out { p = tp; r = 0; n = N (s.rest + split_first); f = { B.no_flags with last = true }; msb = false } ]
            in
            st.pconf <- (tp, conf) :: List.remove_assoc tp st.pconf;
            ops
        | _ -> []
      in
      (* r3-b1: the RX word first: after a wait (CS) the first clock edge
         may come soon (16 cycles in spi_read); the tx port's word next,
         before that edge too; the rest's item by the end of bit 0 *)
      let news = (i1 :: tx_ops) @ [ i2 ] in
      (* /r3-b1 *)
      let rec swap = function
        | C.Op o :: r when o == item -> List.rev_map (fun o -> C.Op o) news @ r
        | x :: r -> x :: swap r
        | [] -> assert false
      in
      st.c.rev <- C.Op o1 :: swap rest;
      List.iter
        (fun o ->
          st.timed_ops <- o :: st.timed_ops;
          st.attr <- (o, (match List.assq_opt (if o == o1 then o0 else item) st.attr with Some c -> c | None -> st.cat)) :: st.attr)
        (o1 :: news);
      st.rxq <- (s.sp, s.rest) :: List.remove_assoc s.sp st.rxq;
      let pre = List.rev (o1 :: List.tl (List.rev e.pre)) in
      let ipre = List.concat_map (fun o -> if o == item then i1 :: tx_ops else [ o ]) ie.pre in
      s.sx.x_trace <-
        Ev { kind = Ev_skip; bits = s.rest; pre = [] }
        :: Ev { e with bits = split_first; pre }
        :: Ev { kind = Ev_item; bits = s.rest; pre = [ i2 ] }
        :: Ev { ie with bits = split_first; pre = ipre }
        :: tr
  | _ -> assert false

(* the translation-validation certificate's hook (compile/barrel_cert.ml):
   a machine's state labels and ~on handler labels as it is lowered *)
let on_machine : (st -> node -> (int * int) list -> int list -> unit) ref = ref (fun _ _ _ _ -> ())

(* r3-a: the armed receive ports of a machine (st.armed): every transfer
   in it on the port is a receive of one line and configuration (pinned)
   whose words all have one size: a character frame of a field (8 or 16
   bits), or one field of <= 16 bits; no hunt, no pulses; the machine has
   no wait or hold (an item armed through one would take bits the
   reference does not) and no ~on *)
let use_armed = ref (flag "JS_BARREL_ARMED" true)

let armed_size (line : line) (its : node list) =
  match line.timing with
  | Pulses _ -> None
  (* r4-lowerfix (rev-lower 3): not a line we clock: an RX item armed
     ahead clocks the line itself (clock-out, or a clock port's words)
     where the reference has no receive running *)
  | Clocked _ -> None
  | _ when line.coding <> Nrz || lanes line > 1 -> None
  | _ -> (
      match its with
      | [ Chars { parity; stop; data = 8; over = [ Field { x; bits = None; into = None; order = None } ]; _ } ] when x.width = 8 || x.width = 16 -> Some (1 + 8 + (if parity <> None then 1 else 0) + stop)
      | [ Field { x; bits = None; into = None; order = None } ] when x.width <= 16 -> Some x.width
      | _ -> None)

let machine_armed st pins (body : node list) =
  let seen = Hashtbl.create 4 and ok = ref true in
  let pin_no st (p : pin) = match Hashtbl.find_opt st.pins p.pin_id with Some n when n >= 0 -> n | _ -> raise (T.Unsupported "no port") in
  let rec walk (n : node) =
    (match n with
    | Wait _ | Hold _ | Machine _ -> ok := false
    | Send (line, _) -> List.iter (fun (q : pin) -> match pin_no st q with p -> Hashtbl.replace seen p None | exception T.Unsupported _ -> ()) (Option.to_list line.tx @ Option.to_list line.rx)
    | Receive (line, h, its) -> (
        let p = try Some (pin_no st (line_pin line ~recv:true)) with T.Unsupported _ -> None in
        match p with
        | Some p -> (
            let n = if h = None then armed_size line its else None in
            match (Hashtbl.find_opt seen p, n) with
            | None, Some n -> Hashtbl.replace seen p (Some n)
            | Some (Some m), Some n when m = n -> ()
            | _ -> Hashtbl.replace seen p None)
        | None -> ())
    | _ -> ());
    List.iter (List.iter walk) (T.arms n)
  in
  List.iter walk body;
  if not (!use_armed && !ok) then []
  else Hashtbl.fold (fun p n acc -> match n with Some n when List.mem_assoc p pins -> (p, n) :: acc | _ -> acc) seen [] |> List.sort compare

(* r4-arm: a state's own armed shape (spi_target's Write: receive 8 bits,
   push, goto Write): one plain same-size receive on a pinned port, no
   other transfer on that port, no wait or hold, and a goto to itself.
   Its RX item is armed at the state's entry and stays armed through the
   passes (its goto to itself jumps past the arm, the receive starts with
   its IN); a goto elsewhere stops it. Only where the machine-wide armed
   ports (machine_armed: none under an ~on) do not take the port. *)
let use_self_arm = ref (flag "JS_BARREL_SELF_ARM" true)

let state_self_armed st s (body : node list) =
  let rx = Hashtbl.create 4 and tx = ref [] and ok = ref true and self = ref false in
  (* r4-lowerfix (rev-lower 3): a pop before the receive may block with
     the item armed (taking bits the reference does not) *)
  let popped = ref false in
  let pin_no st (p : pin) = match Hashtbl.find_opt st.pins p.pin_id with Some n when n >= 0 -> n | _ -> raise (T.Unsupported "no port") in
  let rec walk (n : node) =
    (match n with
    | Wait _ | Hold _ | Machine _ -> ok := false
    | Pop _ -> popped := true
    | Receive _ when !popped -> ok := false
    | Goto s' when s' = s -> self := true
    | Send (line, _) -> List.iter (fun (q : pin) -> match pin_no st q with p -> tx := p :: !tx | exception T.Unsupported _ -> ()) (Option.to_list line.tx @ Option.to_list line.rx)
    | Receive (line, h, its) -> (
        match (try Some (pin_no st (line_pin line ~recv:true)) with T.Unsupported _ -> None) with
        | Some p -> Hashtbl.replace rx p ((if h = None then armed_size line its else None) :: Option.value ~default:[] (Hashtbl.find_opt rx p))
        | None -> ())
    | _ -> ());
    List.iter (List.iter walk) (T.arms n)
  in
  List.iter walk body;
  if not (!ok && !self) then []
  else
    Hashtbl.fold
      (fun p l acc ->
        match l with
        | [ Some n ] when List.mem_assoc p st.pinned && (not (List.mem p !tx)) && not (List.mem_assoc p st.armed) -> (p, n) :: acc
        | _ -> acc)
      rx []
    |> List.sort compare

(* bug A (TV): a receive's repeating RX word left current is never idle
   (a PCFG after it blocks for ever) and overruns when nothing reads it:
   stopped before a goto (the state's entry knows no receive open), a
   wait or hold, and the transaction's end (its ports idle); the
   machine's armed ports stay *)
let stop_open st =
  (* r4-ahead: the hunt queued ahead goes on through waits and holds *)
  List.iter (fun p -> if not (List.mem_assoc p st.armed || ah_kept p) then stop_rx st p) st.rx_open

(* r4-ahead: the machine's receive-ahead ([ahead], tport.ml section 10) *)

(* a hunt site: the wait for the edge that starts a packet (a timeout
   whose steps jump), the hold that times the grid, the hunted receive *)
let ah_site (a : ah) (l : node list) =
  match l with
  | Wait ({ e = Falls p | Rises p; _ }, Some (Cycles _), None, else_) :: rest when ah_jumps else_ && (match a.ah_line.rx with Some q -> q.pin_id = p.pin_id | None -> false) -> (
      match (match rest with Hold (Cycles _) :: r -> r | r -> r) with
      | Receive (l', Some { pattern; within = None; _ }, _) :: _ -> T.same_line l' a.ah_line && const_value pattern = Some a.ah_hp
      | _ -> false)
  | _ -> false

let ah_entry_of s = List.assoc_opt s !ah_entry

(* every path of [l] reaches a hunt site through steps that leave the
   port alone (an A_armed state's) *)
let rec ah_reach ~want (a : ah) (l : node list) =
  ah_site a l
  ||
  match l with
  | (Assign _ | Push _ | Pop _) :: r -> ah_reach ~want a r
  | Branch (_, x, y) :: r -> ah_reach ~want a (x @ r) && ah_reach ~want a (y @ r)
  | Goto s :: _ -> want s
  | _ -> false

(* after a receive: its hunt queued behind the EOP serves (a goto to an
   A_eop state, or the EOP wait here, A_armed after it) *)
let ah_useful (a : ah) (rest : node list) =
  match rest with
  | Goto s :: _ -> ah_entry_of s = Some A_eop
  | Wait (c, Some (Cycles _), None, else_) :: _ -> same_expr c a.ah_u && ah_jumps else_
  | _ -> false

(* The line and the states' entries. A state's entry: A_eop if every goto
   to it follows a hunted receive on the line (not the start, not an ~on
   target); A_armed if every path of it reaches a hunt site (the largest
   such set); else idle (the port stopped). *)
let ah_setup st ~start ~(on : int list) (states : (int * node list) list) =
  ahead := None;
  ah_entry := [];
  ah_state := None;
  let rxs = ref [] in
  List.iter (fun (_, b) -> List.iter (T.iter_node (function Receive (l, h, its) -> rxs := (l, h, its) :: !rxs | _ -> ())) b) states;
  match !rxs with
  | (l0, Some h0, _) :: _ when lanes l0 = 1 && (match l0.timing with Period _ -> true | _ -> false) && l0.rx <> None && const_value h0.pattern <> None -> (
      let hp = Option.get (const_value h0.pattern) in
      let same = List.for_all (fun (l, h, _) -> T.same_line l l0 && match h with Some { pattern; within = None; _ } -> const_value pattern = Some hp | _ -> false) !rxs in
      let port = port_of st l0 ~recv:true in
      let ft = lfeat port in
      let w = h0.pattern.width in
      let inner its = match its with [ Stuffed { over; _ } ] -> over | _ -> its in
      let n1s = List.sort_uniq compare (List.map (fun (_, _, its) -> next_read_after (inner its) w) !rxs) in
      match (same, ft.ahead && ft.lend && ft.hs, n1s) with
      | true, true, [ n1 ] -> (
          match uniform st l0 port with
          | Some { u_hs = true; u_lend = Some (u, _); _ } ->
              let pat = int_of_string ("0b" ^ hp) in
              let rev v = List.fold_left (fun a i -> if v land (1 lsl i) <> 0 then a lor (1 lsl (w - 1 - i)) else a) 0 (List.init w Fun.id) in
              let wire = if l0.bit_order = Lsb_first then rev pat else pat in
              let a = { ah_port = port; ah_line = l0; ah_hp = hp; ah_pat = wire; ah_w = w; ah_n1 = (match n1 with Some m when m <> w -> Some m | _ -> None); ah_u = u } in
              let want = Hashtbl.create 8 in
              List.iter (fun (s, _) -> Hashtbl.replace want s (not (List.mem s on))) states;
              let get s = try Hashtbl.find want s with Not_found -> false in
              let changed = ref true in
              while !changed do
                changed := false;
                List.iter (fun (s, b) -> if get s && not (ah_reach ~want:get a b) then (Hashtbl.replace want s false; changed := true)) states
              done;
              (* the gotos to each state, and those right after a hunted receive *)
              let all = Hashtbl.create 8 and after = Hashtbl.create 8 in
              let bump t s = Hashtbl.replace t s (1 + try Hashtbl.find t s with Not_found -> 0) in
              let rec lists (l : node list) =
                let rec scan = function Receive (_, Some _, _) :: (Goto s :: _ as r) -> bump after s; scan r | _ :: r -> scan r | [] -> () in
                scan l;
                List.iter (fun n -> (match n with Goto s -> bump all s | _ -> ()); List.iter lists (T.arms n)) l
              in
              List.iter (fun (_, b) -> lists b) states;
              let cnt t s = try Hashtbl.find t s with Not_found -> 0 in
              let eop s = s <> start && (not (List.mem s on)) && cnt all s > 0 && cnt all s = cnt after s in
              let entries = List.filter_map (fun (s, _) -> if eop s then Some (s, A_eop) else if get s then Some (s, A_armed) else None) states in
              (* only where a hunt site is entered with the hunt queued *)
              if List.exists (fun (_, e) -> e = A_armed) entries then (
                ahead := Some a;
                ah_entry := entries)
          | _ -> ())
      | _ -> ())
  | _ -> ()

(* the hunt (and the RX item after it) queued: A_armed *)
let ah_arm ?(stop = true) st (a : ah) =
  if stop then stop_rx st a.ah_port;
  with_cat st "hunt (port)" (fun () ->
      let r = alloc st in
      emit st (Ldi { rd = r; imm = a.ah_pat });
      emit st (Out { p = a.ah_port; r; n = N a.ah_w; f = { B.rx_flags with rep = true }; msb = false });
      release st r;
      match a.ah_n1 with Some m -> emit st (Out { p = a.ah_port; r = 0; n = N m; f = { B.rx_flags with rep = true }; msb = false }) | None -> ());
  if not (List.mem a.ah_port st.rx_open) then st.rx_open <- a.ah_port :: st.rx_open;
  st.rxq <- List.remove_assoc a.ah_port st.rxq;
  ah_state := Some A_armed

(* a goto: the port as the target state's entry has it *)
let ah_goto st s =
  match !ahead with
  | None -> ()
  | Some a -> (
      match (!ah_state, ah_entry_of s) with
      | Some x, Some y when x = y -> ()
      | Some A_eop, Some A_armed -> ah_state := Some A_armed (* hunting already; the EOP unchecked *)
      | _, Some A_armed -> ah_arm st a
      | _, Some A_eop -> unsupported "barrel: receive-ahead: a goto to state %d without the packet's end queued (its receive's frame end not found)" s
      | _, None -> stop_rx st a.ah_port)
(* /r4-ahead *)

(* before a jump to a state: each armed port's item, as the states expect it *)
let rearm st =
  List.iter
    (fun (p, n) ->
      if not (List.assoc_opt p st.rxq = Some n && List.mem p st.rx_open) then (
        stop_rx st p;
        emit st (Out { p; r = 0; n = N n; f = { B.rx_flags with rep = true }; msb = false });
        st.rx_open <- p :: st.rx_open;
        st.rxq <- (p, n) :: List.remove_assoc p st.rxq))
    st.armed
(* /r3-a *)
(* r3-b1: pins rest when a transaction ends, however it ends (proto.mli,
   Pins; the reference's rest_all): a pin a [drive] moved that is no
   line's tx and no clock we drive goes back to its rest level, an output
   low, any other released. The DRVs for DONE and FAIL; set per
   instance by [lower]. *)
let rest_drvs : B.op list ref = ref []

let rest_of ?(skip = fun _ -> false) (inst : instance) pin_no =
  let lines = ref [] in
  T.process_nodes inst.process (function Send (l, _) | Receive (l, _, _) -> lines := l :: !lines | _ -> ());
  let ids (p : pin) = p.pin_id :: List.map (fun (q : pin) -> q.pin_id) (T.members p) in
  let busy =
    List.concat_map
      (fun (l : line) ->
        (match l.tx with Some t -> ids t | None -> []) @ match l.timing with Clocked { clock; _ } -> ids clock | _ -> [])
      !lines
  in
  let driven = Hashtbl.create 4 in
  T.process_nodes inst.process (function Drive (p, _) -> Hashtbl.replace driven p.pin_id p | _ -> ());
  Hashtbl.fold (fun id (p : pin) acc -> if List.mem id busy || skip p (* r4-usbfs: a pair's copy *) then acc else (id, p) :: acc) driven []
  |> List.sort compare
  |> List.filter_map (fun (_, (p : pin)) ->
         let port = pin_no p in
         if port < 0 then None else Some (B.Drv { p = port; level = (if p.kind = Output then 0 else 2) }))
(* /r3-b1 *)

(* r4-lowerfix: the transaction's end right after a send rests its other
   pins at the send's release, as a drive there (DRIVE_RELEASE): the rest
   DRVs wait for the send's port to go idle (the RTL rested them as the
   frame's last item was queued, ~190 cycles early on a 200-cycle frame) *)
let rest_after_send st =
  match !prev_send with
  | Some sp when !use_drive_release && sp >= 0 && !rest_drvs <> [] ->
      flush_held st;
      emit st (Pcfg { p = sp; reg = 3; sub = Pm.x_wait; b = R 0 });
      prev_send := None
  | _ -> ()

(* r4-t: at a hold's or wait's exit, its TIME for the next wait's
   ~elapsed ([el_next]); [el_start]: a wait's ~elapsed start register *)
(* r4-lowerfix (rev-lower 1): the exit TIME goes into a word of its own
   (home [anchor_id], never an IR register), not the var's first word:
   with one var for both waits (wait ~elapsed:e; wait ~elapsed:e) the
   first wait's own elapsed overwrote the second's start time there *)
let anchor_id = -1

let el_store ?r st =
  match !el_next with
  | Some id ->
      el_next := None;
      el_pre := Some id;
      (match r with
      | Some r -> store_word st anchor_id 0 (Wr (r, false))
      | None ->
          let r = alloc st in
          emit st (Time { rd = r });
          store_word st anchor_id 0 (Wr (r, true));
          release st r)
  | None -> ()

let el_start st id =
  match !el_pre with
  | Some i when i = id ->
      el_pre := None;
      owned st (load_word st anchor_id 0)
  | _ ->
      el_pre := None;
      let r = alloc st in
      emit st (Time { rd = r });
      r
(* /r4-t *)

(* r4-usbfs: a pin the program copies inverted from a pin of a pair port
   (that port's aux drives it): (the copy, the source pin's port) *)
let pair_of_copy st (q : pin) =
  match copy_of st q with
  | Some c when c.inverted -> (
      let sp = phys_index c.from in
      match List.find_opt (fun (_, ph) -> ph = c.from) st.inst.pins with
      | Some (p, _) when sp >= 0 && (lfeat sp).pair -> Some (p, sp)
      | _ -> None)
  | _ -> None

(* the pin's port is a pair port with an inverted copy *)
let pair_src st (p : pin) =
  match phys_of st p with
  | Some ph ->
      let sp = phys_index ph in
      if sp >= 0 && (lfeat sp).pair && List.exists (fun (c : copy) -> c.from = ph && c.inverted) !copies then Some sp else None
  | None -> None

(* the pair pin (and its port) of a drive of it or of its copy *)
let pair_head st (q : pin) = match pair_src st q with Some sp -> Some (q, sp) | None -> pair_of_copy st q

(* Drives of a pair pin and its copy, with constant holds between (USB's
   EOP: SE0 2 bits, J 1 bit, released), as the port's segments: one per
   group of drives, lasting the group's drives (a cycle each, as the
   reference's) and the holds after it; the copy's level is the pin's
   complement (aux), or with mon the pin's own; the last group a held
   segment. Consecutive drives take effect together (the reference moves
   the copy a cycle after the pin). None: not that shape (a hold too long
   for a segment). *)
let pair_chain st (p : pin) sp (l : node list) =
  let is_copy (q : pin) = match pair_of_copy st q with Some (s, _) -> s.pin_id = p.pin_id | None -> false in
  let rec take acc = function
    | (Drive (q, _) as n) :: r when q.pin_id = p.pin_id || is_copy q -> take (n :: acc) r
    | (Hold (Cycles _) as n) :: r -> take (n :: acc) r
    | r -> (List.rev acc, r)
  in
  let chain, rest = take [] l in
  (* trailing holds stay steps *)
  let rec trim c r = match List.rev c with (Hold _ as h) :: c' -> trim (List.rev c') (h :: r) | _ -> (c, r) in
  let chain, rest = trim chain rest in
  (* groups: (drives, the cycles until the next group) *)
  let rec groups acc cur hold = function
    | [] -> List.rev (match cur with [] -> acc | _ -> (List.rev cur, hold) :: acc)
    | Hold (Cycles n) :: r -> groups acc cur (hold + n) r
    | (Drive _ as d) :: r when hold > 0 && cur <> [] -> groups ((List.rev cur, hold) :: acc) [ d ] 0 r
    | (Drive _ as d) :: r -> groups acc (d :: cur) hold r
    | _ :: r -> groups acc cur hold r
  in
  let gs = groups [] [] 0 chain in
  let u = port_tick st sp in
  let dur (ds, h) = Rm.in_ticks u (List.length ds + h) in
  let n = List.length gs in
  if gs = [] || List.exists (fun (i, g) -> i < n - 1 && dur g > Rm.phase_max) (List.mapi (fun i g -> (i, g)) gs) then None
  else
    (* each group's levels: the pin, the copy (None: the copy follows) *)
    let pl = ref Released and cl = ref None in
    let segs =
      List.map
        (fun ((ds, _) as g) ->
          List.iter (function Drive (q, lv) -> if q.pin_id = p.pin_id then pl := lv else cl := (if lv = Released then None else Some lv) | _ -> ()) ds;
          let mon =
            match (!cl, !pl) with
            | None, _ -> false
            | Some c, (Low | High) when c = !pl -> true
            | Some c, Low when c = High -> false
            | Some c, High when c = Low -> false
            | Some _, _ -> unsupported "barrel: a drive of the copy of %s while %s is released (the pair drives the copy only with it)" p.pin_name p.pin_name
          in
          (!pl, mon, dur g))
        gs
    in
    Some (segs, rest)
(* /r4-usbfs *)

let rec steps st (l : node list) =
  match l with
  (* r4-usbfs: a pair pin's drives, or its copy's (pair_chain) *)
  | Drive (q, _) :: _ when pair_head st q <> None && (let p, sp = Option.get (pair_head st q) in pair_chain st p sp l <> None) -> (
      let p, sp = Option.get (pair_head st q) in
      match pair_chain st p sp l with
      | Some (segs, rest) ->
          with_cat st "waits and drives" (fun () ->
              let pn = pin_no st p in
              stop_rx st pn;
              (* r4-ahead: the next packet's hunt queued behind our EOP *)
              let arm = match !ahead with Some a when a.ah_port = pn && ah_reach ~want:(fun s -> ah_entry_of s = Some A_armed) a rest -> Some a | _ -> None in
              let n = List.length segs in
              List.iteri
                (fun i (lv, mon, d) ->
                  let last = i = n - 1 in
                  if last && (not mon) && arm <> None && lv = Released then (
                    (* released as a segment at the line's idle level: the
                       hunt's NRZI history after it (a DRV's level is 0) *)
                    let t = alloc st in
                    emit st (Ldi { rd = t; imm = 1 });
                    emit st (Out { p = pn; r = t; n = N 1; f = { B.no_flags with seg = true; keep = (Option.get arm).ah_line.idle <> Low; last = true }; msb = false });
                    release st t)
                  else if last && not mon then emit st (Drv { p = pn; level = level_code lv })
                  else (
                    let t = alloc st in
                    emit st (Ldi { rd = t; imm = (if last then 1 else d) land 0xFFF });
                    emit st (Out { p = pn; r = t; n = N 1; f = { B.no_flags with seg = true; tx = lv <> Released; keep = lv = High; mon; last }; msb = false });
                    release st t))
                segs;
              match arm with Some a -> ah_arm ~stop:false st a | None -> ());
          steps st rest
      | None -> assert false)
  (* a copy's drive alone: released is the copy again; a level, the
     complement of its pin's (the copy's own) *)
  | Drive (q, Released) :: rest when pair_of_copy st q <> None -> steps st rest
  (* /r4-usbfs *)
  (* r4-ahead: a hunt site with the hunt queued: the wait is for the hunt's
     word (rxv; its timeout later by the SYNC), no hold (the port's hunt
     times the grid), the receive takes the items queued *)
  | Wait (_, Some (Cycles n), None, else_) :: rest when (match !ahead with Some a -> !ah_state = Some A_armed && ah_site a l | None -> false) -> (
      let a = Option.get !ahead in
      with_cat st "waits and drives" (fun () ->
          st.last_line <- None;
          let bit = match a.ah_line.timing with Period { bit = Cycles b; _ } -> b | _ -> 1 in
          let ok = label st in
          long_timer st (n + (16 * bit)) ~src:(B.src_port a.ah_port 1) ~ok;
          fork st (fun () -> steps st else_) (fun () -> ());
          place st ok;
          el_store st;
          st.pend <- []);
      match (match rest with Hold (Cycles _) :: r -> r | r -> r) with
      | rx :: tail ->
          ah_pre := true;
          ah_rx st rx ~hook:(ah_useful a tail);
          steps st tail
      | [] -> assert false)
  (* the EOP wait with the hunt queued behind the EOP: the lend's word
     (rxv), its lost flag (the latch's, or now), then the hunt's next item *)
  | Wait (c, Some (Cycles n), None, else_) :: rest when !ah_state = Some A_eop && (match !ahead with Some a -> same_expr c a.ah_u | None -> false) && ah_jumps else_ ->
      let a = Option.get !ahead in
      let p = a.ah_port in
      st.last_line <- None;
      ignore n;
      with_cat st "line end (lend)" (fun () ->
          let ok = label st in
          (* the EOP's word was taken at the frame's end (ah_rx): it ended
             on the net (lost: the latch's, or now) or the packet went on *)
          let r = alloc st in
          let w = load_word st (latch_id p) 0 in
          let s, _ = reg_of st w in
          emit st (Pstat { r; p });
          alu st OR r r (R s);
          release_w st w;
          (* C := bit 3 (lost) *)
          alu st SHR r r (I 4);
          release st r;
          emit st (B { cc = C; target = ok });
          fork st
            (fun () ->
              stop_rx st p;
              steps st else_)
            (fun () -> ());
          place st ok;
          store_word st (latch_id p) 0 (Wi 0);
          ah_state := Some A_armed;
          el_store st;
          st.pend <- []);
      steps st rest
  | (Receive (l', Some _, _) as rx) :: tail when (match !ahead with Some a -> T.same_line l' a.ah_line && (!ah_state <> None || ah_useful a tail) | None -> false) ->
      ah_rx st rx ~hook:(ah_useful (Option.get !ahead) tail);
      steps st tail
  (* /r4-ahead *)
  (* r3-b2: a wait for the edge that starts a receive (wait (falls rx);
     receive l ..): the receive's port is configured before the wait (its
     pin is an input: nothing else uses the port), so its first item is
     the first op after the wait; Barrel_time times it from the edge *)
  | (Wait (c, _, None, _) as w) :: (Receive (line, None, its) as rx) :: tail when Rm.wake_budget c line its <> None ->
      let port = port_of st line ~recv:true in
      let conf, _ = line_conf st line ~recv:true ~chars:false ~readback:false in
      stop_rx st port;
      configure st port conf;
      step st w;
      wake_next := Rm.wake_budget c line its;
      step st rx;
      wake_next := None;
      steps st tail
  (* /r3-b2 *)
  (* r4-t *)
  (* r4-lowerfix (rev-lower 2): not a wait whose timeout runs steps (its
     timeout path stores no exit TIME: the next wait times itself) *)
  | ((Hold _ | Wait _) as n) :: rest
    when !use_el_anchor && next_elapsed rest <> None && (match n with Wait (_, Some _, _, _ :: _) -> false | _ -> true) ->
      let nx = next_elapsed rest in
      el_next := nx;
      Fun.protect ~finally:(fun () -> el_next := None) (fun () -> step st n);
      (* el_pre: set by el_store if the step stored its exit TIME *)
      steps st rest
  (* /r4-t *)
  | n :: rest ->
      step st n;
      steps st rest
  | [] -> ()

(* lx-timing: F1 anchored timing (docs/studies/lang-ext-timing.md,
   "Lowered (r4)"). An anchor is a data page word: the cycle (mod 2^16)
   it marks. *)
and lx_word st (a : anchor) =
  let tbl = match !lx_pages with Some (s, t) when s == Obj.repr st -> t | _ -> let t = Hashtbl.create 4 in lx_pages := Some (Obj.repr st, t); t in
  match Hashtbl.find_opt tbl a.anc_id with
  | Some off -> off
  | None ->
      let off = st.page in
      st.page <- st.page + 1;
      Hashtbl.replace tbl a.anc_id off;
      off

and lx_load st (a : anchor) =
  let r = alloc st in
  emit st (Ld { rd = r; off = lx_word st a });
  r

and lx_timed st (n : node) =
  match n with
  | Timed { step = inner; mark; from; at; on_edge; else_ } -> (
      let store_mark r = Option.iter (fun m -> emit st (St { rd = r; off = lx_word st m })) mark in
      match inner with
      | Hold _ | Wait _ ->
          (* T is the hold's end just before: the last op the hold's WAIT *)
          let after_hold = match st.c.rev with C.Op (Wait { src0; src1; _ }) :: _ -> src0 = B.src_t && src1 = B.src_none | _ -> false in
          (* the mark: the step's first cycle, TIME as it starts *)
          (match mark with
          | Some _ ->
              let r = alloc st in
              emit st (Time { rd = r });
              store_mark r;
              release st r
          | None -> ());
          (match (from, inner) with
          | None, _ -> step st inner
          | Some a, (Hold (Cycles t) | Wait (_, Some (Cycles t), _, _)) ->
              if t > Rm.t_max then unsupported "barrel: ~from:%s with %d cycles: an anchor is 16 bits, T at most %d ahead of it" a.anc_name t Rm.t_max;
              if a.anc_id = 0 && not after_hold then
                unsupported "barrel: ~from:previous here: the barrel knows the end of the step before only after a hold (T); mark the step and use ~from";
              lx_tset :=
                Some
                  (fun () ->
                    if a.anc_id = 0 then emit st (Addt { b = I t; base = 0 })
                    else
                      let r = lx_load st a in
                      alu st ADD r r (I t);
                      emit st (Sett { ra = r });
                      release st r);
              step st inner;
              if !lx_tset <> None then (
                lx_tset := None;
                unsupported "barrel: ~from on this %s (lx-timing: not through a timer)" (match inner with Hold _ -> "hold" | _ -> "wait"));
              (* the junction's gap: an anchored hold may end sooner than its length *)
              st.pend <- List.map (fun (s, g) -> (s, match g with Ghold _ :: r -> Ghold 0 :: r | g -> g)) st.pend
          | Some a, _ -> unsupported "barrel: ~from:%s on a hold or wait ~timeout of a run-time length (lx-timing: constant lengths)" a.anc_name)
      | Send (line, its) | Receive (line, _, its) -> lx_xfer st inner line its ~mark ~from ~at ~on_edge ~else_
      | _ -> unsupported "barrel: an anchoring on this step")
  | _ -> assert false

and lx_xfer st inner (line : line) its ~mark ~from ~at ~on_edge ~else_ =
  let recv = match inner with Receive _ -> true | _ -> false in
  let store_mark r = Option.iter (fun m -> emit st (St { rd = r; off = lx_word st m })) mark in
  let what = if recv then "receive" else "send" in
  let no what' = unsupported "barrel: %s %s: %s (lx-timing)" what (String.concat " " (List.filter (( <> ) "") [ (if mark <> None then "~mark" else ""); (if at <> None then "~at" else ""); (if on_edge <> None then "~on_edge" else "") ])) what' in
  (match line.timing with Period { bit = Cycles _; _ } -> () | Period _ -> no "a run-time bit time" | _ -> no "on a line that is not Timing.period");
  if line.inverted then no "on an inverted line";
  (match inner with Receive (_, Some _, _) -> no "with ~hunt" | _ -> ());
  let mode, p, sample = line_mode line in
  (match st.last_line with Some (l, x) when T.same_line l line && x.x_mode = mode -> no "the transfer continues the grid of the one before" | _ -> ());
  let port = pin_no st (line_pin line ~recv) in
  let chars = match first_item its with Some (Chars _) -> true | _ -> false in
  let theirs = recv && (on_edge <> None || chars || line.coding = Manchester) in
  if theirs && at <> None && line.coding = Manchester then no "on a Manchester line (its start is its first transition, either way: a port start event, hardware ask 6)";
  let is_item (o : B.op) = match o with Out { p; _ } | Outc { p; _ } -> p = port | _ -> false in
  let is_in (o : B.op) = match o with In { p; _ } | Inc { p; _ } -> p = port | _ -> false in
  let pending = ref [] in
  let hook w m f =
    let tag = ref false in
    pending := tag :: !pending;
    lx_hooks := !lx_hooks @ [ (w, m, fun () -> tag := true; f ()) ]
  in
  let after = lazy (label st) in
  if not theirs then (
    (* our start: an AT of its own, its T set at the first item (after the
       transfer's setup and the first word's work), exact:
       ~at from a: T := a + lo. Before it a WAIT until a + lo - M, if the
       run gets there by a + lo - M - margin (TIME, SUB, B N); else (or no
       ~at: a ~mark only) T := max (a + lo, now + D0), after a wait for the
       port's idle. Either way the AT is written >= Rm.lx_g cycles before T
       (its guard: 4 <= T - w <= 4098 on an idle port), the first item by
       T - 3 (Barrel_model.lx_*: the constants assume an op every 8
       cycles at the most). The mark is T: the first bit's change. *)
    let lo = match (at, from) with Some (lo, _), Some a when a.anc_id <> 0 -> Some (time_min lo, a) | Some _, _ -> no "~at needs ~from a marked anchor (the barrel keeps no end of the step before)" | None, _ -> None in
    (match lo with Some (l, _) when l > Rm.t_max -> no "~at over 2^15 cycles from its anchor" | _ -> ());
    lx_no_lead := true;
    hook `Before is_item (fun () ->
        let r = alloc st and c = alloc st in
        let l_set = label st in
        (match lo with
        | Some (lo, a) ->
            let l_late = label st in
            emit st (Ld { rd = r; off = lx_word st a });
            alu st ADD r r (I ((lo - Rm.lx_m - Rm.lx_margin) land 0xFFFF));
            emit st (Time { rd = c });
            alu st SUB c r (R c);
            emit st (B { cc = N; target = l_late });
            alu st ADD r r (I Rm.lx_margin);
            emit st (Sett { ra = r });
            emit st (Wait { src0 = B.src_t; src1 = B.src_none; target = 0 });
            alu st ADD r r (I Rm.lx_m);
            (* the late path: out of line, back at the SETT *)
            let p0 = port in
            st.pending_subs <-
              st.pending_subs
              @ [ (fun () ->
                    with_cat st "transfer setup" @@ fun () ->
                    let cur = st.cur and ll = st.last_line and acc = st.acc in
                    st.cur <- None;
                    st.last_line <- None;
                    place st l_late;
                    alu st ADD r r (I (Rm.lx_m + Rm.lx_margin));
                    emit st (Pcfg { p = p0; reg = 3; sub = Pm.x_wait; b = R 0 });
                    emit st (Time { rd = c });
                    alu st ADD c c (I Rm.lx_d0);
                    alu st SUB c c (R r);
                    emit st (B { cc = N; target = l_set });
                    alu st ADD r r (R c);
                    emit st (Jmp { target = l_set });
                    st.cur <- cur;
                    st.last_line <- ll;
                    st.acc <- acc) ]
        | None ->
            emit st (Pcfg { p = port; reg = 3; sub = Pm.x_wait; b = R 0 });
            emit st (Time { rd = r });
            alu st ADD r r (I Rm.lx_d0));
        place st l_set;
        emit st (Sett { ra = r });
        store_mark r;
        release st c;
        release st r;
        emit st (At { p = port });
        event_ev st Ev_at Rm.lx_at_bits);
    Fun.protect ~finally:(fun () -> lx_no_lead := false) (fun () -> step st inner))
  else (
    (* the other side's start *)
    (match on_edge with
    | Some c -> (
        if chars then no "a chars start bit syncs the grid already";
        match (c.e, line.rx) with
        | (Rises q | Falls q), Some rx when q.pin_id = rx.pin_id -> lx_es := Some (match c.e with Rises _ -> Pm.erise | _ -> Pm.efall)
        | _ -> no "the edge of a condition other than rises / falls of the line's rx pin (needs a port start on a watch slot: PSTART p, 2, rs)")
    | None -> ());
    (* the window: from a + lo the RX item and a clear of the start watch; a
       start (the watch's fired) by a + hi, else the ~else_ block *)
    (match at with
    | Some (lo, hi) ->
        let a = match from with Some a when a.anc_id <> 0 -> a | _ -> no "~at needs ~from a marked anchor (the barrel keeps no end of the step before)" in
        let lo = time_min lo and hi = time_min hi in
        if hi > Rm.t_max then no "~at over 2^15 cycles from its anchor";
        let rx = match line.rx with Some r -> r | None -> no "a line with no rx pin" in
        let idle_low = line.idle = Low in
        let start = { e = (if on_edge <> None then (Option.get on_edge).e else if idle_low then Rises rx else Falls rx); width = 1 } in
        let k = match cond_net st (fun () -> Cond_net.use ~fired:true st.cn start) with Cond_net.Fired k -> k | _ -> no "its start watch" in
        hook `Before is_item (fun () ->
            let r = lx_load st a in
            alu st ADD r r (I lo);
            emit st (Sett { ra = r });
            release st r;
            emit st (Wait { src0 = B.src_t; src1 = B.src_none; target = 0 }));
        hook `After is_item (fun () -> clr_fired st k);
        let l_else = label st in
        hook `Before is_in (fun () ->
            let r = lx_load st a in
            alu st ADD r r (I hi);
            emit st (Sett { ra = r });
            release st r;
            emit st (Wait { src0 = B.src_fired k; src1 = B.src_t; target = l_else });
            (* the ~else_ block: out of line, then after the receive *)
            let rxo = List.filter (( <> ) port) st.rx_open and states = st.states and ons = st.ons and armed = st.armed in
            let after = Lazy.force after in
            st.pending_subs <-
              st.pending_subs
              @ [ (fun () ->
                    with_cat st "error paths (~else_)" @@ fun () ->
                    let save = st.acc and cur = st.cur and states0 = st.states and ons0 = st.ons and ll = st.last_line and armed0 = st.armed in
                    st.armed <- armed;
                    st.pconf <- [];
                    st.rx_open <- rxo;
                    st.rxq <- [];
                    st.cur <- None;
                    st.states <- states;
                    st.ons <- ons;
                    st.last_line <- None;
                    place st l_else;
                    emit st (Pabort { p = port });
                    steps st else_;
                    if not (match st.c.rev with C.Op (Jmp _ | Fail _ | Done | Ret | B { cc = Always; _ }) :: _ -> true | _ -> false) then emit st (Jmp { target = after });
                    st.acc <- save;
                    st.cur <- cur;
                    st.states <- states0;
                    st.ons <- ons0;
                    st.armed <- armed0;
                    st.last_line <- ll) ])
    | None -> if else_ <> [] then no "~else_ without ~at");
    (* the mark: the first bit's change as the port saw it, from the first
       IN's issue: its word's last read + the result's sync, + an op *)
    (match mark with
    | Some _ ->
        hook `After is_in (fun () ->
            let bits = match List.find_opt is_in st.acc with Some (In { n = N b; _ }) -> b | Some (Inc { n; _ }) -> n | _ -> no "a mark on a receive whose first word has a run-time size" in
            let k = ((bits - 1) * p) + sample + Rm.sync + Rm.lx_in_lag in
            let r = alloc st in
            emit st (Time { rd = r });
            alu st SUB r r (I k);
            store_mark r;
            release st r)
    | None -> ());
    Fun.protect ~finally:(fun () -> lx_es := None) (fun () -> step st inner));
  if List.exists (fun t -> not !t) !pending then (
    lx_hooks := [];
    no "its first port item or read is not its own (an RX item the machine keeps armed, or none)");
  if Lazy.is_val after then place st (Lazy.force after)
(* /lx-timing *)
(* r4-ahead: a receive on the line: its frame's end queues the hunt
   behind the EOP's RX word (ah_hook: after the last read, on each path
   through the frame); A_eop after it if every path did *)
and ah_rx st rx ~hook =
  let a = Option.get !ahead in
  let h0 = !ah_hook and k0 = !ah_hooked in
  ah_hooked := false;
  ah_hook :=
    if not hook then None
    else
    Some
      (fun () ->
        (* the hunt queued behind the EOP's RX word, that word taken (its
           result would overrun the hunt's), the hunt's next item: the
           port hunts while the thread works on the packet *)
        with_cat st "hunt (port)" (fun () ->
            let r = alloc st in
            emit st (Ldi { rd = r; imm = a.ah_pat });
            emit st (Out { p = a.ah_port; r; n = N a.ah_w; f = { B.rx_flags with rep = true }; msb = false });
            emit st (In { r; p = a.ah_port; n = N 1; al = Lsb });
            release st r;
            match a.ah_n1 with Some m -> emit st (Out { p = a.ah_port; r = 0; n = N m; f = { B.rx_flags with rep = true }; msb = false }) | None -> ());
        ah_hooked := true);
  Fun.protect ~finally:(fun () -> ah_hook := h0) (fun () -> step st rx);
  if !ah_pre then (
    ah_pre := false;
    unsupported "barrel: receive-ahead: the hunt not lowered in the port");
  let hooked = !ah_hooked in
  ah_hooked := k0;
  if hooked then (
    ah_state := Some A_eop;
    if not (List.mem a.ah_port st.rx_open) then st.rx_open <- a.ah_port :: st.rx_open)
  else if !ah_state <> None then (
    (* the port's items as the receive leaves them: stopped at its next use *)
    ah_state := None;
    if not (List.mem a.ah_port st.rx_open) then st.rx_open <- a.ah_port :: st.rx_open)
(* /r4-ahead *)

and step st (n : node) =
  (* r4-t: the hold chain's anchor goes on through drives and assignments *)
  let a = !t_anchor in
  t_anchor := None;
  t_dirty := false;
  (try step1 st ~anchor:a n with Out_of_regs m when not (String.contains m '@') ->
    raise (Out_of_regs (Printf.sprintf "%s @ %s" m (String.trim (List.hd (String.split_on_char '\n' (Irshow.node 0 n)))))));
  (match n with
  | Send (line, _) when line.tx <> None -> prev_send := (try Some (port_of st line ~recv:false) with _ -> None)
  | Drive _ | Assign _ -> ()
  | _ -> prev_send := None);
  match (n, a) with
  | Drive _, Some k when not !t_dirty -> t_anchor := Some (k + 1)
  | Assign (d, x), Some k when not !t_dirty -> t_anchor := Some (k + Protodsl.Proto.Cost.stores d + Protodsl.Proto.Cost.assign_ops d x)
  | _ -> ()
(* /r4-t *)

and step1 st ?(anchor = None) (n : node) =
  let c =
    match n with
    | Send _ | Receive _ -> "transfer setup"
    | Assign _ -> "assignments"
    | Branch _ -> "branches (tests)"
    | Pop _ | Push _ -> "host channels"
    | Wait _ | Hold _ | Drive _ -> "waits and drives"
    | Machine _ | Goto _ -> "state machines"
    | _ -> "other steps"
  in
  with_cat st c @@ fun () ->
  (* r4-ps2: a wait right after a receive that ends in our bits (ps2's
     ACK, then [wait (is data high)]) starts once those bits are through,
     as the reference's step does: the port is waited for (PCFG to no
     register); else the wait sees our line before our ACK *)
  (match (n, !ours_tail) with
  | Wait _, Some p -> emit st (Pcfg { p; reg = 3; sub = Pm.x_wait; b = R 0 })
  | _ -> ());
  ours_tail := None;
  (* /r4-ps2 *)
  (* a pending split read waits only through a send of one host word on
     its line (it reads the bits after that word is queued) *)
  (match (n, st.split) with
  | Send (line, [ Stream { words = None | Some { e = Const "1"; _ }; until = None; count = None; into = None; else_ = None; _ } ]), Some s when T.same_line line s.sline -> ()
  | Goto _, Some _ -> () (* r4-fuzzfix: the goto flushes it, after a state's item it queues *)
  | _, Some _ -> split_flush st
  | _ -> ());
  (* r3-c *)
  (match n with
  | Assign _ | Push _ | Pop _ -> wait_sends st
  | Branch _ -> ()
  | _ -> open_sends := []);
  (* /r3-c *)
  (* r4-h3e2: a send's end ([open_tx]); a goto or a machine waits at the
     state it enters (a state's steps start with every send that can end
     a path into it open) *)
  (if !open_tx <> [] && !use_tx_done then
     (* the send just before: r4-h3fix's wait_send_end waits for it at a
        drive or a fresh transfer *)
     let last_send = match (st.last_line, st.last_port) with Some (_, x0), Some p0 when not x0.x_recv -> [ p0 ] | _ -> [] in
     match n with
     | Assign _ | Push _ | Pop _ | Goto _ | Machine _ | Branch _ -> ()
     | Timed _ -> () (* lx-timing: its step's own (lx_timed lowers it through step) *)
     | Hold _ -> () (* counted from the send's queueing as before: the hold's junction (gap 1, open) *)
     | Fail _ -> () (* the frame goes on after a FAIL (the port runs it out); the host sees failed a frame early *)
     | Drive _ -> tx_done st ~but:last_send
     | Send (l, _) | Receive (l, _, _) ->
         let recv = match n with Receive _ -> true | _ -> false in
         let continues = match st.last_line with Some (l', _) -> T.same_line l' l | None -> false in
         if not continues then
           tx_done st ~but:(last_send @ match Hashtbl.find_opt st.pins (line_pin l ~recv).pin_id with Some p -> [ p ] | None -> [])
     | _ -> tx_done st);
  (* /r4-h3e2 *)
  (* lx-clock: ~release_at_edge: a step that is not a transfer waits for the edge *)
  (match n with Send _ | Receive _ | Assign _ | Push _ | Pop _ -> () | _ -> rae_flush st);
  (* /lx-clock *)
  match n with
  | Timed _ -> lx_timed st n (* lx-timing *)
  | Branch (c, a, b) when split_point st c <> None ->
      let s = Option.get (split_point st c) in
      split_apply st s;
      let l_else = label st and l_end = label st in
      (* r3-b1: the first [split_first] bits read, the MSB their high bit *)
      emit st (Bi { kind = Bltu; ra = s.sr; imm = 1 lsl (split_first - 1); target = l_else });
      (* /r3-b1 *)
      branch_arms st
        (fun () ->
          st.split <- Some s;
          steps st a;
          split_flush st)
        (fun () ->
          st.split <- Some s;
          steps st b;
          split_flush st)
        l_else l_end
  | Send (line, its) -> (
      match pulse_table line with
      | Some (l, tab) when (match line.tx with Some p -> (port_feat (pin_no st p)).code | None -> false) && not (has_sym its) (* lx-alpha *) -> transfer ~tab st st.inst.i_name l ~recv:false None its
      | _ -> transfer st st.inst.i_name line ~recv:false None its)
  (* r3-b2: a ~within: its else block goes on after the receive; when it
     can fall through, the line is not left open there (that path stopped
     its port), and the ports' configuration is unknown if it ran a
     transfer or a drive *)
  | Receive (line, (Some { within = Some _; else_; _ } as h), its) ->
      let after = label st in
      let outer = !within_cont in
      within_cont := Some after;
      Fun.protect ~finally:(fun () -> within_cont := outer) (fun () -> transfer st st.inst.i_name line ~recv:true h its);
      let jumps = match List.rev else_ with (Fail _ | Goto _) :: _ -> true | _ -> false in
      if not jumps then (
        let plain = ref true in
        List.iter (T.iter_node (function Send _ | Receive _ | Drive _ | Machine _ | Wait _ -> plain := false | _ -> ())) else_;
        place st after;
        st.last_line <- None;
        st.last_port <- None;
        if not !plain then st.pconf <- [])
      else place st after
  (* /r3-b2 *)
  | Receive (line, h, its) -> transfer st st.inst.i_name line ~recv:true h its
  | Drive (p, lvl) when List.mem_assoc p.pin_id st.co_clocks && lvl <> High ->
      (* r4-i2c: our open-drain clock's pin: its data port's co *)
      let dp, co = List.assoc p.pin_id st.co_clocks in
      (* bit 4 (no x1 bit): marks the write as a drive for TV (isa_exec) *)
      let v = (if lvl = Low then co else 0) lor 16 in
      stop_rx st dp;
      let o = B.Pcfg { p = dp; reg = 3; sub = Pm.x_co; b = I v } in
      drive_pcfgs := o :: !drive_pcfgs;
      emit st o;
      (match List.assoc_opt dp st.pconf with
      | Some c -> st.pconf <- (dp, { c with ext = (Pm.x_co, v land 15) :: List.remove_assoc Pm.x_co c.ext }) :: List.remove_assoc dp st.pconf
      | None -> ())
  | Drive (p, lvl) ->
      let pn = pin_no st p in
      let waited = wait_send_end st ~port:pn ~cport:None (* r4-h3fix *) in
      (* r4-t *)
      (match !prev_send with
      | Some sp when !use_drive_release && sp <> pn && sp >= 0 && waited <> Some sp (* r4-h3fix: waited above *) ->
          flush_held st;
          emit st (Pcfg { p = sp; reg = 3; sub = Pm.x_wait; b = R 0 });
          prev_send := None
      | _ -> ());
      (* /r4-t *)
      (if waited <> None then prev_send := None) (* r4-h3fix *);
      stop_rx st pn;
      emit st (Drv { p = pn; level = level_code lvl })
  | Assign (d, x) -> assign st d x
  | Hold t ->
      (* r4-h3e1: a hold right after a send is timed from the send's last
         read (proto.mli), but the code after a send runs once its last
         item is queued, up to two words before the wire is through: a
         [drive] after the hold (an RS-485 DE) cut the frame short
         (tamagawa). On a constant period line: wait for the port's idle
         (the last bit's end, [tail] = its b phase after the read), then
         hold the rest. *)
      (* r4-fuzzfix (fuzz D1): the interpreter times it from the send's
         release (timed_begin's S2: the change of the bit that would
         follow, the port's idle), not its last read: the rest was n - (p -
         a), and a hold under p - a was not waited for at all (send; hold
         30; send went out back to back). Every hold after such a send
         waits for the idle, then holds n less the cycles from the idle to
         the timer's ADDT and the next step's first change
         ([hold_release_lag], measured at 1 slot, variant C: 6 with no
         timer, 8 with one) *)
      let tail =
        match (st.last_line, t) with
        | Some (l, x), Cycles n when (not x.x_recv) && x.x_mode = Tperiod && x.x_port >= 0 -> (
            match l.timing with
            | Period { bit = Cycles p; sample = None | Some (Cycles _); _ } ->
                ignore p;
                Some (x.x_port, min n hold_release_lag)
            | _ -> None)
        (* r4-fuzz2: on a line we clock too (the send's release: its data
           port's idle, the clock's last edge with it) *)
        | Some (_, x), Cycles n when (not x.x_recv) && x.x_mode = Tours && x.x_port >= 0 -> Some (x.x_port, min n hold_release_lag)
        | _ -> None
      in
      let t0 = t in
      let t = match (tail, t) with Some (p, k), Cycles n -> emit st (Pcfg { p; reg = 3; sub = Pm.x_wait; b = R 0 }); Cycles (n - k) | _ -> t in
      (* /r4-h3e1 *)
      st.last_line <- None;
      stop_open st (* r3-a *);
      let ok = label st in
      (match t with
      | Cycles 0 when (match anchor with Some _ -> not !use_hold_chain | None -> true) -> () (* r4-h3e1: the send's tail took it all *)
      | Cycles n -> (
          (* r4-t *)
          match anchor with
          | Some k when !use_hold_chain -> long_timer ~base:0 st (n + k + Protodsl.Proto.Cost.setup (Hold t)) ~src:B.src_none ~ok
          | _ -> long_timer st n ~src:B.src_none ~ok)
      | Cycles_of (x, b) ->
          let v = eval st x in
          let r = owned st (List.hd v.ws) in
          (match b with Some b -> clamp st r (time_min b) ~up:true | None -> ());
          runtime_wait st r ~wide:(x.width >= 16) ~src:B.src_none ~ok;
          release st r;
          release_ws st (List.tl v.ws));
      (* r4-fuzzfix D1: after the send's idle, the ADDT's own (n - lag)
         is waited, the due the whole hold's from the idle *)
      (match (tail, t0, t) with
      | Some (_, k), Cycles n, Cycles m when n - m = k ->
          pend_hold st m;
          st.pend <- List.map (fun (s, g) -> (s, Gdue k :: g)) st.pend
      | _ -> pend_hold st (match t0 (* r4-h3e1: was t *) with Cycles n -> n | Cycles_of (_, Some b) -> time_min b | Cycles_of (_, None) -> 0));
      place st ok;
      (* r4-t: T is this hold's deadline *)
      el_store st;
      (match t with Cycles _ -> t_anchor := Some 0 | Cycles_of _ -> ())
  (* r3-g: a long stable alone: in software *)
  | Wait (c, None, None, _) when Cond_net.long_of st.cn c <> None ->
      st.last_line <- None;
      stop_open st (* r3-a, as at any wait (round3 merge) *);
      soft_stable st (Option.get (Cond_net.long_of st.cn c)) (match c.e with Stable (x, _) -> x | _ -> assert false);
      st.pend <- []
  (* /r3-g *)
    (* r4-t: an ~elapsed wider than 16 bits (TIME is 16 bits: a wait over
     65535 cycles wrapped, and the var's high word was never written:
     ir_nec's 20-bit [width] of a 9 ms mark). T in chunks of [soft_chunk]
     from the start's TIME t0 (SETT: the timeout is t0 + n exactly), acc
     (hi:lo) the current chunk's deadline after t0; at the exit, elapsed =
     acc - (t0 + acc - now) (the 16-bit difference signed: the exit may
     be past the deadline), i.e. now - t0 in 32 bits. *)
  | Wait (c, t, Some { e = Reg (_, _, id); width }, else_)
    when !use_wide_elapsed && width > 16 && (match t with None | Some (Cycles _) -> true | Some (Cycles_of _) -> false) && (match c.e with Const _ -> false | _ -> true) ->
      st.last_line <- None;
      stop_open st;
      cond_net st (fun () -> Cond_net.check_wait ~timer:true c) (* r4-fuzzfix D10 *);
      let src = match wait_srcs st c with [ s ] -> s | _ -> unsupported "barrel: a wide ~elapsed wait on a condition and a channel (a WAIT has 2 sources)" in
      let n = match t with Some (Cycles n) -> Some n | _ -> None in
      let q = soft_chunk in
      let first = match n with Some n -> ((max n 1 - 1) mod q) + 1 | None -> q in
      let t0 = el_start st id in
      let lo = alloc st and hi = alloc st in
      alu st ADD lo t0 (I first);
      emit st (Sett { ra = lo });
      emit st (Ldi { rd = lo; imm = first });
      emit st (Ldi { rd = hi; imm = 0 });
      let lp = label st and ok = label st and tmo = label st in
      level_first st c [ src ] ok;
      place st lp;
      emit st (Wait { src0 = B.src_t; src1 = src; target = ok });
      (match n with
      | Some n ->
          alux st CMP 0 lo (I (n land 0xFFFF)) 0;
          alux st CMPC 0 hi (I ((n lsr 16) land 0xFFFF)) 0;
          emit st (B { cc = Z; target = tmo })
      | None -> ());
      emit st (Addt { b = I q; base = 0 });
      alu st ADD lo lo (I q);
      alu st ADDC hi hi (I 0);
      emit st (Jmp { target = lp });
      (* elapsed into the var: on each exit (rev-lower 2: a timeout's
         before its steps, which may jump), the registers kept for the
         other exit's copy until the last *)
      let fin ~last =
        let tn = alloc st in
        emit st (Time { rd = tn });
        if last then el_store ~r:tn st;
        alu st ADD t0 t0 (R lo);
        alu st SUB t0 t0 (R tn);
        alu st SAR tn t0 (I 15);
        alu st SUB lo lo (R t0);
        alu st SUBC hi hi (R tn);
        release st tn;
        (* all 1s past the var's bits (rev-lower 4: 24 bits too; a
           timeout near 2^width may end a few cycles past it) *)
        (if match n with Some n -> n + 4096 >= 1 lsl width | None -> true then (
           let fits = label st in
           (if width < 24 then emit st (Bi { kind = Bltu; ra = hi; imm = 1 lsl (width - 16); target = fits })
            else
              let s = alloc st in
              alu st SHR s hi (I (width - 16));
              emit st (Bi { kind = Beq; ra = s; imm = 0; target = fits });
              release st s);
           emit st (Ldi { rd = lo; imm = 0xFFFF });
           emit st (Ldi { rd = hi; imm = (1 lsl (width - 16)) - 1 });
           place st fits));
        store_word st id 0 (Wr (lo, false));
        store_word st id 1 (Wr (hi, false))
      in
      place st tmo;
      let fin_end = if n <> None && else_ <> [] then Some (label st) else None in
      (match fin_end with
      | Some l ->
          fork st
            (fun () ->
              fin ~last:false;
              steps st else_;
              if not (terminal_op st) then emit st (Jmp { target = l }))
            (fun () -> ())
      | None -> ());
      place st ok;
      fin ~last:true;
      Option.iter (place st) fin_end;
      release st t0;
      release st lo;
      release st hi;
      st.pend <- []
  (* /r4-t *)
  | Wait (c, t, el, else_) ->
      st.last_line <- None;
      stop_open st (* r3-a *);
      (match c.e with Const _ -> () | _ -> cond_net st (fun () -> Cond_net.check_wait ~timer:(t <> None) c)) (* r4-fuzzfix D10 *);
      let t0 = match el with Some { e = Reg (_, _, id); _ } -> Some (el_start st id) | Some _ -> let r = alloc st in emit st (Time { rd = r }); Some r | None -> None in
      let srcs = match c.e with Const "1" -> [ (if t = None then B.src_always else B.src_none) ] | _ -> wait_srcs st c in
      let src = match srcs with [ s ] -> s | _ when t = None -> B.src_none | _ -> unsupported "barrel: a wait with a timeout on a condition and a channel (a WAIT has 2 sources)" in
      (* r4-usbfs: the EOP latch (eop_latch) *)
      let latched =
        match !eop_latch with
        | Some (p, u) when u == c || (try u = c with Invalid_argument _ -> false) ->
            let seen = label st in
            with_cat st "line end (lend)" (fun () ->
                let w = load_word st (latch_id p) 0 in
                let s, _ = reg_of st w in
                let f = alloc st in
                emit st (Pstat { r = f; p });
                alu st OR f f (R s);
                release_w st w;
                (* C := bit 3 (lost) *)
                alu st SHR f f (I 4);
                release st f;
                emit st (B { cc = C; target = seen }));
            Some (p, seen)
        | _ -> None
      in
      (* /r4-usbfs *)
      (* the condition jumps to ok; a timeout falls through to the else *)
      let ok = label st in
      level_first st c srcs ok;
      (match t with
      | None -> emit st (Wait { src0 = List.hd srcs; src1 = (match srcs with [ _; s1 ] -> s1 | _ -> B.src_none); target = ok })
      | Some (Cycles n) -> long_timer st n ~src ~ok
      | Some (Cycles_of (x, _)) ->
          let v = eval st x in
          if x.width >= 16 then (
            let r = owned st (List.hd v.ws) in
            release_ws st (List.tl v.ws);
            runtime_wait st r ~wide:true ~src ~ok;
            release st r)
          else (
            let r, own = reg_of st (List.hd v.ws) in
            emit st (Addt { b = R r; base = 1 });
            if own then release st r;
            release_ws st v.ws;
            emit st (Wait { src0 = B.src_t; src1 = src; target = ok })));
      (* elapsed into the var (rev-lower 2: on a timeout before its steps,
         which may jump; t0 kept for the other exit's copy) *)
      let fin ~last =
        match (el, t0) with
        | Some { e = Reg (_, _, id); width }, Some r ->
            let t1 = alloc st in
            emit st (Time { rd = t1 });
            if last then el_store ~r:t1 st;
            alu st SUB t1 t1 (R r);
            if width < 16 then clamp st t1 (mask width) ~up:false;
            store_word st id 0 (Wr (t1, false));
            release st t1;
            (* r4-t: a wide var's upper words *)
            for k = 1 to ((width + 15) / 16) - 1 do store_word st id k (Wi 0) done
        | _ -> ()
      in
      let fin_end = if el <> None && t <> None && else_ <> [] then Some (label st) else None in
      if t <> None && else_ <> [] then
        fork st
          (fun () ->
            fin ~last:false;
            steps st else_;
            match fin_end with Some l when not (terminal_op st) -> emit st (Jmp { target = l }) | _ -> ())
          (fun () -> ());
      place st ok;
      (match latched with
      | Some (p, seen) ->
          with_cat st "line end (lend)" (fun () ->
              (* the net was seen here: its lost flag (set with it) is this EOP's *)
              let f = alloc st in
              emit st (Pstat { r = f; p });
              release st f;
              place st seen;
              store_word st (latch_id p) 0 (Wi 0))
      | None -> ());
      if el = None then el_store st;
      fin ~last:true;
      Option.iter (place st) fin_end;
      Option.iter (release st) t0;
      (* after a wait for a condition: timed from it, not from a transfer *)
      st.pend <- []
  | Fail e ->
      (* r4-h3e2: tx_done ran above (step1) *)
      (* r3-c: the transaction ends: a receive left running stops (its
         repeating RX item would overrun) *)
      List.iter (fun p -> emit st (Pabort { p })) (List.sort_uniq compare st.rx_open);
      (* /r3-c *)
      (* r3-b1 *)
      rest_after_send st;
      List.iter (emit st) !rest_drvs;
      emit st (Fail { e });
      st.pend <- []
  | Goto s -> (
      match List.assoc_opt s st.states with
      | Some l ->
          (* r4-arm: to itself, past its arm; elsewhere its armed ports
             stop, and a state with its own armed ports is armed here and
             entered past its arm (spi_target's Command -> Write: the JMP's
             3 cycles before the item) *)
          ah_goto st s (* r4-ahead *);
          let l =
            match st.self_arm with
            | Some (s0, l', _) when s0 = s ->
                split_flush st;
                stop_open st;
                rearm st;
                l'
            | cur -> (
                let a0 = st.armed in
                (match cur with Some (_, _, ps) -> st.armed <- List.filter (fun x -> not (List.mem x ps)) a0 | None -> ());
                (* r4-fuzzfix (the TT board's SPI target): into a self-armed
                   state, a receive on their clock running on its port goes
                   on (the state's receive continues the grid): its RX
                   item is queued behind the current word, before the
                   word's IN (split_flush's: the port switches size at the
                   word's end; one of the right size already repeating
                   stays), not stopped and re-armed after it. The PABORT
                   dropped the next word, already started, and the fresh
                   item waited for the next edge: Command -> Write lost the
                   data byte's first bit at an SCK period of 22 or less
                   beside two other threads (nothing bounded that gap:
                   barrel_time sees a re-arm as a start from idle) *)
                let kept =
                  match (List.assoc_opt s st.self_tbl, st.last_line) with
                  | Some (_, ps'), Some (_, x) when x.x_mode = Ttheirs && x.x_recv ->
                      List.filter_map
                        (fun (p, n) ->
                          if not (List.mem p st.rx_open) then None
                          else if List.assoc_opt p st.rxq = Some n then Some (p, n)
                          else
                            match st.split with
                            | Some sp when sp.sp = p ->
                                emit st (Out { p; r = 0; n = N n; f = { B.rx_flags with rep = true }; msb = false });
                                split_flush st;
                                st.rxq <- (p, n) :: List.remove_assoc p st.rxq;
                                Some (p, n)
                            | _ -> None)
                        ps'
                  | _ -> []
                in
                split_flush st;
                let a1 = st.armed in
                st.armed <- kept @ a1;
                stop_open st;
                st.armed <- a1;
                (* /r4-fuzzfix *)
                rearm st (* r3-a *);
                match List.assoc_opt s st.self_tbl with
                | Some (l', ps') ->
                    let a1 = st.armed in
                    st.armed <- ps';
                    rearm st;
                    st.armed <- a1;
                    st.armed <- a0;
                    l'
                | None ->
                    st.armed <- a0;
                    l)
          in
          emit st (Jmp { target = l });
          pend_jump st l
      | None -> unsupported "barrel: goto outside its machine")
  | Machine { start; states; on } ->
      st.last_line <- None;
      let labels = List.map (fun (s, _) -> (s, label st)) states in
      let outer = st.states in
      st.states <- labels;
      let e0 = st.ons in
      let lines = List.fold_left (fun acc (_, body) -> List.fold_left scope_lines acc body) [] states in
      let ports = List.concat_map (ports_of_key st) lines in
      (* r3-b1: the pinned ports' setup goes before the ~on entries: a
         handler taken at once (a level that holds as the machine starts)
         jumps to its state past this point, so the setup must not follow
         the check (spi_pair: CS high at the start skipped the PCFGs) *)
      (* ports with one configuration in every transfer of the machine:
         configured here, known at each state's entry *)
      let outer_pinned = st.pinned in
      (* r4-ahead: before the pins (their configuration has the keep) *)
      let outer_ahead = (!ahead, !ah_entry, !ah_state) in
      ah_setup st ~start ~on:(List.map snd on) states;
      let pins = machine_pins st (List.concat_map snd states) in
      (* r3-a: and the run-time lengths of those that have them *)
      let setups = !machine_setups in
      let outer_setup = st.pin_setup in
      (* /r3-a *)
      List.iter
        (fun (p, c) ->
          stop_rx st p;
          configure st p c)
        pins;
      st.pinned <- pins @ List.filter (fun (p, _) -> not (List.mem_assoc p pins)) outer_pinned;
      (* r3-a *)
      let outer_armed = st.armed in
      st.armed <- (if on = [] then machine_armed st pins (List.concat_map snd states) else []);
      List.iter (fun (p, l) -> line_setup st p ~cport:None l) setups;
      rearm st;
      (* r4-arm *)
      let outer_self = st.self_tbl in
      st.self_tbl <-
        (if !use_self_arm then List.filter_map (fun (s, body) -> match state_self_armed st s body with [] -> None | ps -> Some (s, (label st, ps))) states else []);
      st.pin_setup <- setups @ List.filter (fun (p, _) -> not (List.mem_assoc p pins)) outer_setup;
      (* /r3-a *)
      (* /r3-b1 *)
      (* an ~on acts on its condition's rises, and at once if it holds as
         the machine starts (the reference's): armed on the entry's fired
         bit (cleared first); a level condition that holds now jumps to its
         handler at once. A firing disarms the entry: its handler clears
         the fired bit and re-arms it. *)
      let handlers =
        List.mapi
          (fun i (cnd, target) ->
            let h = label st in
            let entry = min 3 (e0 + i) in
            if Cond_net.is_chan cnd then (
              let src = event st cnd in
              emit st (On { entry; src; target = h });
              (h, target, entry, src, None))
            else
              let u = cond_net st (fun () -> Cond_net.use ~fired:true st.cn cnd) in
              let src = use_src st u in
              emit st (On { entry; src; target = h });
              (h, target, entry, src, (match (u, Cond_net.pulse cnd) with Fired k, false -> Some k | _ -> None)) (* r4-fuzzfix D8: was has_edge *))
          on
      in
      List.iter
        (fun (h, _, _, _, lv) ->
          match lv with
          | Some k ->
              let r = alloc st in
              emit st (Evt { rd = r; src = B.src_level k });
              alu st CMP 0 r (I 0);
              release st r;
              emit st (B { cc = NZ; target = h })
          | None -> ())
        handlers;
      !on_machine st n labels (List.map (fun (h, _, _, _, _) -> h) handlers);
      st.ons <- e0 + List.length on;
      st.max_ons <- max st.max_ons st.ons;
      let exit = label st in
      (match (!ahead, ah_entry_of start) with Some a, Some A_armed -> ah_arm st a | _ -> ()) (* r4-ahead *);
      emit st (Jmp { target = List.assoc start labels });
      pend_jump st (List.assoc start labels);
      let exits = ref [] in
      (* r4-h3e2: the sends that may be on the wire as a state starts: the
         ones open here, and every send of the machine's states (a goto
         after it) *)
      let tx_in =
        let ports = List.filter_map (fun (l : line) -> match Hashtbl.find_opt st.pins (line_pin l ~recv:false).pin_id with Some p when p >= 0 -> Some p | _ -> None) (List.concat_map (fun (_, b) -> sends_at_goto ~tail:true b) states) in
        ref (List.sort_uniq compare (!open_tx @ ports))
      in
      (* /r4-h3e2 *)
      (* r4-h3fix: a state starts with the sends of a path into it open
         (the start state's also with the ones open here) *)
      let tx_into g =
        let ports = List.filter_map (fun (l : line) -> match Hashtbl.find_opt st.pins (line_pin l ~recv:false).pin_id with Some p when p >= 0 -> Some p | _ -> None) (List.concat_map (fun (_, b) -> sends_to g ~tail:false b) states) in
        List.sort_uniq compare ((if g = start then !open_tx else []) @ ports)
      in
      (* /r4-h3fix *)
      (* a state is entered from anywhere: the ports' configuration unknown
         (but the pinned ones), receives maybe running *)
      let rx_all = ref st.rx_open in
      List.iter
        (fun (s, body) ->
          place st (List.assoc s labels);
          st.last_line <- None;
          st.pconf <- st.pinned;
          st.rxq <- st.armed (* r3-a: was [] *);
          st.rx_open <- !rx_all;
          List.iter (fun (p, _) -> if not (List.mem p st.rx_open) then st.rx_open <- p :: st.rx_open) st.armed (* r3-a *);
          (* r4-ahead: the port as the state's entry has it *)
          ah_state := ah_entry_of s;
          (match (!ahead, !ah_state) with Some a, Some _ when not (List.mem a.ah_port st.rx_open) -> st.rx_open <- a.ah_port :: st.rx_open | _ -> ());
          let l = List.assoc s labels in
          st.pend <- [ (Jl l, []) ];
          open_sends := [] (* r3-c *);
          open_tx := tx_into s (* r4-h3fix: was !tx_in (r4-h3e2) *);
          (* r4-arm *)
          let armed0 = st.armed in
          (match List.assoc_opt s st.self_tbl with
          | Some (l', self) ->
            st.armed <- self @ armed0;
            rearm st;
            place st l';
            st.pend <- (Jl l', []) :: st.pend;
            st.self_arm <- Some (s, l', self)
          | None -> ());
          steps st body;
          st.armed <- armed0;
          st.self_arm <- None;
          (* /r4-arm *)
          (* r3-b2: the machine's end: as at a goto *)
          List.iter (fun p -> emit st (Pabort { p })) (List.sort_uniq compare st.rx_open);
          st.rx_open <- [];
          st.rxq <- [];
          (* /r3-b2 *)
          rx_all := List.sort_uniq compare (!rx_all @ st.rx_open);
          emit st (Jmp { target = exit });
          exits := merge_pend !exits st.pend;
          st.pend <- [])
        states;
      (* the ports the machine's lines use (known now) *)
      let lines = List.fold_left (fun acc (_, body) -> List.fold_left scope_lines acc body) [] states in
      let ports = ports @ List.concat_map (ports_of_key st) lines |> List.sort_uniq compare in
      List.iter
        (fun (h, target, entry, src, _) ->
          place st h;
          (* an ~on handler: timed from its condition *)
          st.pend <- [];
          (match src with
          | s when s >= 120 || (s >= 84 && s < 88) || (s >= 116 && s < 120) ->
              let k = if s >= 120 then s - 120 else if s < 88 then s - 84 else s - 112 in
              (* r3-b1: a cut drops every pending ~on (the reference's
                 after_cut): the handler clears the fired bits of all the
                 machine's ~on entries, not only its own (ons: a and b
                 rising together, A ran and then B cut it) *)
              let mask =
                List.fold_left
                  (fun m (_, _, _, s, _) ->
                    if s >= 120 || (s >= 84 && s < 88) || (s >= 116 && s < 120) then
                      m lor (1 lsl (if s >= 120 then s - 120 else if s < 88 then s - 84 else s - 112))
                    else m)
                  (1 lsl k) handlers
              in
              emit st (Pcfg { p = B.cond_port 0; reg = B.ca_clr; sub = 0; b = I mask });
              (* /r3-b1 *)
              emit st (On { entry; src = B.src_fired k; target = h })
          | _ -> () (* a channel's: fires once, as before *));
          List.iter (fun p -> emit st (Pabort { p })) ports;
          rewinds st;
          emit st (Jmp { target = List.assoc target labels }))
        handlers;
      place st exit;
      open_sends := [] (* r3-c *);
      open_tx := !tx_in (* r4-h3e2 *);
      st.pend <- !exits;
      st.pconf <- st.pinned;
      st.pinned <- outer_pinned;
      st.pin_setup <- outer_setup (* r3-a *);
      st.armed <- outer_armed (* r3-a *);
      st.self_tbl <- outer_self (* r4-arm *);
      st.rxq <- [];
      st.rx_open <- !rx_all;
      if on <> [] then emit st (Off { mask = (((1 lsl List.length on) - 1) lsl min 3 e0) land 15 });
      st.ons <- e0;
      st.states <- outer;
      (let a, e, s = outer_ahead in ahead := a; ah_entry := e; ah_state := s) (* r4-ahead *)

  | Pop (ch, x) ->
      st.last_line <- None;
      let ci = chan_ix st ch in
      let n = chunks ch.chan_width in
      let parts = dest_parts x in
      (* the FIFO word's entries, low first, into the destination's words *)
      (* entry s (low first) holds bits 16 s .. 16 s + 15 of the word *)
      let pieces =
        let off = ref 0 in
        List.concat_map
          (fun (p : expr) ->
            match p.e with
            | Reg (_, _, id) ->
                let l = List.init (chunks p.width) (fun k -> (id, k, !off + (16 * k), min 16 (p.width - (16 * k)))) in
                off := !off + p.width;
                l
            | _ -> [])
          (List.rev parts)
      in
      for e = 0 to n - 1 do
        let r = alloc st in
        emit st (Pop { rd = r; ch = ci; pair = false; nowait = false });
        List.iter
          (fun (id, k, start, len) ->
            (* the var word's bits that are in this entry *)
            let lo = max start (16 * e) and hi = min (start + len) (16 * (e + 1)) in
            if lo < hi then
              let pos = lo - (16 * e) and dpos = lo - start and l = hi - lo in
              if pos = 0 && dpos = 0 && l = 16 then store_word st id k (Wr (r, false))
              else if dpos = 0 && l = len then (
                let t = alloc st in
                if pos = 0 && l = 16 then alu st MOV t r (R 0) else ext st t r pos l;
                store_word st id k (Wr (t, true));
                release st t)
              else
                (* a word over two entries: insert into it *)
                let h = load_word st id k in
                let hr = owned st h in
                let t = alloc st in
                ext st t r pos l;
                ins st hr t dpos l;
                store_word st id k (Wr (hr, true));
                release st t;
                release st hr)
          pieces;
        release st r
      done;
      List.iter (fun (p : expr) -> match p.e with Reg (_, _, id) -> sflag_update st id | _ -> ()) parts
  | Push (ch, x) when x.width > 32 && word_local x ->
      let ci = chan_ix st ch in
      for k = 0 to chunks x.width - 1 do
        let w = eval_word st x k in
        let r, own = reg_of st w in
        emit st (Push { ch = ci; rd = r; pair = false });
        if own then release st r;
        release_w st w
      done
  | Push (ch, x) ->
      let ci = chan_ix st ch in
      let v = eval st x in
      List.iter
        (fun w ->
          let r, own = reg_of st w in
          emit st (Push { ch = ci; rd = r; pair = false });
          if own then release st r)
        v.ws;
      release_ws st v.ws
  (* lx-data: a counted loop: the count into a register (read as the loop
     starts), 0 passes past it (BEQI), the index (if any) to all ones and
     + 1 as each pass starts, DBNZ back. No transfer inside; its time on
     the path (and in the gaps a transfer after it may close) is each pass
     the count allows *)
  | Repeat { count; index; body } ->
      flush_pack st;
      let passes = match count.e with Const b -> int_of_string ("0b" ^ b) | _ -> (1 lsl count.width) - 1 in
      if passes > 0xFFFF then unsupported "barrel: loop: a count over 16 bits (DBNZ counts one register)";
      if passes > 0 then (
        let dn = label st and lp = label st in
        let vc = eval st count in
        let c = owned st (List.hd vc.ws) in
        release_ws st vc.ws;
        (match count.e with Const _ -> () | _ -> emit st (Bi { kind = Beq; ra = c; imm = 0; target = dn }));
        Option.iter (fun (i : expr) -> assign st i { e = Const (String.make i.width '1'); width = i.width }) index;
        let acc0 = st.acc and pend0 = st.pend in
        place st lp;
        Option.iter (fun (i : expr) -> assign st i { e = Op ("+:", [ i; { e = Const (String.make (i.width - 1) '0' ^ "1"); width = i.width } ]); width = i.width }) index;
        steps st body;
        flush_pack st;
        dec_branch st c lp;
        place st dn;
        release st c;
        (* the other passes' time *)
        let more = passes - 1 in
        let added l l0 = List.filteri (fun j _ -> j < List.length l - List.length l0) l in
        let rep l = List.concat (List.init more (fun _ -> l)) in
        if st.last_line <> None || st.pend <> [] then (
          if more * List.length (added st.acc acc0) > 20_000 then
            unsupported "barrel: loop: up to %d passes between transfers that may follow on, too long to time" passes;
          st.acc <- rep (added st.acc acc0) @ st.acc;
          st.pend <-
            List.map
              (fun (s, g) ->
                match List.find_opt (fun (s', _) -> s' == s) pend0 with
                | Some (_, g0) when List.length g >= List.length g0 -> (s, rep (added g g0) @ g)
                | _ -> (s, g))
              st.pend))
  (* a store into a var array: past its end into the trash element *)
  | Store (t, i, v) ->
      let base = lx_table_at st t in
      let vv = eval st v in
      let a = lx_addr st t i ~last:(t.len + 1) in
      List.iteri
        (fun k w ->
          let r, own = reg_of st w in
          emit st (Stx { rd = r; ra = a; off = base + k });
          if own then release st r)
        vv.ws;
      release_ws st vv.ws;
      release st a
  (* /lx-data *)
  | Branch (c, a, b) ->
      let l_else = label st and l_end = label st in
      (* r3-a: the test is register work and a branch: the held level goes into the arms *)
      let k0 = st.keep_held in
      st.keep_held <- true;
      jump_false st c l_else;
      st.keep_held <- k0;
      (* /r3-a *)
      branch_arms st (fun () -> steps st a) (fun () -> steps st b) l_else l_end
  | _ -> unsupported "barrel: an item as a step"

let () = steps_ref := steps

let () = pulses_checked_ref := fun st fr ~src ~pin ~zero ~one ~check -> soft_pulses_tx ~src ~check:(Some check) st fr ~pin ~zero ~one

(* ---------------- An instance ---------------- *)

(* Each transfer's x_from: its x_in with the machine states' entries
   followed back to the transfers before them (every path through states
   with no transfer and no wait, each state once), kept to the transfers
   on its own port, the longest gap from each. *)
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
      let all =
        List.concat_map (fun (src, g) -> match src with Jx x0 -> [ (x0, g) ] | Jl l -> List.map (fun (x0, g0) -> (x0, g0 @ g)) (reach l [ l ])) x.x_in
      in
      let best =
        List.fold_left
          (fun acc (x0, g) ->
            if x0.x_port <> x.x_port || x.x_port < 0 then acc
            else
              match List.partition (fun (y, _) -> y == x0) acc with
              | [], _ -> acc @ [ (x0, g) ]
              | (_, g') :: _, rest -> if List.length g' >= List.length g then acc else rest @ [ (x0, g) ])
          [] all
      in
      x.x_from <- best;
      x.x_in <- [])
    st.xfers

(* the machine-level clean-up (Barrel_opt); off: the code as lowered *)
let optimize = ref true

(* the cursor token's fallback (Barrel.compile_instance): lower without
   MARK / COMMIT / REWIND, the code of a chip without it *)
let no_cursor = ref false

type result = {
  code : C.ins list;
  unopt : C.ins list; (* before Barrel_opt (and the outliner): the reference for the checks *)
  persist : int; (* registers that outlive a transaction (the promoted words'; bit i = r_i) *)
  origin : (B.op * B.op) list; (* an op Barrel_opt rewrote -> the op lowered *)
  attr : (B.op * string) list; (* each op lowered -> the construct it came from *)
  timed_ops : B.op list; (* ops on timed paths (st.timed_ops), as lowered *)
  entries : (string * int) list;
  xfers : xfer list;
  ports : int; (* one per pin used, clock pins included *)
  nets : int; (* chip nets: clock pins followed, rx pins read by a tx port *)
  clocks : int;
  watches : int; (* condition entries (Cond_net) *)
  lows : int; (* of those, with a counter or a net: entries 0-3 *)
  sflags : int;
  ons : int;
  page : int; (* data page words *)
  tables : int;
  polys : (int * int) list;
  promoted : int;
  issues : string list;
  layout : Barrel_layout.t; (* for the image (barrel_image.ml) *)
}

(* the certificate's hook: the state a lowering ends in, with its result *)
let on_lowered : (st -> result -> unit) ref = ref (fun _ _ -> ())

(* var words by use, for promotion *)
let var_uses (p : process) =
  let tbl = Hashtbl.create 16 in
  let rec ex (x : expr) =
    (match x.e with Reg (Var, _, id) -> Hashtbl.replace tbl (id, x.width) (1 + Option.value (Hashtbl.find_opt tbl (id, x.width)) ~default:0) | _ -> ());
    List.iter ex (T.sub_exprs x)
  in
  T.process_nodes p (fun n -> List.iter ex (T.node_exprs n));
  Hashtbl.fold (fun (id, w) n acc -> (id, w, n) :: acc) tbl [] |> List.sort (fun (_, _, a) (_, _, b) -> compare b a)

(* r4-skip: the vars the process reads (not only writes: a received
   field's, an assign's or a pop's destination). A var it only writes is
   seen by the host alone, through its page word: promoted, its register
   would reach the shadow only at a DONE, never in a machine that does not
   end (forever: ow_device's cmd), and its writes are dead to the code *)
let var_reads (p : process) =
  let tbl = Hashtbl.create 16 in
  let rec ex (x : expr) =
    (match x.e with Reg (Var, _, id) -> Hashtbl.replace tbl id () | _ -> ());
    List.iter ex (T.sub_exprs x)
  in
  let dest (x : expr) = match x.e with Reg (Var, _, _) -> List.iter ex (T.sub_exprs x) | _ -> ex x in
  let rec node recv (n : node) =
    (match n with
    | Field { x; bits; into; order = _ } ->
        if recv then dest x else ex x;
        Option.iter ex bits;
        Option.iter ex into
    | Assign (d, x) -> dest d; ex x
    | Pop (_, x) -> dest x
    | n -> List.iter ex (T.node_exprs n));
    match n with
    | Receive (_, h, f) -> List.iter (node true) f; Option.iter (fun (h : hunt) -> List.iter (node false) h.else_) h
    | Send (_, f) | By_receiver f -> List.iter (node false) f
    | n -> List.iter (List.iter (node recv)) (T.arms n)
  in
  List.iter (fun (t : transaction) -> List.iter (node false) t.body) p.transactions;
  tbl

(* var words that may live in registers, most used first: (id, word, uses) *)
let candidates (inst : instance) =
  let reads = var_reads inst.process in
  List.concat_map (fun (id, w, n) -> if Hashtbl.mem reads id then List.init (chunks w) (fun k -> (id, k, n)) else []) (var_uses inst.process)

(* [chosen]: the var words promoted (to r7, r6, ...); default: the
   [promote] most used *)
let lower ?chosen ?(promote = 0) (inst : instance) =
  ahead_aborts := [] (* r4-tvfix: one lowering's *);
  let inst = { inst with process = Protodsl.Barrel_model.lx_preload inst.process } (* lx-clock: ~preload *) in
  (match Protodsl.Barrel_model.unlowered inst.process with
  | [] -> ()
  | _ -> unsupported "barrel: not lowered yet (docs/studies/lang-ext.md): %s" (String.concat ", " (Protodsl.Barrel_model.unlowered_why inst.process (* lx-data *))));
  (* lx-alpha: alphabet sends as pulses sends (Barrel_model.lx_symbols) *)
  let inst = { inst with process = Protodsl.Barrel_model.lx_symbols inst.process } in
  (match Protodsl.Barrel_model.lx_symbols_refusal inst.process with Some m -> unsupported "barrel: %s" m | None -> ());
  (* /lx-alpha *)
  let homes = Hashtbl.create 32 in
  let chosen = match chosen with Some c -> c | None -> List.filteri (fun i _ -> i < promote) (candidates inst) in
  let regs = List.mapi (fun i (id, k, _) -> Hashtbl.replace homes (id, k) (Hreg (7 - i)); 7 - i) chosen in
  let pins = Hashtbl.create 16 in
  List.iter
    (fun ((p : pin), ph) ->
      Hashtbl.replace pins p.pin_id (phys_index ph);
      List.iteri (fun i (q : pin) -> if not (Hashtbl.mem pins q.pin_id) then Hashtbl.replace pins q.pin_id (phys_index ph + i)) (T.members p))
    inst.pins;
  let st =
    { c = C.create (); inst; homes; promoted = regs; page = 0; nrzi_words = []; free = List.filter (fun r -> not (List.mem r regs)) [ 0; 1; 2; 3; 4; 5; 6; 7 ]; in_use = []; pins; ports = []; used = []; pconf = []; rx_open = []; rxq = [];
      clocks = []; cn = Cond_net.create (); chans = []; polys = []; ons = 0; max_ons = 0; tables = 0; table_data = []; acc = []; pend = []; jedges = []; cur = None; last_line = None; xfers = []; softs = [];
      pending_subs = []; issues = []; states = []; machine_ports = []; fails = 0; cat = "state machines"; attr = []; elses = []; kept_elses = [] (* r4-chip2 *); in_sub = false; timed_ops = []; split = None; drain = None; pack_flush = None; pack = None; pinned = []; pin_setup = []; held = None; keep_held = false; skip_loops = []; armed = []; leads = [] (* r3-a *); boot = []; co_pins = []; pneeds = [];
      unpaired = Protodsl.Barrel_model.unpaired_channels inst.process; drain_ins = [];
      rw = (if (Barrel_caps.current ()).rewind && not !no_cursor then List.sort_uniq (fun (a : channel) b -> compare a.chan_id b.chan_id) (List.map fst (Barrel_caps.rewind_chans inst)) else []);
      thrs = [];
      ck_peers = ck_peers inst pins; co_ports = co_ports inst pins; co_clocks = co_clocks inst pins; last_port = None; self_arm = None; self_tbl = []; lxd = { arrs = []; sh = [] } (* lx-data *) }
  in
  (* lx-data: a shared var's words at the program's (the image's) *)
  T.process_nodes inst.process (fun n ->
      List.iter
        (T.iter_expr (fun (x : expr) ->
             match x.e with
             | Reg (Shared, _, id) ->
                 for k = 0 to chunks x.width - 1 do
                   if not (Hashtbl.mem st.homes (id, k)) then (
                     Hashtbl.replace st.homes (id, k) (Hpage (Barrel_layout.shared_base + List.length st.lxd.sh));
                     st.lxd.sh <- (id, k) :: st.lxd.sh)
                 done
             | _ -> ()))
        (T.node_exprs n));
  (* /lx-data *)
  (* the conditions first: a store anywhere knows its soft flag *)
  cond_net st (fun () -> Cond_net.prescan st.cn inst.process);
  (* r3-b1 *)
  rest_drvs := rest_of ~skip:(fun p -> pair_of_copy st p <> None) inst (fun p -> pin_no st p);
  (* r3-b1: each promoted var word also has a page word, its shadow: a
     transaction's end (DONE) stores the register there, so the host reads
     the var as the reference has it once the transaction is over (while
     it runs the page lags the register; a host write to a promoted var is
     not seen by the thread: it keeps the register) *)
  let shadows =
    List.map
      (fun r ->
        let off = st.page in
        st.page <- st.page + 1;
        (r, off))
      regs
  in
  (* /r3-b1 *)
  let entries =
    List.map
      (fun (t : transaction) ->
        let l = label st in
        place st l;
        st.last_line <- None;
        st.last_port <- None;
        (* a transaction starts with its ports idle, their configuration unknown *)
        st.pconf <- [];
        st.rx_open <- [];
        st.rxq <- [];
        st.pend <- [];
        open_sends := [] (* r3-c *);
        prev_send := None;
        open_tx := [] (* r4-h3e2 *);
        rx_self_end := [] (* r4-h3e2 *);
        steps st t.body;
        if !use_tx_done then tx_done st (* r4-h3e2: the transaction ends after its last frame *);
        rae_flush st (* lx-clock *);
        (* r3-c: as at a FAIL, the receives left running stop *)
        List.iter (fun p -> if List.mem p !rx_self_end then emit st (Pcfg { p; reg = 3; sub = Pm.x_wait; b = R 0 }) (* r4-h3e2 *)) (List.sort_uniq compare st.rx_open);
        List.iter (fun p -> emit st (Pabort { p })) (List.sort_uniq compare st.rx_open);
        (* /r3-c *)
        (* r3-b1: the promoted words to their shadows; driven pins rest *)
        List.iter (fun (r, off) -> emit st (St { rd = r; off })) shadows;
        rest_after_send st;
        List.iter (emit st) !rest_drvs;
        (* /r3-b1 *)
        emit st Done;
        st.pend <- [];
        (t.t_name, l))
      inst.process.transactions
  in
  let rec drain () =
    match st.pending_subs with
    | [] -> ()
    | f :: rest ->
        st.pending_subs <- rest;
        (* blocks off the main path (~else_ handlers, subroutines): no junction starts there *)
        st.pend <- [];
        f ();
        st.pend <- [];
        drain ()
  in
  drain ();
  resolve_junctions st;
  (* r3-a: no start delay on a send that may follow a transfer on its port *)
  if !use_lead_free then List.iter (fun (x, a, at) -> if x.x_from <> [] then drop_lead st x a at) st.leads;
  (* /r3-a *)
  (* r3-de *)
  let cond_init = cond_init_ops st in
  (* /r3-de *)
  let keep = List.map snd entries in
  let crc_wide i = match List.nth_opt st.polys i with Some (w, _) -> w > 16 | None -> false in
  let entry_labels = List.map snd entries in
  let unopt =
    let raw = C.code st.c in
    (* r3-b1: a transfer's setup right after an event wait (its port's
       PCFGs, the LD / LDI of its first word) goes before the WAIT: after
       the wait only its first item remains, so the item is in the port
       sooner (spi_mode1's target: CS falls, the first SCK edge 10 cycles
       later). A var or param is then read as the wait starts, not as it
       ends. Only a WAIT with no timeout (no branch) whose label nothing
       else jumps to. *)
    let hoisted = ref [] (* r4-slots *) in
    let raw =
      let targeted = List.filter_map (function C.Op o -> C.target o | C.Lab _ -> None) raw in
      let rec take acc = function
        | C.Op (Pcfg { p; _ } as o) :: r when not (B.is_cond_port p) -> take (C.Op o :: acc) r
        | (C.Op (Ld { off; _ }) :: _) as r when Barrel_layout.is_shared off -> (List.rev acc, r) (* lx-data: another thread's store: read after the wait *)
        | C.Op ((Ldi _ | Ld _) as o) :: r -> take (C.Op o :: acc) r
        (* r4-arm: the setup's register work too (jtag's walk: the
           clamps of its run-time half period, CMP / SEL, between its
           PCFGs: 11 ops after the hold at 1 slot, 88 cycles) *)
        | C.Op (Alu _ as o) :: r when !use_hoist_alu -> take (C.Op o :: acc) r
        | r -> (List.rev acc, r)
      in
      (* at a transaction's start (its entry label, then only DRVs of
         other ports and timer ops before the WAIT: a drive and a hold)
         the setup goes to the entry, where the first start's pre-run
         takes it before go (spi_mode1's controller: CS low, hold 10, the
         receive's 7 setup ops) *)
      let port_of (o : B.op) = match o with Pcfg { p; _ } | Out { p; _ } | In { p; _ } | Drv { p; _ } | At { p } | Pabort { p } | Outc { p; _ } | Inc { p; _ } | Pstat { p; _ } -> Some p | _ -> None in
      let to_entry moved out =
        let mp = List.filter_map (function C.Op o -> port_of o | C.Lab _ -> None) moved in
        let me = List.map (function C.Op o -> B.effects o | C.Lab _ -> B.effects Nop) moved in
        let mw = List.concat_map (fun (e : B.effects) -> e.w) me and mr = List.concat_map (fun (e : B.effects) -> e.r) me in
        (* r4-arm: the flags as a resource (8) *)
        let mw = if List.exists (fun (e : B.effects) -> e.wf) me then 8 :: mw else mw
        and mr = if List.exists (fun (e : B.effects) -> e.rf) me then 8 :: mr else mr in
        let passable (o : B.op) =
          let e = B.effects o in
          let ew = if e.wf then 8 :: e.w else e.w and er = if e.rf then 8 :: e.r else e.r in
          (match o with
           | Drv { p; _ } -> not (List.mem p mp)
           | Addt _ | Sett _ | Ldi _ | Alu _ -> true
           (* r4-arm: a page read (qspi: the length's copy) *)
           | Ld _ -> !use_hoist_alu
           | Pcfg { p; _ } -> B.is_cond_port p
           | _ -> false)
          && not (List.exists (fun r -> List.mem r mw || List.mem r mr) ew)
          && not (List.exists (fun r -> List.mem r mw) er)
        in
        (* r4-arm: a label that only the transaction's untimed start
           reaches: from its entry label, no port item, wait or timer op
           and no other label on the way, and every jump to it from
           there (qspi: the length guard, BNEI to the drives). The setup
           placed there runs before the first timed op, so the ready
           cycle takes it, as the pre-run's *)
        let untimed_start l before =
          let timed (o : B.op) =
            match o with Out _ | In _ | At _ | Drv _ | Outc _ | Inc _ | Wait _ | Addt _ | Sett _ | Time _ | On _ | Off _ | Call _ | Ret -> true | _ -> false
          in
          (* the code from the nearest entry label to l, in order *)
          let rec back acc = function
            | C.Lab e :: _ when List.mem e entry_labels -> Some acc
            | x :: r -> back (x :: acc) r
            | [] -> None
          in
          match back [] before with
          | None -> false
          | Some segc ->
              let labs = l :: List.filter_map (function C.Lab x -> Some x | C.Op _ -> None) segc in
              let inside = List.filter_map (function C.Op o -> C.target o | C.Lab _ -> None) segc in
              (* no jump into the stretch from elsewhere *)
              let from_out = List.exists (fun x -> List.length (List.filter (( = ) x) targeted) <> List.length (List.filter (( = ) x) inside)) labs in
              if from_out then false
              else
                (* forward: each point reached clean (no timed op on any path from the entry), dirty, or not reached *)
                let join a b = match (a, b) with None, x | x, None -> x | Some x, Some y -> Some (x && y) in
                let mark = Hashtbl.create 8 in
                let get x = Option.value ~default:None (Hashtbl.find_opt mark x) in
                let cur =
                  List.fold_left
                    (fun cur x ->
                      match x with
                      | C.Lab x -> join cur (get x)
                      | C.Op o -> (
                          let cur = match cur with Some _ when timed o -> Some false | c -> c in
                          (match C.target o with Some t -> Hashtbl.replace mark t (join (get t) cur) | None -> ());
                          match o with B { cc = Always; _ } | Jmp _ | Done | Fail _ | Ret -> None | _ -> cur))
                    (Some true) segc
                in
                join cur (get l) = Some true
        in
        let rec seg acc = function
          | C.Op o :: r when passable o -> seg (C.Op o :: acc) r
          | C.Lab l :: r when List.mem l entry_labels -> Some (List.rev acc, C.Lab l :: r)
          | C.Lab l :: r when !use_hoist_alu && untimed_start l r -> Some (List.rev acc, C.Lab l :: r)
          | _ -> None
        in
        match seg [] out with
        | Some (between, rest) -> Some (between @ List.rev moved @ rest)
        | None -> None
      in
      (* r4-i2c: DRVs of other ports between the WAIT and the setup stay
         after the WAIT (i2c's START: SDA low, hold, SCL low, then the
         address byte's setup) *)
      let take acc rest =
        let rec go drvs acc = function
          | C.Op (Drv _ as o) :: r -> go (C.Op o :: drvs) acc r
          | C.Op o :: r when List.memq o !drive_pcfgs -> go (C.Op o :: drvs) acc r
          | C.Op (Pcfg { p; _ } as o) :: r when not (B.is_cond_port p) -> go drvs (C.Op o :: acc) r
          | C.Op ((Ldi _ | Ld _) as o) :: r -> go drvs (C.Op o :: acc) r
          | r -> (List.rev drvs, List.rev acc, r)
        in
        let drvs, moved, r = go [] acc rest in
        (* a setup's co write that a drive just before it made already *)
        let moved =
          List.filter
            (function
              | C.Op (Pcfg { p; reg = 3; sub; b }) when sub = Pm.x_co ->
                  let v15 = function B.I v -> Some (v land 15) | R _ -> None in
                  not (List.exists (function C.Op (Pcfg { p = q; reg = 3; sub = s'; b = b' }) -> q = p && s' = sub && v15 b' = v15 b && v15 b <> None | _ -> false) drvs)
              | _ -> true)
            moved
        in
        let pcfg_ports = List.filter_map (function C.Op (Pcfg { p; _ }) -> Some p | _ -> None) moved in
        let x_co_moved p = List.exists (function C.Op (Pcfg { p = q; reg = 3; sub; _ }) -> q = p && sub = Pm.x_co | _ -> false) moved in
        let ok = List.for_all (function C.Op (Drv { p; _ }) -> not (List.mem p pcfg_ports) | C.Op (Pcfg { p; _ }) -> not (x_co_moved p) | _ -> false) drvs in
        if drvs = [] then take acc rest else if ok && moved <> [] then (moved, drvs @ r) else ([], rest)
      in
      (* /r4-i2c *)
      let tails = ref [] (* r4-skip *) in
      let rec hoist out = function
        | (C.Op (Wait ({ src1; _ } as wo)) as w) :: (C.Lab l as lab) :: rest when src1 = B.src_none && not (List.mem l targeted) ->
            let moved, r = take [] rest in
            List.iter (function C.Op o -> hoisted := o :: !hoisted | C.Lab _ -> ()) moved (* r4-slots *);
            let out =
              if moved = [] then out
              else
                match to_entry moved out with
                | Some o -> o
                | None -> (
                    (* r4-i2c: a hold after a drive (START: SDA low, hold
                       t_hd_sta): the setup goes before the drive, so the
                       hold and what follows it keep their times *)
                    match out with
                    | (C.Op (Addt { b = I _; base = 1 }) as a) :: (C.Op (Drv _) as d) :: rest' -> a :: d :: List.rev_append moved rest'
                    | _ -> List.rev_append moved out)
            in
            (* r4-skip: a register test right after (on a value set
               before the wait, or by the setup moved) with a transfer's
               first item behind it: before the WAIT, the WAIT on both paths (the taken one's copy jumps on to its
               target; fb_rx: the stream's count, so the first item
               follows the edge at once) *)
            (match r with
            | C.Op (Bi ({ target = z; _ } as bo) as bi) :: (C.Op (Out _) :: _ as r') ->
                let z' = label st in
                hoisted := bi :: !hoisted;
                tails := [ C.Lab z'; C.Op (Wait wo); C.Op (Jmp { target = z }) ] @ !tails;
                hoist (lab :: w :: C.Op (Bi { bo with target = z' }) :: out) r'
            | _ -> hoist (lab :: w :: out) r)
            (* /r4-skip *)
        | x :: r -> hoist (x :: out) r
        | [] -> List.rev out
      in
      let h = hoist [] raw in
      h @ !tails
    in
    (* r4-slots: the ops moved before the WAIT run before the transfer
       starts: out of its timing trace (they were its first item's: a
       receive after the wait for its edge, the stuffed srx, was late by
       its setup) *)
    if !hoisted <> [] then (
      let moved o = List.exists (fun m -> m == o) !hoisted in
      let rec strip = function
        | Ev e -> Ev { e with pre = List.filter (fun o -> not (moved o)) e.pre }
        | Loop { body; iters } -> Loop { body = List.map strip body; iters }
      in
      List.iter (fun x -> x.x_trace <- List.map strip x.x_trace) st.xfers);
    (* /r4-slots *)
    (* /r3-b1 *)
    let placed = List.filter_map (function C.Lab l -> Some l | C.Op _ -> None) raw in
    List.iter
      (function
        | C.Op o -> (match C.target o with Some t when not (List.mem t placed) -> unsupported "barrel: internal: %s to an unplaced label" (B.show o) | _ -> ())
        | C.Lab _ -> ())
      raw;
    C.optimize ~keep raw
  in
  let persist = List.fold_left (fun m r -> m lor (1 lsl r)) 0 regs in
  let code, origin = if !optimize then Barrel_opt.run ~persist ~crc_wide ~entries:keep unopt else (unopt, []) in
  let r = {
    code = C.optimize ~keep code;
    unopt;
    persist;
    origin;
    attr = st.attr;
    timed_ops = st.timed_ops;
    entries;
    xfers = List.rev st.xfers;
    ports = List.length st.used;
    nets = List.length st.cn.net;
    clocks = List.length st.clocks;
    watches = Cond_net.size st.cn;
    lows = List.length (Cond_net.lows st.cn);
    sflags = List.length st.cn.flags;
    ons = st.max_ons;
    page = st.page;
    tables = st.tables;
    polys = st.polys;
    promoted = List.length regs;
    issues = st.issues;
    layout =
      (let ids s = if s = "-" then [] else List.map int_of_string (String.split_on_char ',' s) in
       let pin id = Hashtbl.find_opt st.pins id in
       {
         Barrel_layout.homes =
           Hashtbl.fold
             (fun k h acc ->
               ( k,
                 match h with
                 (* r3-b1: a promoted word's host home is its shadow *)
                 | Hreg r -> (match List.assoc_opt r shadows with Some o -> Barrel_layout.Page o | None -> Barrel_layout.Reg r)
                 (* /r3-b1 *)
                 | Hpage o -> Page o )
               :: acc)
             st.homes [];
         chans = st.chans;
         ports =
           List.map
             (fun (key, _) ->
               match String.split_on_char '/' key with
               | [ tx; rx; ck ] -> (List.filter_map pin (ids tx), List.filter_map pin (ids rx), (match ids ck with [ c ] -> pin c | _ -> None))
               | _ -> ([], [], None))
             st.ports;
         tables = List.rev st.table_data;
         nets = st.cn.net;
         conds =
           List.mapi
             (fun k (e : Cond_net.entry) ->
               let src : Cond_net.src -> Barrel_layout.csrc = function
                 | Pin p -> (match pin p.pin_id with Some c when c >= 0 -> Cpin c | _ -> unsupported "barrel: a watched pin %s is not on a port" p.pin_name)
                 | Flag v -> Cflag (Option.get (List.find_index (( = ) v) st.cn.flags))
                 | Ent j -> Cent j
                 | Zero -> Czero
               in
               {
                 Barrel_layout.a = src e.a;
                 b = src e.b;
                 lut = e.lut;
                 held = e.mode = Held;
                 count_to = e.mode = Count_to (* r3-g *);
                 thr = (match e.thr with Static n -> n | Runtime _ -> 0);
                 ts = e.tick;
                 low = Cond_net.low st.cn k;
                 pair = e.pair;
                 filt = e.filt;
                 owned = List.mem k st.cn.fired || e.restarts <> [] || (match e.thr with Runtime _ -> true | Static _ -> false);
               })
             st.cn.es;
         flags = List.length st.cn.flags;
         co = st.co_pins;
         boot =
           List.rev_map
             (fun (port, (c : pconf)) ->
               (* r4-i2c: an open-drain clock resting low (i2c's SCL) is
                  released at reset, as the reference's pins are: no co
                  at boot (its transfer's configuration sets it) *)
               let od_low (k, v) = k = Pm.x_co && v land 8 <> 0 && v land 2 = 0 in
               (port, c.mode land (Pm.idle_lvl lor Pm.idle_drv lor Pm.od), List.filter (fun ((k, _) as x) -> k = Pm.x_co && not (od_low x)) c.ext))
             st.boot;
         cond_init (* r3-de *);
         pneeds = List.sort compare (List.map (fun (p, (m, x)) -> (p, m, x)) st.pneeds);
         lx =
           (* lx-data *)
           {
             Barrel_layout.arrays =
               List.filter_map
                 (fun (_, ((t : table), off)) ->
                   match t.tkind with
                   | `Const _ -> None
                   | `Var | `Param -> Some (t.tbl_name, t.elt, t.len, off - Barrel_layout.page_rel, t.tkind = `Param))
                 (List.rev st.lxd.arrs);
             shared = List.rev st.lxd.sh;
             flag_ids = st.cn.flags;
           }
           (* /lx-data *);
         cursor = List.map (fun (c : channel) -> c.chan_id) st.rw;
         thrs = st.thrs;
       });
  } in
  !on_lowered st r;
  r

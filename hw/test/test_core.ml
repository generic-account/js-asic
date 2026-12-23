(* The control core (hw/src/core.ml) at Isa.default, run on programs built
   from Isa words, with real channels (hw/src/chan_port.ml: flop FIFOs and
   frame buffers) and a behavioural bit unit (below) on Bit_port.

   Traces: one entry per cycle from the start (X0 = cycle 0), "pc" and the
   cycle's kind: R run, T timed step, s stalled, X the end. Logs: "n what",
   n the cycle from X0. *)
open! Base
open Hardcaml
module Isa = Js_asic.Isa
module Map = Js_asic.Core.Map
module Chan_port = Js_asic.Chan_port

let p = Isa.default

module K = Js_asic.Core.Make (struct
    let p = p
    let base = 0
  end)

module Port = K.Port

(* ch0 from_host 32 bits (2 entries), ch1 to_host 32 bits, ch2 from_host
   16, ch3 to_host 16 (flop FIFOs, 4 words); ch4 from_host, ch5 to_host:
   frame buffers of 16-bit words, 8 deep. *)
let slots : Chan_port.slot list =
  [ { dir = From_host; kind = Flop; width = 32; depth = 4 }
  ; { dir = To_host; kind = Flop; width = 32; depth = 4 }
  ; { dir = From_host; kind = Flop; width = 16; depth = 4 }
  ; { dir = To_host; kind = Flop; width = 16; depth = 4 }
  ; { dir = From_host; kind = Frame { entries = 16 }; width = 16; depth = 8 }
  ; { dir = To_host; kind = Frame { entries = 16 }; width = 16; depth = 8 }
  ]
;;

module Ch = Chan_port.Make (struct
    let p = p
    let base = 0
    let slots = slots
  end)

module W = struct
  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Js_asic.Reg_bus.Master.t [@rtlprefix "bus_"]
      ; pin_level : 'a [@bits p.pins]
      ; bit : 'a Port.Of_bit.t [@rtlprefix "bit_"]
      ; bch : 'a Ch.Port.To_chan.t [@rtlprefix "bch_"]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { core : 'a K.O.t [@rtlprefix "core_"]
      ; chan : 'a Ch.Port.Of_chan.t [@rtlprefix "chan_"]
      ; rdata : 'a [@bits 8]
      ; pc : 'a [@bits p.pc_bits]
      ; running : 'a
      ; x : 'a
      ; act : 'a
      ; acting : 'a
      ; run : 'a
      ; cut : 'a
      ; commit : 'a
      ; ec : 'a [@bits p.elapsed_bits]
      ; armed : 'a [@bits p.on_entries]
      }
    [@@deriving hardcaml]
  end

  let create (i : _ I.t) =
    let open Signal in
    let count = List.init p.channels ~f:(fun _ -> wire K.count_bits) in
    let entry = wire 16
    and ovf = wire p.channels
    and unf = wire p.channels in
    let o, (m : K.monitor) =
      K.create_with_monitor
        Js_asic.Prog_store.model
        { K.I.clock = i.clock
        ; clear = i.clear
        ; bus = i.bus
        ; pin_level = i.pin_level
        ; chan_count = count
        ; chan_entry = entry
        ; chan_ovf = ovf
        ; chan_unf = unf
        ; bit = i.bit
        }
    in
    let c =
      Ch.create
        { Ch.I.clock = i.clock
        ; clear = i.clear
        ; bus = i.bus
        ; ch = o.chan_ch
        ; j = o.chan_j
        ; remove = o.chan_remove
        ; push = o.chan_push
        ; push_data = o.chan_push_data
        ; bit = i.bch
        }
    in
    List.iter2_exn count c.count ~f:( <== );
    entry <== c.entry;
    ovf <== c.ovf;
    unf <== c.unf;
    { O.core = o
    ; chan = c.chan
    ; rdata = o.bus.rdata |: c.bus.rdata
    ; pc = m.pc
    ; running = m.running
    ; x = m.x
    ; act = m.act
    ; acting = m.acting
    ; run = m.run
    ; cut = m.cut
    ; commit = m.commit
    ; ec = m.ec
    ; armed = m.armed
    }
  ;;
end

module Sim = Cyclesim.With_interface (W.I) (W.O)

(* ------------------------------------------------------------------ *)
(* Bit unit stand-in                                                   *)
(* ------------------------------------------------------------------ *)

(* An item is current from its push (an empty queue) or from the cycle
   after the one before completes; it lasts [d] cycles (bits x
   [bit_time], at least 1) and completes at r, its last cycle (a
   candidate E). A DATA received writes [rx] into its register at r. A
   STREAM sender's word i is due at D_i = start + 16 i x bit_time: taken
   there (the real channel's cursor word) if AV at the read before (D_i -
   1; the first word: as shown at S); else an underrun: with ELSE a leaf
   event at D_i - 1 (later words only), without it UNF at D_i and 0s.
   The transfer retires (R) in the first cycle its queue is empty or its
   last item completes while the core shows [finish]: takes commit, the
   grid stays live, the lines release [release_delay] cycles later. A
   cut, the end or an event drops the queue, rewinds the takes and
   releases. Scripted inputs ([events], [tags]) are keyed by the cycle
   from X0. *)
type item =
  { d : int
  ; hs : bool
  ; wr : (int * int) option
  ; stream : (int * int * bool) option (* channel, words, else *)
  ; leaf : int (* the leaf column's target *)
  }

type tb =
  { sim : Sim.t
  ; mutable cycle : int
  ; mutable pins : int
  ; mutable tags : (int * (int * int)) list (* cycle, (first register, count) *)
  ; mutable queue : item list
  ; mutable head_start : int
  ; mutable receiving : bool
  ; mutable held : bool (* a transfer started, not retired *)
  ; mutable grid : bool
  ; mutable release_at : int
  ; mutable release_delay : int
  ; mutable events : (int * int) list (* cycle, vector *)
  ; mutable bit_time : int
  ; mutable rx : int
  ; mutable taken : int (* stream words taken, not committed *)
  ; mutable avail : int (* Of_chan.avail as shown in the cycle before *)
  ; mutable trace : string list (* newest first *)
  ; mutable log : string list (* newest first *)
  ; mutable show_pins : bool (* pins 3 and 2 in the trace: 0, 1, z *)
  ; mutable x0 : int
  ; mutable xend : int
  }

let b2 = Bits.to_bool
let bi x = Bits.to_int !x

let nop_word =
  { Isa.head = { nx = Seq; t = 0; mid = 0 }
  ; body = Run { c = { inv = false; src = False }; dl = 0; inf = false; op = Nop }
  }
;;

let duration tb (it : Isa.item) =
  let bits =
    match it.payload with
    | Skip (N n) -> n
    | Const { len; reps; _ } -> len * reps
    | Data { len; _ } -> len
    | Stream { words = N n; _ } -> 16 * n
    | _ -> 1
  in
  Int.max 1 (bits * tb.bit_time)
;;

let rel tb = tb.cycle - tb.x0

(* One cycle; [write] is a host write (addr, data), [read] a read address. *)
let step ?write ?read tb =
  let i = Cyclesim.inputs tb.sim in
  let now = Cyclesim.outputs tb.sim in
  let word =
    try Isa.decode p (Bits.to_int64 !(now.core.bit.word)) with
    | _ -> nop_word
  in
  let log fmt = Printf.ksprintf (fun s -> tb.log <- Printf.sprintf "%3d %s" (rel tb) s :: tb.log) fmt in
  let is_start = match word.body with Item { st = Some _; _ } -> true | _ -> false in
  let continues = tb.grid && is_start in
  let finish = b2 !(now.core.bit.finish) in
  let avail_now = bi now.chan.avail in
  let head = List.hd tb.queue in
  let completes = match head with Some h -> tb.head_start + h.d - 1 <= tb.cycle | None -> false in
  let retire =
    tb.held && finish && (List.is_empty tb.queue || (List.length tb.queue = 1 && completes))
  in
  let stream_at c =
    match head with
    | Some { stream = Some (ch, n, els); _ } ->
      let per = 16 * tb.bit_time
      and o = c - tb.head_start in
      if o >= 0 && o % per = 0 && o / per < n then Some (ch, o / per, els) else None
    | _ -> None
  in
  let has av ch = (av lsr ch) land 1 = 1 in
  (* a word due now: AV at the read before (the first: shown at S) *)
  let due = stream_at tb.cycle in
  let av_ok =
    match due with
    | Some (ch, 0, _) -> has avail_now ch
    | Some (ch, _, _) -> has tb.avail ch
    | None -> true
  in
  (* an ELSE underrun of the word due next: a leaf event at its read before *)
  let else_underrun =
    match stream_at (tb.cycle + 1) with
    | Some (ch, idx, true) when idx > 0 -> not (has avail_now ch)
    | _ -> false
  in
  let ev =
    match List.Assoc.find tb.events ~equal:Int.equal (rel tb) with
    | Some v -> Some v
    | None when else_underrun -> Some (Option.value_exn head).leaf
    | None -> None
  in
  let bu = i.bit in
  let set r v = r := Bits.of_int ~width:(Bits.width !r) v in
  let setb r v = r := Bits.of_bool v in
  setb bu.room (List.length tb.queue < p.queue);
  setb bu.continues continues;
  setb bu.released (((not tb.held) && tb.cycle >= tb.release_at) || (retire && tb.release_delay = 0));
  setb bu.active (not (List.is_empty tb.queue));
  setb bu.hs_done (completes && (Option.value_exn head).hs);
  setb bu.e (completes || Option.is_some ev);
  setb bu.event (Option.is_some ev);
  set bu.vector (Option.value ev ~default:0);
  let wr = if completes then Option.bind head ~f:(fun h -> h.wr) else None in
  setb bu.rf_we (Option.is_some wr);
  set bu.rf_waddr (Option.value_map wr ~default:0 ~f:fst);
  set bu.rf_wdata (Option.value_map wr ~default:0 ~f:snd);
  set i.pin_level tb.pins;
  let tag = List.Assoc.find tb.tags ~equal:Int.equal (rel tb) in
  setb bu.tag (Option.is_some tag);
  set bu.tag_lo (Option.value_map tag ~default:0 ~f:fst);
  set bu.tag_n (Option.value_map tag ~default:0 ~f:snd);
  let bc = i.bch in
  set bc.ch (match due with Some (ch, _, _) -> ch | None -> 0);
  List.iter [ bc.take; bc.push; bc.commit; bc.rewind ] ~f:(fun r -> setb r false);
  set bc.unf 0;
  let bus = i.bus in
  setb bus.write (Option.is_some write);
  setb bus.read (Option.is_some read);
  (match write, read with
   | Some (a, d), _ ->
     set bus.addr a;
     set bus.wdata d
   | None, Some a -> set bus.addr a
   | None, None -> ());
  (* the core's strobes of this cycle, then the bit unit's to the channels *)
  Cyclesim.cycle_check tb.sim;
  Cyclesim.cycle_before_clock_edge tb.sim;
  let o = Cyclesim.outputs ~clock_edge:Before tb.sim in
  let c = o.core in
  let cut = b2 !(c.bit.cut) || b2 !(c.bit.stop) in
  let pushed = b2 !(c.bit.push) in
  let ev = if cut then None else ev in
  let completes = completes && not cut in
  (* a stream pushed into an empty queue: its first word is due now *)
  let due, av_ok =
    match due, word.body with
    | None, Item { payload = Stream { ch; words = N n; _ }; _ } when pushed && List.is_empty tb.queue && n > 0 ->
      Some (ch, 0, false), has avail_now ch
    | _ -> due, av_ok
  in
  let take = Option.is_some due && av_ok && (not cut) && Option.is_none ev in
  let unf =
    match due with
    | Some (ch, _, false) when (not av_ok) && not cut -> 1 lsl ch
    | _ -> 0
  in
  let commit = retire && not cut in
  let rewind = cut || Option.is_some ev in
  set bc.ch (match due with Some (ch, _, _) -> ch | None -> 0);
  setb bc.take take;
  setb bc.commit commit;
  setb bc.rewind rewind;
  set bc.unf unf;
  Cyclesim.cycle_before_clock_edge tb.sim;
  let data = Bits.to_int (Bits.sel_bottom !(o.chan.data) 32) in
  Cyclesim.cycle_at_clock_edge tb.sim;
  Cyclesim.cycle_after_clock_edge tb.sim;
  tb.avail <- avail_now;
  if b2 !(o.running)
  then (
    let kind =
      if b2 !(o.x) then "X" else if b2 !(o.run) then "R" else if b2 !(o.acting) then "T" else "s"
    in
    let pins =
      if tb.show_pins
      then (
        let v = bi c.pin_value
        and e = bi c.pin_enable in
        let one n = if (e lsr n) land 1 = 0 then "z" else Int.to_string ((v lsr n) land 1) in
        Printf.sprintf "(%s%s)" (one 3) (one 2))
      else ""
    in
    tb.trace <- Printf.sprintf "%d%s%s" (bi o.pc) kind pins :: tb.trace;
    if b2 !(o.x) then tb.xend <- tb.cycle);
  if b2 !(c.chan_push)
  then
    log "push ch%d[%d] %04x%s" (bi c.chan_ch) (bi c.chan_j) (bi c.chan_push_data)
      (if b2 !(c.chan_push_last) then " last" else "");
  if b2 !(c.chan_remove) then log "remove ch%d" (bi c.chan_ch);
  if b2 !(o.commit) then log "commit";
  if b2 !(c.bit.cut) then log "cut";
  if pushed then log "item %s" (Isa.show word);
  if completes then log "item done";
  if Option.is_some ev then log "event -> %d" (Option.value_exn ev);
  if unf <> 0 then log "underrun, 0s";
  if take then log "take %04x" data;
  if retire && not cut
  then (
    log "R";
    if tb.taken + Bool.to_int take > 0 then log "commit %d" (tb.taken + Bool.to_int take);
    tb.taken <- 0;
    tb.held <- false;
    tb.grid <- true;
    tb.release_at <- tb.cycle + tb.release_delay)
  else if take
  then tb.taken <- tb.taken + 1;
  if completes
  then (
    tb.queue <- List.tl_exn tb.queue;
    tb.head_start <- tb.cycle + 1);
  if cut || Option.is_some ev
  then (
    tb.queue <- [];
    tb.grid <- false;
    if tb.taken > 0 then log "rewind %d" tb.taken;
    tb.taken <- 0;
    tb.release_at <- Int.min tb.release_at (tb.cycle + 1);
    tb.held <- false);
  (* a timed step that does not continue the grid ends it *)
  (match word.body with
   | Timed { cont = false; _ } when b2 !(o.act) -> tb.grid <- false
   | _ -> ());
  if pushed
  then (
    match word.body with
    | Item { payload = Until { header = true; _ }; _ } -> log "UD loaded"
    | Item it ->
      if Option.is_some it.st
      then (
        if not continues then tb.receiving <- Poly.equal it.st (Some Receive);
        tb.held <- true);
      let wr =
        match it.payload with
        | Data { src = Reg r; _ } when tb.receiving -> Some (Isa.reg_index p r, tb.rx)
        | _ -> None
      in
      let stream =
        match it.payload with
        | Stream { ch; words = N n; has_else; _ } -> Some (ch, n, has_else)
        | _ -> None
      in
      let leaf =
        match word.head.nx with
        | Br -> bi c.bit.pc + 1
        | _ -> word.head.t
      in
      if List.is_empty tb.queue then tb.head_start <- Int.max tb.cycle tb.head_start;
      tb.queue <- tb.queue @ [ { d = duration tb it; hs = it.hs; wr; stream; leaf } ];
      if take then tb.taken <- tb.taken + 0
    | _ -> ());
  tb.cycle <- tb.cycle + 1;
  o
;;

let create () =
  let sim = Sim.create W.create in
  let tb =
    { sim
    ; cycle = 0
    ; pins = 0
    ; tags = []
    ; queue = []
    ; head_start = 0
    ; receiving = false
    ; held = false
    ; grid = false
    ; release_at = 0
    ; release_delay = 0
    ; events = []
    ; bit_time = 1
    ; rx = 0xa5
    ; taken = 0
    ; avail = 0
    ; trace = []
    ; log = []
    ; show_pins = false
    ; x0 = 0
    ; xend = 0
    }
  in
  let i = Cyclesim.inputs sim in
  i.clear := Bits.vdd;
  Cyclesim.cycle sim;
  i.clear := Bits.gnd;
  tb
;;

(* ------------------------------------------------------------------ *)
(* Host                                                                *)
(* ------------------------------------------------------------------ *)

let write tb a d = ignore (step tb ~write:(a, d) : _ W.O.t)

let read tb a =
  ignore (step tb ~read:a : _ W.O.t);
  ignore (step tb : _ W.O.t);
  bi (Cyclesim.outputs ~clock_edge:Before tb.sim).rdata
;;

let idle tb n =
  for _ = 1 to n do
    ignore (step tb : _ W.O.t)
  done
;;

let addr ?e name b = Map.addr p name ?e b

(* Write entry [e] of region [name], low byte first. *)
let write_entry tb ?e name v =
  let r = Map.find p name in
  for b = 0 to r.stride - 1 do
    write tb (addr ?e name b) ((v lsr (8 * b)) land 0xff)
  done
;;

let reg_addr r = addr "rf" (2 * Isa.reg_index p r)
let read16 tb a = read tb a lor (read tb (a + 1) lsl 8)
let write16 tb a v = write tb a (v land 0xff); write tb (a + 1) (v lsr 8)
let get tb r = read16 tb (reg_addr r)
let set tb r v = write16 tb (reg_addr r) v
let flag tb f = (read tb (addr "fl" (f / 8)) lsr (f % 8)) land 1

let set_flag tb f v =
  let b = read tb (addr "fl" (f / 8)) in
  write tb (addr "fl" (f / 8)) (if v then b lor (1 lsl (f % 8)) else b land lnot (1 lsl (f % 8)))
;;

let load tb ?(at = 0) words =
  List.iteri words ~f:(fun n w ->
    let x = Isa.encode p w in
    for b = 0 to 7 do
      write tb (addr "prog" ((8 * (at + n)) + b)) (Int64.to_int_exn (Int64.( land ) (Int64.shift_right_logical x (8 * b)) 0xffL))
    done)
;;

let status tb =
  let s = read tb (addr "status" 0) in
  String.concat
    ~sep:" "
    (List.filter_opt
       [ Option.some_if (s land 1 <> 0) "busy"
       ; Option.some_if (s land 2 <> 0) "done"
       ; Option.some_if (s land 4 <> 0) (Printf.sprintf "failed %d" (read tb (addr "status" 1)))
       ; Option.some_if (s land 8 <> 0) "stopped"
       ])
;;

let ctrl = addr "ctrl" 0
let stop_ctrl = 0x40

(* Channels: the core's entry (DIR FB WB DEPTH TR_EN, THR0 or TR's CP i),
   the host's DATA. *)
let chan_entry tb ?(thr0 = 1) ?tr c =
  let s = List.nth_exn slots c in
  let dir = match s.dir with From_host -> 0 | To_host -> 1 in
  let fb = match s.kind with Flop -> 0 | Frame _ -> 1 in
  let thr = match tr with None -> thr0 lsl Map.thr0_lo p | Some i -> (1 lsl Map.tr_lo p) lor (i lsl Map.thr0_lo p) in
  write_entry tb ~e:c "channel"
    (dir lor (fb lsl 1) lor ((s.width - 1) lsl Map.wb_lo) lor ((s.depth - 1) lsl Map.depth_lo) lor thr)
;;

let data_at c = List.nth_exn (Chan_port.regions p slots) c
let bytes_of c = ((List.nth_exn slots c).width + 7) / 8
let is_frame c = match (List.nth_exn slots c).kind with Frame _ -> true | Flop -> false

(* A word into from_host channel [c] (frame buffers: strobes 32 apart). *)
let host_push tb c v =
  for b = 0 to bytes_of c - 1 do
    write tb (data_at c) ((v lsr (8 * b)) land 0xff);
    if is_frame c then idle tb 31
  done
;;

let host_pop tb c =
  List.foldi (List.init (bytes_of c) ~f:Fn.id) ~init:0 ~f:(fun _ acc b ->
    let v = read tb (data_at c) in
    if is_frame c then idle tb 30;
    acc lor (v lsl (8 * b)))
;;

let level tb c = if is_frame c then read tb (data_at c + 1) else read tb (data_at c + bytes_of c)
let chan_status tb c = read tb (addr "chan" c)

let create () =
  let tb = create () in
  List.iteri slots ~f:(fun c _ -> chan_entry tb c);
  tb
;;

(* Start transaction [k] (entry[k] := [entry], None: kept) and run until the end, at
   most [max] cycles; [each] is called before every cycle with the cycle
   number from X0 and may return a bus write. *)
let go ?(k = 0) ?(entry = Some 0) ?(max = 300) ?(each = fun _ -> None) tb =
  Option.iter entry ~f:(write tb (addr "entry" ~e:k 0));
  tb.trace <- [];
  tb.log <- [];
  tb.x0 <- tb.cycle + 1;
  write tb ctrl (0x80 lor k);
  let rec loop n =
    if n < max
    then (
      let o = step ?write:(each (tb.cycle - tb.x0)) tb in
      if b2 !(o.running) then loop (n + 1))
  in
  loop 0
;;

let cycles tb = tb.xend - tb.x0
let print_trace tb = Stdio.printf "%s\n" (String.concat ~sep:" " (List.rev tb.trace))
let print_log tb = List.iter (List.rev tb.log) ~f:(Stdio.printf "%s\n")

let log_line ?(drop = [ "item " ]) tb =
  String.concat ~sep:", "
    (List.filter_map (List.rev tb.log) ~f:(fun s ->
       let s = String.strip s in
       Option.some_if (not (List.exists drop ~f:(fun d -> String.is_substring s ~substring:d))) s))
;;

(* ------------------------------------------------------------------ *)
(* Words                                                               *)
(* ------------------------------------------------------------------ *)

let hd ?(nx = Isa.Seq) ?(t = 0) ?(mid = 0) () = { Isa.nx; t; mid }
let src s = { Isa.inv = false; src = s }
let nsrc s = { Isa.inv = true; src = s }
let ff = src False

let run ?nx ?t ?mid ?(c = ff) ?(dl = 0) ?(inf = false) op =
  { Isa.head = hd ?nx ?t ?mid (); body = Run { c; dl; inf; op } }
;;

let imm ?nx ?t ?mid ?(dl = 0) ?(inf = false) op = { Isa.head = hd ?nx ?t ?mid (); body = Imm { dl; inf; op } }

let timed ?nx ?t ?mid ?(c = ff) ?elapsed ?(cont = false) len =
  { Isa.head = hd ?nx ?t ?mid (); body = Timed { c; len; elapsed; cont } }
;;

(* A hold always times out: NX = JMP to [t]. *)
let hold ?mid ~t len = timed ~nx:Jmp ~t ?mid len

let item ?nx ?t ?mid ?(rc = 0) ?(rx = false) ?(hs = false) ?st payload =
  { Isa.head = hd ?nx ?t ?mid (); body = Item { rc; rx; hs; st; payload } }
;;

let nop ?nx ?t ?mid ?dl () = run ?nx ?t ?mid ?dl Nop
let done_ = run ~nx:Done Nop
let fail n = run ~nx:Fail ~t:n Nop
let r n = Isa.R n
let mov ?dl ?inf d v = imm ?dl ?inf (Ilogic { d; a = Zero; imm = v; w = 16; lut = 0b1010 })
let move ?dl d a = run ?dl (Logic { d; a = Zero; b = a; w = 16; lut = 0b1010 })

let cmp ?(neg = false) ?(inv_b = false) ?(chain = false) ?(w = 16) f a b kind =
  Isa.Cmp { f = Some f; a; b; kind; neg; inv_b; chain; w }
;;

let eq f = cmp f Zero Zero Eq
let add ?(cin = Isa.C0) ?(inv_a = false) ?(inv_b = false) ?(w = 16) d a b = Isa.Add { d; a; b; w; cin; inv_a; inv_b }
let fsh ?(accum = false) ?(inv = false) ?(lo = 0) ?(w = 16) d a k = Isa.Fsh { d; a; k; lo; w; accum; inv }
let fshp ?(left = false) ?(hi = false) ?(one = false) ?(w = 16) d a b = Isa.Fshp { d; a; b; w; left; hi; one }
let mux ?pr ?(inv_a = false) ?(inv_b = false) ?(w = 16) d a b = Isa.Mux { d; a; b; pr; inv_a; inv_b; w }
let sel ?(inv = false) ?(w = 16) d a b = Isa.Sel { d; a; b; inv; w }
let drv pin level = run (Drv { pin; level })
let pop ?(ch = 0) ?(wait = false) ?(last = false) ?(k = 0) ?(w = 16) d j = run (Pop { d; ch; j; last; wait; k; w })

(* ~on entry e: condition and target; set k (1-based): its armed mask *)
let on_entry tb e c target = write_entry tb ~e "on" (Isa.cond_value p c lor (target lsl Isa.cond_bits p))
let set_entry tb k ~arm = write_entry tb ~e:(k - 1) "set" arm
let set1 tb = set_entry tb 1 ~arm:1
let pin_at changes n = List.iter changes ~f:(fun (m, f) -> if m = n then f ())

(* ------------------------------------------------------------------ *)
(* Words, ops                                                          *)
(* ------------------------------------------------------------------ *)

let%expect_test "every NX" =
  let tb = create () in
  load
    tb
    [ nop () (* 0 SEQ *)
    ; nop ~nx:Next () (* 1 NEXT *)
    ; nop ~nx:Jmp ~t:5 () (* 2 JMP 5 *)
    ; nop ()
    ; nop ()
    ; nop ~nx:Call ~t:10 () (* 5 CALL 10, LR = 6 *)
    ; run ~nx:Br ~t:8 ~c:(src (Flag 0)) ~dl:1 (eq 0) (* 6 BR taken *)
    ; nop ()
    ; run ~nx:Br ~t:3 ~c:(src (Flag 1)) ~dl:1 (cmp ~neg:true 1 Zero Zero Eq) (* 8 BR not taken *)
    ; done_ (* 9 DONE: a pure end word *)
    ; nop ~nx:Ret () (* 10 RET *)
    ];
  go tb;
  print_trace tb;
  Stdio.printf "%s, %d cycles\n" (status tb) (cycles tb);
  (* FAIL with an op: the end is the cycle after; its error index *)
  load tb [ nop ~dl:1 (); run ~nx:Fail ~t:0x2a ~dl:2 Nop ];
  go tb;
  print_trace tb;
  Stdio.printf "%s, %d cycles\n" (status tb) (cycles tb);
  [%expect {|
    0R 1R 2R 5R 10R 6R 6R 8R 8R 9X
    done, 9 cycles
    0R 0R 1R 1R 1R 1X
    failed 42, 5 cycles
    |}]
;;

(* Cycles per word, in order: "pc:n" (the X cycle not counted). *)
let per_word tb =
  let rec go acc = function
    | [] -> List.rev acc
    | x :: rest ->
      let pc = String.rstrip ~drop:Char.is_alpha x in
      (match acc with
       | (q, n) :: acc' when String.equal q pc -> go ((q, n + 1) :: acc') rest
       | _ -> go ((pc, 1) :: acc) rest)
  in
  List.filter (List.rev tb.trace) ~f:(fun s -> not (String.is_suffix s ~suffix:"X"))
  |> go []
  |> List.map ~f:(fun (q, n) -> Printf.sprintf "%s:%d" q n)
  |> String.concat ~sep:" "
;;

let check what got want =
  Stdio.printf "%-30s %04x %s\n" what got (if got = want then "ok" else Printf.sprintf "BAD, want %04x" want)
;;

let%expect_test "every ALU op: results and cycles (1 + DL)" =
  let tb = create () in
  List.iter
    [ 0, 0x1234; 1, 0x00ff; 2, 0xf00f; 3, 0x8001; 4, 0x0005; 5, 0x1000; 6, 4; 7, 0x14; 8, 0xa5a5; 9, 0x30 ]
    ~f:(fun (n, v) -> set tb (r n) v);
  let logic ?(w = 16) d a b lut = run (Logic { d; a; b; w; lut }) in
  let c ?dl ?c x = run ?dl ?c x in
  let prog =
    [ "add", 10, 0x1333, c ~dl:1 (add (r 10) (r 0) (r 1))
    ; "add ~b + 1 (sub)", 11, 0x1135, c (add (r 11) (r 0) (r 1) ~cin:C1 ~inv_b:true)
    ; "imm add (carry out)", 12, 0x0010, imm ~dl:2 (Iadd { d = r 12; a = r 2; imm = 0x1001; w = 16; cin = C0; inv_a = false })
    ; "add 0 + 0 + CY", 13, 1, c (add (r 13) Zero Zero ~cin:Cy)
    ; "imm add /8", 14, 0x33, imm (Iadd { d = r 14; a = r 0; imm = 0xff; w = 8; cin = C0; inv_a = false })
    ; "logic and", 15, 0x0034, logic (r 15) (r 0) (r 1) 0b1000
    ; "logic xor", 16, 0xe23b, logic (r 16) (r 0) (r 2) 0b0110
    ; "imm logic load", 17, 0xbeef, mov (r 17) 0xbeef
    ; "logic not /12", 18, 0x0dcb, logic ~w:12 (r 18) (r 0) Zero 0b0011
    ; "fsh (b:a) >> 4", 19, 0xf123, c (fsh (r 19) (r 0) 4)
    ; "fsh, fsh accum (concat)", 20, 0x34ff, c (fsh ~lo:8 (r 20) Zero 8)
    ; "", 20, 0x34ff, c (fsh ~accum:true ~w:8 (r 20) (r 1) 0)
    ; "fshp right, s 4", 21, 0xf123, c (fshp (r 21) (r 0) (r 6))
    ; "fshp left hi, s 4", 22, 0x0ff1, c (fshp ~left:true ~hi:true (r 22) (r 0) (r 6))
    ; "fshp left, s 4", 23, 0x2340, c (fshp ~left:true (r 23) (r 0) (r 6))
    ; "fshp right, s 20", 24, 0x000f, c (fshp (r 24) (r 0) (r 7))
    ; "fshp right one, s 4", 25, 0x0123, c (fshp ~one:true (r 25) (r 0) (r 6))
    ; "fshp left hi, s 20", 26, 0x2340, c (fshp ~left:true ~hi:true (r 26) (r 0) (r 7))
    ; "fshp right hi, s 4", 27, 0x000f, c (fshp ~hi:true (r 27) (r 0) (r 6))
    ; "fshp s >= 32", 28, 0x0000, c (fshp (r 28) (r 0) (r 9))
    ; "mux by f0 (set: 1)", 29, 0x1234, c ~c:(src True) (mux (r 29) (r 0) (r 1))
    ; "sel: PR := 4, d := b", 30, 0x00ff, c (sel (r 30) (r 6) (r 1))
    ; "mux pr >= 3", 31, 0x1234, c (mux ~pr:3 (r 31) (r 0) (r 1))
    ]
  in
  (* a second program (the RF is full): PR = 4 still *)
  let prog2 =
    [ "mux pr >= 5, ~b /8", 9, 0x0000, c (mux ~pr:5 ~inv_b:true ~w:8 (r 9) (r 0) (r 1))
    ; "imm mux by true", 5, 0x5555, imm (Imux { d = r 5; a = r 0; imm = 0x5555; sel = By (src True) })
    ; "imm mux by false", 3, 0x1234, imm (Imux { d = r 3; a = r 0; imm = 0x5555; sel = By ff })
    ; "imm mux pr >= 4", 2, 0x5555, imm (Imux { d = r 2; a = r 0; imm = 0x5555; sel = Pr_ge 4 })
    ; "imm mux pr >= 5", 1, 0x1234, imm (Imux { d = r 1; a = r 0; imm = 0x5555; sel = Pr_ge 5 })
    ; "bset 15 := true", 10, 0x9234, c (Bset { d = r 10; a = r 0; k = 15; c = src True })
    ; "bset 4 := ~true", 11, 0x1224, c (Bset { d = r 11; a = r 0; k = 4; c = nsrc True })
    ; "imm sel /3: PR := 4, d := imm", 12, 0x7777, imm (Isel { d = r 12; a = r 6; imm = 0x7777; inv = false; w = 3 })
    ; "fsh ~ [4, 12)", 13, 0x0dc0, c (fsh ~inv:true ~lo:4 ~w:12 (r 13) (r 0) 0)
    ; "add ~a + 1 (neg)", 14, 0xedcc, c (add ~inv_a:true (r 14) (r 0) Zero ~cin:C1)
    ]
  in
  let flags =
    [ run ~dl:2 (cmp 0 (r 0) (r 0) Eq)
    ; run (cmp ~neg:true 1 (r 0) (r 0) Eq) (* NE: 0 *)
    ; run (cmp 2 (r 6) (r 0) Lt) (* 4 < 0x1234 *)
    ; run (cmp ~neg:true 3 (r 6) (r 0) Lt) (* GE: 0 *)
    ; run (cmp 4 (r 0) (r 6) Gt)
    ; run (cmp ~w:4 5 (r 0) (r 6) Gt) (* 4 > 4 on bits [0, 4): 0 *)
    ; imm (Icmp { f = Some 6; a = r 3; imm = 0x8002; kind = Lt; neg = false; chain = false })
    ; run (cmp 7 (r 0) (r 2) Lt) (* 0x1234 < 0xf00f *)
    ; run (cmp ~chain:true 7 (r 1) (r 3) Lt) (* (00ff:1234) < (8001:f00f) *)
    ; run (cmp 8 (r 0) (r 5) Lt)
    ; run (cmp ~chain:true 8 (r 4) (r 4) Lt) (* (0005:1234) < (0005:1000): 0 *)
    ; run (cmp 9 (r 4) (r 4) Eq)
    ; run (cmp ~chain:true 9 (r 0) (r 0) Eq)
    ; run (Btst { f = 10; a = r 0; k = 2; inv = false })
    ; run (Btst { f = 11; a = r 0; k = 0; inv = true })
    ; run ~c:(src (Flag 10)) (Fop { f = 12; x = Flag 0; y = Flag 3; lut = 0x40 }) (* z x ~y *)
    ; run ~c:(src (Flag 10)) (Fop { f = 13; x = Flag 0; y = Flag 3; lut = 0xbf })
    ; run (cmp ~inv_b:true 14 (r 0) (r 6) Gt) (* 0x1234 > ~4 = 0xfffb: 0 *)
    ]
  in
  load tb (flags @ List.map prog ~f:(fun (_, _, _, w) -> w) @ [ nop ~dl:3 (); done_ ]);
  go tb;
  Stdio.printf "%s; %s, %d cycles\n" (per_word tb) (status tb) (cycles tb);
  let checks prog =
    List.iter prog ~f:(fun (what, n, want, _) ->
      if not (String.is_empty what) then check (Printf.sprintf "%s (r%d)" what n) (get tb (r n)) want)
  in
  checks prog;
  Stdio.printf "flags f0..f14: %s (want 101010110111100)\n" (String.concat (List.init 15 ~f:(fun f -> Int.to_string (flag tb f))));
  load tb (List.map prog2 ~f:(fun (_, _, _, w) -> w) @ [ done_ ]);
  go tb;
  Stdio.printf "%s; %s, %d cycles\n" (per_word tb) (status tb) (cycles tb);
  checks prog2;
  [%expect {|
    0:3 1:1 2:1 3:1 4:1 5:1 6:1 7:1 8:1 9:1 10:1 11:1 12:1 13:1 14:1 15:1 16:1 17:1 18:2 19:1 20:3 21:1 22:1 23:1 24:1 25:1 26:1 27:1 28:1 29:1 30:1 31:1 32:1 33:1 34:1 35:1 36:1 37:1 38:1 39:1 40:1 41:4; done, 50 cycles
    add (r10)                      1333 ok
    add ~b + 1 (sub) (r11)         1135 ok
    imm add (carry out) (r12)      0010 ok
    add 0 + 0 + CY (r13)           0001 ok
    imm add /8 (r14)               0033 ok
    logic and (r15)                0034 ok
    logic xor (r16)                e23b ok
    imm logic load (r17)           beef ok
    logic not /12 (r18)            0dcb ok
    fsh (b:a) >> 4 (r19)           f123 ok
    fsh, fsh accum (concat) (r20)  34ff ok
    fshp right, s 4 (r21)          f123 ok
    fshp left hi, s 4 (r22)        0ff1 ok
    fshp left, s 4 (r23)           2340 ok
    fshp right, s 20 (r24)         000f ok
    fshp right one, s 4 (r25)      0123 ok
    fshp left hi, s 20 (r26)       2340 ok
    fshp right hi, s 4 (r27)       000f ok
    fshp s >= 32 (r28)             0000 ok
    mux by f0 (set: 1) (r29)       1234 ok
    sel: PR := 4, d := b (r30)     00ff ok
    mux pr >= 3 (r31)              1234 ok
    flags f0..f14: 101010110111100 (want 101010110111100)
    0:1 1:1 2:1 3:1 4:1 5:1 6:1 7:1 8:1 9:1; done, 10 cycles
    mux pr >= 5, ~b /8 (r9)        0000 ok
    imm mux by true (r5)           5555 ok
    imm mux by false (r3)          1234 ok
    imm mux pr >= 4 (r2)           5555 ok
    imm mux pr >= 5 (r1)           1234 ok
    bset 15 := true (r10)          9234 ok
    bset 4 := ~true (r11)          1224 ok
    imm sel /3: PR := 4, d := imm (r12) 7777 ok
    fsh ~ [4, 12) (r13)            0dc0 ok
    add ~a + 1 (neg) (r14)         edcc ok
    |}]
;;

let%expect_test "branch: BR samples C in the word's last cycle" =
  let tb = create () in
  load
    tb
    [ run ~nx:Br ~t:5 ~c:(src (Flag 1)) (eq 1) (* DL 0: sees f1 before the write: not taken *)
    ; run ~nx:Br ~t:5 ~c:(src (Flag 2)) ~dl:1 (eq 2) (* DL 1: taken *)
    ; done_
    ; done_
    ; done_
    ; run ~nx:Br ~t:2 ~c:(nsrc (Flag 2)) Nop (* 5: ~f2: not taken *)
    ; fail 7
    ];
  go tb;
  print_trace tb;
  Stdio.printf "%s\n" (status tb);
  [%expect {|
    0R 1R 1R 5R 6X
    failed 7
    |}]
;;

let%expect_test "hold and wait: lengths, timeout, ~elapsed, a CONT chain" =
  let tb = create () in
  (* hold 5; from registers: max (reg, FLOOR, ST at entry = 1) *)
  set tb (r 0) 3;
  set tb (r 1) 0;
  load
    tb
    [ hold ~t:1 (Cycles 5)
    ; hold ~t:2 (From { r = r 0; two = false; floor = 0 })
    ; hold ~t:3 (From { r = r 1; two = false; floor = 4 })
    ; hold ~t:4 (From { r = r 1; two = false; floor = 0 })
    ; hold ~t:5 (From { r = r 0; two = true; floor = 0 }) (* r1:r0 = 3 *)
    ; done_
    ];
  go tb;
  Stdio.printf "%s: %d cycles (5 + 3 + 4 + 1 + 3)\n" (per_word tb) (cycles tb);
  (* waits; EC counts from the cycle after a timed step's E *)
  let wait ?nx ?t ?elapsed ?cont c len = timed ?nx ?t ?elapsed ?cont ~c len in
  load
    tb
    [ hold ~t:1 (Cycles 3)
    ; nop ()
    ; nop ()
    ; wait ~t:9 ~elapsed:(r 5, 16) (src (Level 0)) (Cycles 20) (* 3: pin0 seen at 8: E = 9 *)
    ; wait ~t:6 ~elapsed:(r 6, 2) (src (Level 1)) (Cycles 4) (* 4: times out to 6 *)
    ; done_
    ; wait ~nx:Jmp ~t:8 ~elapsed:(r 12, 24) (src (Level 0)) (Cycles 0) (* 6: true at S: E = S *)
    ; done_
    ; done_ (* 8 *)
    ; fail 9
    ];
  go tb ~each:(fun n ->
    if n = 8 then tb.pins <- 1;
    None);
  print_trace tb;
  Stdio.printf "r5 %d (EC 1 at 3), r6 %d (min (EC, 3)), r13:r12 %d:%d; %s\n" (get tb (r 5)) (get tb (r 6))
    (get tb (r 13)) (get tb (r 12)) (status tb);
  (* a chain: 3 cycles, then CONT TS = 1 with END = max (r4, 0, ST at entry = 4) *)
  set tb (r 4) 6;
  tb.pins <- 0;
  let chain =
    [ wait ~nx:Br ~t:5 ~elapsed:(r 7, 16) (src (Level 1)) (Cycles 3)
    ; wait ~cont:true ~nx:Br ~t:5 ~elapsed:(r 7, 16) (src (Level 1)) (From { r = r 4; two = false; floor = 0 })
    ; fail 2 (* timeout *)
    ; done_
    ; done_
    ; done_ (* 5 *)
    ]
  in
  load tb chain;
  go tb;
  print_trace tb;
  Stdio.printf "%s, r7 %d\n" (status tb) (get tb (r 7));
  load tb chain;
  go tb ~each:(fun n ->
    if n = 3 then tb.pins <- 2;
    None);
  print_trace tb;
  Stdio.printf "%s, r7 %d\n" (status tb) (get tb (r 7));
  [%expect {|
    0:5 1:3 2:4 3:1 4:3: 16 cycles (5 + 3 + 4 + 1 + 3)
    0T 0T 0T 1R 2R 3T 3T 3T 3T 3T 4T 4T 4T 4T 6T 8X
    r5 7 (EC 1 at 3), r6 3 (min (EC, 3)), r13:r12 0:1; done
    0T 0T 0T 1T 1T 1T 2X
    failed 2, r7 6
    0T 0T 0T 1T 1T 5X
    done, r7 5
    |}]
;;

let%expect_test "~on cuts a timed step at once, a run at its last NX word" =
  let tb = create () in
  on_entry tb 0 (src (Level 1)) 7;
  set1 tb;
  let tail = [ mov (r 9) 0x77; done_ ] in
  load tb ([ hold ~t:1 ~mid:1 (Cycles 30); done_; nop (); nop (); nop (); nop (); nop () ] @ tail);
  tb.pins <- 0;
  go tb ~each:(fun n ->
    if n = 5 then tb.pins <- 2;
    None);
  print_trace tb;
  print_log tb;
  (* in a run: pending from cycle 2 until the last cycle of word 2 (NX = NEXT) *)
  tb.pins <- 0;
  load tb ([ nop ~mid:1 (); nop ~dl:2 (); nop ~nx:Next ~dl:1 (); hold ~t:4 (Cycles 20); done_; nop (); nop () ] @ tail);
  go tb ~each:(fun n ->
    if n = 1 then tb.pins <- 2;
    None);
  print_trace tb;
  (* MID 0 keeps the caller's set *)
  tb.pins <- 0;
  load tb ([ nop ~nx:Call ~t:4 ~mid:1 (); done_; done_; done_; timed ~nx:Ret (Cycles 9); done_; done_ ] @ tail);
  go tb ~each:(fun n ->
    if n = 3 then tb.pins <- 2;
    None);
  print_trace tb;
  (* true as the set is armed (its reached cycle): v = the condition then; fires at once *)
  tb.pins <- 2;
  load tb ([ hold ~t:1 ~mid:1 (Cycles 9); done_; done_; done_; done_; done_; done_ ] @ tail);
  go tb;
  print_trace tb;
  (* an ~on target with the same set: BF holds the condition, no second fire *)
  tb.pins <- 0;
  on_entry tb 0 (src (Level 1)) 2;
  load tb [ hold ~t:1 ~mid:1 (Cycles 9); done_; hold ~t:3 ~mid:1 (Cycles 4); done_ ];
  go tb ~each:(fun n ->
    if n = 2 then tb.pins <- 2;
    None);
  print_trace tb;
  (* the condition rises again (falls at 6, rises at 8): fires again *)
  tb.pins <- 0;
  load tb [ hold ~t:1 ~mid:1 (Cycles 9); done_; hold ~t:3 ~mid:1 (Cycles 9); done_ ];
  go tb ~each:(fun n ->
    if n = 2 then tb.pins <- 2;
    if n = 6 then tb.pins <- 0;
    if n = 8 then tb.pins <- 2;
    None);
  print_trace tb;
  [%expect {|
    0T 0T 0T 0T 0T 0T 0T 7R 8X
      0 commit
      6 cut
      7 commit
    0R 1R 1R 1R 2R 2R 7R 8X
    0R 4T 4T 4T 4T 7R 8X
    0T 7R 8X
    0T 0T 0T 0T 2T 2T 2T 2T 3X
    0T 0T 0T 0T 2T 2T 2T 2T 2T 2T 2T 2T 2T 2T 2T 2T 2T 2T 2T 3X
    |}]
;;

let%expect_test "host stop beats ~on; a stop in a run waits for its last NX word" =
  let tb = create () in
  on_entry tb 0 (src (Level 1)) 3;
  set1 tb;
  tb.pins <- 0;
  load tb [ hold ~t:1 ~mid:1 (Cycles 30); done_; done_; done_ ];
  (* the ~on fires in 5 (pin1 seen in 4), the stop is written in 5 *)
  go tb ~each:(fun n ->
    if n = 4 then tb.pins <- 2;
    if n = 5 then Some (ctrl, stop_ctrl) else None);
  print_trace tb;
  Stdio.printf "%s\n" (status tb);
  tb.pins <- 0;
  load tb [ nop (); nop ~dl:2 (); nop ~nx:Jmp ~t:0 () ];
  go tb ~each:(fun n -> if n = 1 then Some (ctrl, stop_ctrl) else None);
  print_trace tb;
  Stdio.printf "%s\n" (status tb);
  [%expect {|
    0T 0T 0T 0T 0T 0T 0X
    stopped
    0R 1R 1R 1R 2R 2X
    stopped
    |}]
;;

let%expect_test "drives: PD commits at a timed step's S (after S2), a cut's target; pins rest at X" =
  let tb = create () in
  tb.show_pins <- true;
  write_entry tb ~e:2 "pin" 1 (* pin 2 rests high; the others low *);
  write_entry tb ~e:3 "pin" 2 (* pin 3 rests released *);
  load
    tb
    [ drv 2 Low; drv 3 Low; nop (); hold ~t:4 (Cycles 2); drv 2 Released; nop ~dl:1 (); hold ~t:7 (Cycles 1); done_ ];
  go tb;
  print_trace tb;
  print_log tb;
  (* after a transfer: the run waits for R (S1), the hold for the lines (S2) *)
  tb.release_delay <- 3;
  tb.bit_time <- 2;
  load tb [ item ~st:Send (Skip (N 3)); drv 2 Low; hold ~t:3 (Cycles 2); done_ ];
  go tb;
  print_trace tb;
  print_log tb;
  (* a cut's target commits as it acts (no S1, S2) *)
  tb.release_delay <- 10;
  on_entry tb 0 (src (Level 1)) 3;
  set1 tb;
  tb.pins <- 0;
  load tb [ item ~st:Send ~mid:1 (Skip (N 3)); drv 3 High; nop ~nx:Jmp ~t:2 ~dl:3 (); hold ~t:4 (Cycles 2); done_ ];
  go tb ~each:(fun n ->
    if n = 7 then tb.pins <- 2;
    None);
  print_trace tb;
  print_log tb;
  [%expect {|
    0R(z1) 1R(z1) 2R(z1) 3T(00) 3T(00) 4R(00) 5R(00) 5R(00) 6T(0z) 7X(z1)
      3 commit
      8 commit
    0T(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1R(z1) 2s(z1) 2T(z0) 2T(z0) 3X(z1)
      0 commit
      0 item ITEM skip 3 | rc 0 send | seq t 0 set 0
      5 item done
      5 R
      8 commit
    0T(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1R(z1) 2R(z1) 2R(z1) 2R(z1) 2R(z1) 3T(11) 3T(11) 4X(z1)
      0 commit
      0 item ITEM skip 3 | rc 0 send | seq t 0 set 1
      5 item done
      5 R
     10 cut
     11 commit
    |}]
;;

let%expect_test "POP from a real FIFO: no wait when a word is there; one that waits (S2, E, then it executes)" =
  let tb = create () in
  host_push tb 0 0x1234abcd;
  Stdio.printf "ch0 level %d\n" (level tb 0);
  load tb [ pop ~wait:true (Reg (r 0)) 0; pop ~last:true ~k:4 ~w:8 (Reg (r 1)) 1; done_ ];
  go tb;
  print_trace tb;
  print_log tb;
  Stdio.printf "r0 %04x r1 %04x, ch0 level %d\n" (get tb (r 0)) (get tb (r 1)) (level tb 0);
  (* ch2 empty; the host's word (2 bytes at 3, 4) shows at 5: E = 6 *)
  load tb [ pop ~ch:2 ~wait:true (Reg (r 2)) 0; pop ~ch:2 ~last:true ~k:3 (Flg 5) 0; done_ ];
  go tb ~each:(fun n -> if n = 3 then Some (data_at 2, 0x08) else if n = 4 then Some (data_at 2, 0xab) else None);
  print_trace tb;
  print_log tb;
  Stdio.printf "r2 %04x f5 %d, ch2 level %d\n" (get tb (r 2)) (flag tb 5) (level tb 2);
  [%expect {|
    ch0 level 1
    0R 1R 2X
      1 remove ch0
    r0 abcd r1 0023, ch0 level 0
    0s 0s 0s 0s 0s 0s 0s 0R 1R 2X
      0 commit
      8 remove ch2
    r2 ab08 f5 1, ch2 level 0
    |}]
;;

let%expect_test "PUSH to a real FIFO: entries, a flag, imm; no room at J = 0 drops the word (OVF)" =
  let tb = create () in
  set tb (r 0) 0x1234;
  set_flag tb 3 true;
  let push ?(ch = 1) ?(last = false) ?(inv = false) a j = run (Push { a; ch; j; last; inv }) in
  let ipush ?(ch = 1) ?(last = false) imm j = Isa.Ipush { imm; ch; j; last } in
  load
    tb
    [ push (Reg (r 0)) 0
    ; push ~last:true (Flg 3) 1
    ; imm (ipush ~last:true 0xbeef 0)
    ; imm (ipush ~last:true 0x0001 1)
    ; push ~inv:true (Flg 3) 0
    ; push ~inv:true ~last:true (Reg (r 0)) 1
    ; done_
    ];
  go tb;
  print_log tb;
  Stdio.printf "ch1 level %d: " (level tb 1);
  for _ = 1 to 3 do
    Stdio.printf "%08x " (host_pop tb 1)
  done;
  Stdio.printf "level %d, status %d\n" (level tb 1) (chan_status tb 1);
  (* ch3 (16 bits, 4 deep): the fifth word finds no room *)
  load tb (List.init 5 ~f:(fun n -> imm (ipush ~ch:3 ~last:true (0x100 + n) 0)) @ [ done_ ]);
  go tb;
  Stdio.printf "ch3 level %d, status %d" (level tb 3) (chan_status tb 3);
  write tb (addr "chan" 3) 1;
  Stdio.printf ", cleared %d; " (chan_status tb 3);
  for _ = 1 to 4 do
    Stdio.printf "%04x " (host_pop tb 3)
  done;
  Stdio.printf "\n";
  [%expect {|
      0 push ch1[0] 1234
      1 push ch1[1] 0001 last
      2 push ch1[0] beef last
      3 push ch1[1] 0001 last
      4 push ch1[0] 0000
      5 push ch1[1] edcb last
    ch1 level 3: 00011234 0001beef edcb0000 level 0, status 0
    ch3 level 4, status 1, cleared 0; 0100 0101 0102 0103
    |}]
;;

let%expect_test "frame buffers: a POP from one, PUSHes to the other (channel.ml)" =
  let tb = create () in
  host_push tb 4 0x4321;
  host_push tb 4 0x8765;
  Stdio.printf "ch4 level %d\n" (level tb 4);
  let push v = imm (Ipush { imm = v; ch = 5; j = 0; last = true }) in
  load tb [ pop ~ch:4 ~wait:true ~last:true (Reg (r 0)) 0; nop ~dl:1 (); pop ~ch:4 ~last:true (Reg (r 1)) 0; push 0xaaaa; nop (); push 0x5555; done_ ];
  go tb;
  print_trace tb;
  Stdio.printf "r0 %04x r1 %04x, ch4 level %d, ch5 level %d: " (get tb (r 0)) (get tb (r 1)) (level tb 4) (level tb 5);
  Stdio.printf "%04x " (host_pop tb 5);
  Stdio.printf "%04x\n" (host_pop tb 5);
  [%expect {|
    ch4 level 2
    0R 1R 1R 2R 3R 4R 5R 6X
    r0 4321 r1 8765, ch4 level 0, ch5 level 2: aaaa 5555
    |}]
;;

let%expect_test "a transfer: items, S3, HS and frame work, an event" =
  let tb = create () in
  tb.bit_time <- 2;
  tb.rx <- 0x5a;
  (* receive: 8 bits into r3 with HS, frame work on it (INF), 6 bits more *)
  load
    tb
    [ item ~st:Receive ~hs:true (Data { src = Reg (r 3); len = 8; count = All; into = None; inv = false })
    ; imm ~inf:true (Iadd { d = r 4; a = r 3; imm = 1; w = 16; cin = C0; inv_a = false })
    ; item (Skip (N 2))
    ; item (Skip (N 2))
    ; item (Skip (N 2)) (* S3: the queue holds 2 *)
    ; mov (r 5) 0x55 (* S1: until R *)
    ; done_
    ];
  go tb;
  print_trace tb;
  print_log tb;
  Stdio.printf "r3 %04x r4 %04x r5 %04x\n" (get tb (r 3)) (get tb (r 4)) (get tb (r 5));
  (* an event at cycle 3 vectors to 4 *)
  load tb [ item ~st:Send (Skip (N 20)); mov (r 5) 0x66; done_; done_; mov (r 6) 0x44; done_ ];
  tb.events <- [ 3, 4 ];
  go tb;
  tb.events <- [];
  print_trace tb;
  print_log tb;
  Stdio.printf "r5 %04x r6 %04x\n" (get tb (r 5)) (get tb (r 6));
  [%expect {|
    0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 2T 3T 4s 4s 4T 5s 5s 5s 5s 5s 5s 5s 5R 6X
      0 commit
      0 item ITEM data r3 /8 | rc 0 hs receive | seq t 0 set 0
     15 item done
     17 item ITEM skip 2 | rc 0 | seq t 0 set 0
     18 item ITEM skip 2 | rc 0 | seq t 0 set 0
     20 item done
     21 item ITEM skip 2 | rc 0 | seq t 0 set 0
     24 item done
     28 item done
     28 R
    r3 005a r4 005b r5 0055
    0T 1s 1s 1s 4R 5X
      0 commit
      0 item ITEM skip 20 | rc 0 send | seq t 0 set 0
      3 event -> 4
    r5 0055 r6 0044
    |}]
;;

let%expect_test "a stream from a real FIFO: takes, commit at R; the host sees the words go" =
  let tb = create () in
  host_push tb 0 0x11112222;
  host_push tb 0 0x33334444;
  load tb [ item ~st:Send (Stream { ch = 0; has_else = false; words = N 2; into = None }); done_ ];
  go tb;
  Stdio.printf "%d cycles, %s; %s; ch0 level %d\n" (cycles tb) (status tb) (log_line tb) (level tb 0);
  [%expect {| 32 cycles, done; 0 commit, 0 take 11112222, 16 take 33334444, 31 R, 31 commit 2; ch0 level 0 |}]
;;

(* For each IR construct: words whose cycles are the DSL's cost (isa.ml
   section 9: ops + stores, then DL or NOP padding). Each program ends with
   a pure DONE (no cycle). *)
let%expect_test "IR constructs: cycles = the cost tables" =
  let tb = create () in
  List.iter [ 0, 0x1234; 1, 0x00ff; 2, 0x0005; 3, 0; 4, 2; 5, 3; 6, 5; 8, 0xabcd; 9, 0x0001 ] ~f:(fun (n, v) ->
    set tb (r n) v);
  set_flag tb 1 true;
  set_flag tb 2 true;
  tb.bit_time <- 2;
  let x = r 10
  and xh = r 11 in
  let a = r 0
  and b = r 1 in
  let logic ?(dl = 0) ?(w = 16) d a b lut = run ~dl (Logic { d; a; b; w; lut }) in
  let addw ?(dl = 0) ?cin ?inv_a ?inv_b d a b = run ~dl (add ?cin ?inv_a ?inv_b d a b) in
  let cmpw ?(dl = 0) ?(nx = Isa.Seq) ?(t = 0) ?(c = ff) ?neg ?chain f a b kind =
    run ~nx ~t ~c ~dl (cmp ?neg ?chain f a b kind)
  in
  let fshw ?(dl = 0) ?accum ?lo ?w d a k = run ~dl (fsh ?accum ?lo ?w d a k) in
  let words_of v = [ v land 0xffff; v lsr 16 ] in
  let cases =
    [ "x := a &: b", 1 + 1, [ logic ~dl:1 x a b 0b1000 ], Some 0x0034
    ; "x := ~:a &: b (LUT)", 1 + 1, [ logic ~dl:1 x a b 0b0010 ], Some 0x00cb
    ; "f0 := f1 &: f2 (FOP)", 1 + 1, [ run ~dl:1 (Fop { f = 0; x = Flag 1; y = Flag 2; lut = 0x88 }) ], None
    ; "x := a &: 0x0f0f", 1 + 1, [ imm ~dl:1 (Ilogic { d = x; a; imm = 0x0f0f; w = 16; lut = 0b1000 }) ], Some 0x0204
    ; "x := a +: b (32 bits)", 2 + 2, [ addw ~dl:1 x a (r 2); addw ~dl:1 ~cin:Cy xh b (r 3) ], Some 0x1239
    ; "x := a -: b", 1 + 1, [ addw ~dl:1 ~cin:C1 ~inv_b:true x a b ], Some 0x1135
    ; "x := ~:(a +: b) (INV_A, INV_B)", 1 + 1, [ addw ~dl:1 ~cin:C1 ~inv_a:true ~inv_b:true x a b ], Some 0xeccc
    ; "f0 := a <: b (32 bits)", 2 + 1, [ cmpw 0 a (r 2) Lt; cmpw ~dl:1 ~chain:true 0 b (r 3) Lt ], None
    ; "f0 := ~:(a ==: b) (NEG)", 1 + 1, [ cmpw ~dl:1 ~neg:true 0 a b Eq ], None
    ; "x := ~:a", 0 + 1, [ logic x a Zero 0b0011 ], Some 0xedcb
    ; "x := a[7:0] @: b[7:0]", 2 + 1, [ fshw ~w:8 x b 0; fshw ~dl:1 ~accum:true ~lo:8 x Zero 8 ], Some 0x34ff
    ; "x := a[7:0] @: zero 8", 1 + 1, [ fshw ~dl:1 ~lo:8 x Zero 8 ], Some 0x3400
    ; "x := r9[7:0] @: r8[15:8]", 2 + 1, [ fshw ~w:8 x (r 8) 8; fshw ~dl:1 ~accum:true ~lo:8 x (r 8) 8 ], Some 0x01ab
    ; ( "x := f1 @: a[14:0] (BSET)"
      , 2 + 1
      , [ fshw ~w:15 x a 0; run ~dl:1 (Bset { d = x; a = x; k = 15; c = src (Flag 1) }) ]
      , Some 0x9234 )
    ; "x := select a 11 4", 1 + 1, [ fshw ~dl:1 ~w:8 x a 4 ], Some 0x0023
    ; "f0 := select a 2 2 (BTST)", 1 + 1, [ run ~dl:1 (Btst { f = 0; a; k = 2; inv = false }) ], None
    ; "x := mux2 f1 a b", 1 + 1, [ run ~dl:1 ~c:(src (Flag 1)) (mux x a b) ], Some 0x1234
    ; ( "x := mux2 f1 0x77 a (IMM MUX)"
      , 1 + 1
      , [ imm ~dl:1 (Imux { d = x; a; imm = 0x77; sel = By (src (Flag 1)) }) ]
      , Some 0x0077 )
    ; ( "x := mux r4 [a; b; r2]"
      , 2 + 1 + 1
      , [ run (sel x (r 4) a); run (mux ~pr:1 x b x); run ~dl:1 (mux ~pr:2 x (r 2) x) ]
      , Some 0x0005 )
    ; ( "x := mux r4 [0x77; b; r2] (IMM SEL)"
      , 2 + 1 + 1
      , [ imm (Isel { d = x; a = r 4; imm = 0x77; inv = false; w = 16 })
        ; run (mux ~pr:1 x b x)
        ; run ~dl:1 (mux ~pr:2 x (r 2) x)
        ]
      , Some 0x0005 )
    ; "x := log_shift srl a r5", 1 + 1, [ run ~dl:1 (fshp ~one:true x a (r 5)) ], Some 0x0246
    ; "x := log_shift srl (b:a) r5", 2 + 2, [ run ~dl:1 (fshp x a (r 5)); run ~dl:1 (fshp ~hi:true xh a (r 5)) ], Some 0xe246
    ; ( "x := log_shift sll a f1 (1-bit amount)"
      , 1 + 1 + 1
      , [ run (Bset { d = r 7; a = Zero; k = 0; c = src (Flag 1) }); run ~dl:1 (fshp ~left:true ~one:true x a (r 7)) ]
      , Some 0x2468 )
    ; "x := a (a move)", 1, [ move x a ], Some 0x1234
    ; "push ch1 a", 1 + 0, [ run (Push { a = Reg a; ch = 3; j = 0; last = true; inv = false }) ], None
    ; ( "push ch1 (b:a) (2 entries)"
      , 2 + 0
      , [ run (Push { a = Reg a; ch = 1; j = 0; last = false; inv = false })
        ; run (Push { a = Reg b; ch = 1; j = 1; last = true; inv = false })
        ]
      , None )
    ; "pop ch2 ~into:x (a word)", 1, [ pop ~ch:2 ~wait:true ~last:true (Reg x) 0 ], Some 0xabcd
    ; ( "pop ch0 ~into:(xh:x) (2 entries)"
      , 2
      , [ pop ~ch:0 ~wait:true (Reg x) 0; pop ~ch:0 ~last:true (Reg xh) 1 ]
      , Some 0xabcd )
    ; "branch (a ==: b) [] []", 1 + 1, [ cmpw ~dl:1 ~nx:Br ~t:1 ~c:(src (Flag 0)) 0 a b Eq ], None
    ; "drive pin0 high", 1, [ drv 0 High ], None
    ; "goto (NOP + JMP)", 1, [ nop ~nx:Jmp ~t:1 () ], None
    ; "fail e", 0, [ fail 3 ], None
    ; "machine ~on (MID on hold 7)", 7 + 0, [ hold ~t:1 ~mid:1 (Cycles 7) ], None
    ; "hold 7", 7, [ hold ~t:1 (Cycles 7) ], None
    ; "hold (cycles_of r6)", 5, [ hold ~t:1 (From { r = r 6; two = false; floor = 0 }) ], None
    ; "wait pin1 ~timeout:9 (times out)", 9, [ timed ~c:(src (Level 1)) ~t:1 (Cycles 9) ], None
    ; ( "wait ... ~elapsed:x (24 bits: a pair)"
      , 9
      , [ timed ~c:(src (Level 1)) ~t:1 ~elapsed:(r 10, 24) (Cycles 9) ]
      , Some 0x0009 (* EC: 1 at X0 *) )
    ; ( "send 8 bits (bit time 2)"
      , 16
      , [ item ~st:Send (Data { src = Reg a; len = 8; count = All; into = None; inv = false }) ]
      , None )
    ; ( "receive, stream ~count (UNTIL header: 1)"
      , 1 + 16
      , [ item ~nx:Next ~t:2
            (Until { ch = 3; has_else = false; header = true; until = ff; count_to = Zero; count_w = 1; ok = None })
        ; item ~st:Receive (Skip (N 8))
        ]
      , None )
    ; ( "x := a +: b; hold (cycles_of x)"
      , 2 + 0x1333
      , [ addw ~dl:1 x a b; hold ~t:2 (From { r = x; two = false; floor = 0 }) ]
      , Some 0x1333 )
    ]
  in
  List.iter cases ~f:(fun (what, cost, words, want) ->
    load tb (words @ [ done_ ]);
    set tb x 0;
    (* the POP cases' words are there *)
    if level tb 2 = 0 then host_push tb 2 0xabcd;
    if level tb 0 = 0 then host_push tb 0 0x0042abcd;
    go tb ~max:6000;
    let c = cycles tb in
    let value =
      match want with
      | None -> ""
      | Some v ->
        let got = get tb x in
        if got = v then Printf.sprintf " x %04x" got else Printf.sprintf " x %04x BAD, want %04x" got v
    in
    Stdio.printf "%-40s %d words %4d cycles %s%s\n" what (List.length words) c
      (if c = cost then "= cost" else Printf.sprintf "BAD, cost %d" cost)
      value;
    (* empty the to_host channels *)
    List.iter [ 1; 3 ] ~f:(fun ch -> while level tb ch > 0 do ignore (host_pop tb ch : int) done));
  ignore words_of;
  [%expect {|
    x := a &: b                              1 words    2 cycles = cost x 0034
    x := ~:a &: b (LUT)                      1 words    2 cycles = cost x 00cb
    f0 := f1 &: f2 (FOP)                     1 words    2 cycles = cost
    x := a &: 0x0f0f                         1 words    2 cycles = cost x 0204
    x := a +: b (32 bits)                    2 words    4 cycles = cost x 1239
    x := a -: b                              1 words    2 cycles = cost x 1135
    x := ~:(a +: b) (INV_A, INV_B)           1 words    2 cycles = cost x eccc
    f0 := a <: b (32 bits)                   2 words    3 cycles = cost
    f0 := ~:(a ==: b) (NEG)                  1 words    2 cycles = cost
    x := ~:a                                 1 words    1 cycles = cost x edcb
    x := a[7:0] @: b[7:0]                    2 words    3 cycles = cost x 34ff
    x := a[7:0] @: zero 8                    1 words    2 cycles = cost x 3400
    x := r9[7:0] @: r8[15:8]                 2 words    3 cycles = cost x 01ab
    x := f1 @: a[14:0] (BSET)                2 words    3 cycles = cost x 9234
    x := select a 11 4                       1 words    2 cycles = cost x 0023
    f0 := select a 2 2 (BTST)                1 words    2 cycles = cost
    x := mux2 f1 a b                         1 words    2 cycles = cost x 1234
    x := mux2 f1 0x77 a (IMM MUX)            1 words    2 cycles = cost x 0077
    x := mux r4 [a; b; r2]                   3 words    4 cycles = cost x 0005
    x := mux r4 [0x77; b; r2] (IMM SEL)      3 words    4 cycles = cost x 0005
    x := log_shift srl a r5                  1 words    2 cycles = cost x 0246
    x := log_shift srl (b:a) r5              2 words    4 cycles = cost x e246
    x := log_shift sll a f1 (1-bit amount)   2 words    3 cycles = cost x 2468
    x := a (a move)                          1 words    1 cycles = cost x 1234
    push ch1 a                               1 words    1 cycles = cost
    push ch1 (b:a) (2 entries)               2 words    2 cycles = cost
    pop ch2 ~into:x (a word)                 1 words    1 cycles = cost x abcd
    pop ch0 ~into:(xh:x) (2 entries)         2 words    2 cycles = cost x abcd
    branch (a ==: b) [] []                   1 words    2 cycles = cost
    drive pin0 high                          1 words    1 cycles = cost
    goto (NOP + JMP)                         1 words    1 cycles = cost
    fail e                                   1 words    0 cycles = cost
    machine ~on (MID on hold 7)              1 words    7 cycles = cost
    hold 7                                   1 words    7 cycles = cost
    hold (cycles_of r6)                      1 words    5 cycles = cost
    wait pin1 ~timeout:9 (times out)         1 words    9 cycles = cost
    wait ... ~elapsed:x (24 bits: a pair)    1 words    9 cycles = cost x 0009
    send 8 bits (bit time 2)                 1 words   16 cycles = cost
    receive, stream ~count (UNTIL header: 1) 2 words   17 cycles = cost
    x := a +: b; hold (cycles_of x)          2 words 4917 cycles = cost x 1333
    |}]
;;

let%expect_test "condition unit: slot LUT, rises, stables (SL0, CP, restart), has_thr (THR0, CP)" =
  let tb = create () in
  let si s = Isa.source_index p s in
  let sb = Isa.src_bits p
  and cb = Isa.cond_bits p in
  let slot e ins lut =
    write_entry tb ~e "slot" (List.foldi ins ~init:(lut lsl (4 * sb)) ~f:(fun j acc s -> acc lor (si s lsl (j * sb))))
  in
  (* IN, SR_EN, then SL0 or SR's TWO, CP i *)
  let stable ?sr e input sl =
    let v = match sr with None -> sl lsl (cb + 1) | Some (two, i) -> (1 lsl cb) lor ((Bool.to_int two lor (i lsl 1)) lsl (cb + 1)) in
    write_entry tb ~e "stable" (si input lor v)
  in
  slot 0 [ Level 0; Level 1; False; False ] 0x8888 (* in0 & in1 *);
  stable 0 (Level 3) 4;
  stable 1 (Flag 4) 3;
  stable 2 (Slot 0) 2;
  stable 3 (Level 3) 0 ~sr:(false, 1) (* L = CP[1] *);
  stable 4 (Level 3) 0 ~sr:(true, 2) (* L = CP[3]:CP[2] *);
  chan_entry tb 2 ~thr0:2;
  write_entry tb ~e:1 "copy" (1 lor (20 lsl 1)) (* CP[1] = r20 *);
  write_entry tb ~e:2 "copy" (1 lor (21 lsl 1));
  write_entry tb ~e:3 "copy" (1 lor (22 lsl 1));
  write_entry tb ~e:4 "copy" (1 lor (23 lsl 1));
  let wait c = timed ~t:1 ~c:(src c) (Cycles 0) in
  let show what prog changes =
    load tb prog;
    go tb ~each:(fun n ->
      pin_at changes n;
      None);
    Stdio.printf "%-38s " what;
    print_trace tb
  in
  let word2 n = (n, Some (data_at 2, 0x01)) in
  ignore word2;
  show "slot: pin0 at 2, pin1 at 5" [ wait (Slot 0); done_ ] [ (2, fun () -> tb.pins <- 1); (5, fun () -> tb.pins <- 3) ];
  tb.pins <- 0;
  show "rises: pin2 at 3" [ wait (Rises 2); done_ ] [ (3, fun () -> tb.pins <- 4) ];
  tb.pins <- 0;
  show "stable (pin3, SL0 4): pin3 at 2" [ wait (Stable 0); done_ ] [ (2, fun () -> tb.pins <- 8) ];
  tb.pins <- 0;
  show "stable of a slot (SL0 2): at 2, 5" [ wait (Stable 2); done_ ] [ (2, fun () -> tb.pins <- 1); (5, fun () -> tb.pins <- 3) ];
  tb.pins <- 0;
  let set_f4 = imm (Icmp { f = Some 4; a = Zero; imm = 0; kind = Eq; neg = false; chain = false }) in
  show "stable (f4, SL0 3): f4 written at 0" [ set_f4; wait (Stable 1); done_ ] [];
  show "... and written again at 2: restart" [ set_f4; nop (); set_f4; wait (Stable 1); done_ ] [];
  (* CP[1] := 3 (r20), CP[3]:CP[2] := 1:0 (65536), then 0:2 *)
  set tb (r 20) 3;
  show "stable L = CP[1] = 3: pin3 at 2" [ wait (Stable 3); done_ ] [ (2, fun () -> tb.pins <- 8) ];
  tb.pins <- 0;
  show "... r20 := 5 by the program (CP follows)" [ mov (r 20) 5; wait (Stable 3); done_ ] [ (2, fun () -> tb.pins <- 8) ];
  tb.pins <- 0;
  set tb (r 21) 0;
  set tb (r 22) 1;
  show "stable L = CP[3]:CP[2] = 65536: TO 6" [ timed ~c:(src (Stable 4)) ~t:5 (Cycles 6); done_; done_; done_; done_; fail 5 ] [ (0, fun () -> tb.pins <- 8) ];
  set tb (r 22) 0;
  set tb (r 21) 2;
  show "... = 2" [ timed ~c:(src (Stable 4)) ~t:5 (Cycles 6); done_; done_; done_; done_; fail 5 ] [];
  tb.pins <- 0;
  [%expect {|
    slot: pin0 at 2, pin1 at 5             0T 0T 0T 0T 0T 0T 0T 1X
    rises: pin2 at 3                       0T 0T 0T 0T 0T 1X
    stable (pin3, SL0 4): pin3 at 2        0T 0T 0T 0T 0T 0T 0T 1X
    stable of a slot (SL0 2): at 2, 5      0T 0T 0T 0T 0T 0T 0T 0T 1X
    stable (f4, SL0 3): f4 written at 0    0R 1T 1T 1T 1T 2X
    ... and written again at 2: restart    0R 1R 2R 3T 3T 3T 3T 4X
    stable L = CP[1] = 3: pin3 at 2        0T 0T 0T 0T 0T 0T 1X
    ... r20 := 5 by the program (CP follows) 0R 1T 1T 1T 1T 1T 1T 1T 2X
    stable L = CP[3]:CP[2] = 65536: TO 6   0T 0T 0T 0T 0T 0T 5X
    ... = 2                                0T 1X
    |}]
;;

let%expect_test "has / has_thr: the real channel's level, a word's bytes, THR from CP" =
  let tb = create () in
  chan_entry tb 2 ~thr0:2;
  let wait c = timed ~t:1 ~c:(src c) (Cycles 0) in
  let byte n v = Some (data_at 2, v) |> fun w -> n, w in
  let run what prog writes =
    load tb prog;
    go tb ~each:(fun n -> Option.join (List.Assoc.find writes ~equal:Int.equal n));
    Stdio.printf "%-36s %s, ch2 level %d\n" what (String.concat ~sep:" " (List.rev tb.trace)) (level tb 2);
    (* the engine empties ch2 *)
    while level tb 2 > 0 do
      load tb [ pop ~ch:2 ~last:true (Reg (r 30)) 0; done_ ];
      go tb
    done
  in
  run "has: a word's bytes at 2, 3" [ wait (Has 2); done_ ] [ byte 2 0x11; byte 3 0x22 ];
  run "has_thr (THR0 2): words at 1-2, 4-5" [ wait (Has_thr 2); done_ ] [ byte 1 1; byte 2 0; byte 4 2; byte 5 0 ];
  chan_entry tb 2 ~tr:4 (* THR0's bits hold CP i *);
  write_entry tb ~e:4 "copy" (1 lor (23 lsl 1));
  set tb (r 23) 1;
  run "has_thr (L = CP[4] = 1): at 1-2" [ wait (Has_thr 2); done_ ] [ byte 1 1; byte 2 0 ];
  run "... r23 := 3 at 0: 3 words" [ mov (r 23) 3; wait (Has_thr 2); done_ ]
    [ byte 1 1; byte 2 0; byte 3 2; byte 4 0; byte 5 3; byte 6 0 ];
  [%expect {|
    has: a word's bytes at 2, 3          0T 0T 0T 0T 0T 0T 1X, ch2 level 1
    has_thr (THR0 2): words at 1-2, 4-5  0T 0T 0T 0T 0T 0T 0T 0T 1X, ch2 level 2
    has_thr (L = CP[4] = 1): at 1-2      0T 0T 0T 0T 0T 1X, ch2 level 1
    ... r23 := 3 at 0: 3 words           0R 1T 1T 1T 1T 1T 1T 1T 1T 2X, ch2 level 3
    |}]
;;

let%expect_test "host: entry table, writes only while idle, status, stop while idle" =
  let tb = create () in
  Stdio.printf "status '%s'\n" (status tb);
  load tb ~at:4 [ mov (r 0) 0x1111; hold ~t:6 (Cycles 12); done_ ];
  (* busy: RF, PROG, ENTRY writes and a start are dropped *)
  go tb ~k:1 ~entry:(Some 4) ~each:(fun n ->
    if n = 3
    then Some (reg_addr (r 0), 0x22)
    else if n = 4
    then Some (addr "prog" (8 * 6), 0x33)
    else if n = 5
    then Some (addr "entry" ~e:1 0, 0)
    else if n = 6
    then Some (ctrl, 0x80 lor 2)
    else None);
  print_trace tb;
  Stdio.printf "r0 %04x '%s'\n" (get tb (r 0)) (status tb);
  write tb ctrl stop_ctrl (* stop while idle: ignored *);
  Stdio.printf "'%s'\n" (status tb);
  go tb ~k:1 ~entry:None (* ENTRY[1] and the program as before *);
  print_trace tb;
  Stdio.printf "'%s'\n" (status tb);
  [%expect {|
    status ''
    4R 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 6X
    r0 1111 'done'
    'done'
    4R 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 6X
    'done'
    |}]
;;

let%expect_test "zero tags: a tagged word reads 0 until written" =
  let tb = create () in
  List.iter [ 7; 8; 9 ] ~f:(fun n -> set tb (r n) (0x700 + n));
  let add_word d a = imm (Iadd { d; a; imm = 1; w = 16; cin = C0; inv_a = false }) in
  load tb [ nop (); add_word (r 10) (r 8); mov (r 8) 0x88; add_word (r 11) (r 8); done_ ];
  tb.tags <- [ 0, (7, 2) ] (* in X0: r7, r8 *);
  go tb;
  tb.tags <- [];
  Stdio.printf "r7 %04x r8 %04x r9 %04x r10 %04x r11 %04x\n" (get tb (r 7)) (get tb (r 8)) (get tb (r 9))
    (get tb (r 10)) (get tb (r 11));
  set tb (r 7) 0x1234;
  Stdio.printf "r7 after a host write %04x\n" (get tb (r 7));
  [%expect {|
    r7 0000 r8 0088 r9 0709 r10 0001 r11 0089
    r7 after a host write 1234
    |}]
;;

let%expect_test "CP follows writes to its RF word: host bytes, the W port, a pair, a tag" =
  let tb = create () in
  set tb (r 5) 0x0101;
  write_entry tb ~e:0 "copy" (1 lor (5 lsl 1)) (* loads r5 *);
  write_entry tb ~e:1 "copy" (1 lor (6 lsl 1));
  write_entry tb ~e:2 "copy" (7 lsl 1) (* EN = 0: follows all the same *);
  let cps () =
    String.concat ~sep:" "
      (List.map (List.take (Cyclesim.outputs tb.sim).core.bit.cp 4) ~f:(fun c -> Printf.sprintf "%04x" (bi c)))
  in
  Stdio.printf "loaded:        %s\n" (cps ());
  set tb (r 5) 0xaaaa;
  write tb (reg_addr (r 6) + 1) 0x55 (* the high byte only *);
  set tb (r 7) 0x7777;
  Stdio.printf "host:          %s\n" (cps ());
  load tb [ mov (r 6) 0x1234; timed ~t:2 ~elapsed:(r 4, 24) (Cycles 3); done_ ];
  go tb;
  Stdio.printf "W port, pair:  %s (r5:r4 %04x:%04x)\n" (cps ()) (get tb (r 5)) (get tb (r 4));
  set tb (r 5) 0xbbbb;
  load tb [ nop (); nop (); done_ ];
  tb.tags <- [ 0, (5, 2) ];
  go tb;
  tb.tags <- [];
  Stdio.printf "r5, r6 tagged: %s\n" (cps ());
  [%expect {|
    loaded:        0101 0000 0000 0000
    host:          aaaa 5500 7777 0000
    W port, pair:  0000 1234 7777 0000 (r5:r4 0000:0004)
    r5, r6 tagged: 0000 0000 7777 0000
    |}]
;;

(* ------------------------------------------------------------------ *)
(* Boundary cycles: E - 1, E, E + 1 for every row of the retirement    *)
(* table (isa.ml section 1)                                            *)
(* ------------------------------------------------------------------ *)

let%expect_test "reached, MID: a stalled word's armed set from its reached cycle (R + 1 = 10)" =
  let tb = create () in
  on_entry tb 0 (src (Level 0)) 6;
  on_entry tb 1 (src (Level 1)) 7;
  set_entry tb 1 ~arm:0b01;
  set_entry tb 2 ~arm:0b10;
  (* the START's transfer completes at r = 9 = R; the hold (set 2) waits in S1 *)
  let prog = [ item ~st:Send ~mid:1 (Skip (N 10)); hold ~t:3 ~mid:2 (Cycles 5); done_; done_; done_; done_; fail 6; fail 7 ] in
  List.iter
    [ "pin1 seen 9 (set 1: not armed)", 2, 9
    ; "pin1 seen 10 (set 2 armed: v(10))", 2, 10
    ; "pin1 seen 11 (acts 12)", 2, 11
    ; "pin0 seen 8 (set 1 acts 9)", 1, 8
    ; "pin0 seen 9 (set 2 from 10)", 1, 9
    ]
    ~f:(fun (what, v, at) ->
      tb.pins <- 0;
      load tb prog;
      go tb ~each:(fun n ->
        if n = at then tb.pins <- v;
        None);
      Stdio.printf "%-36s %s; %s\n" what (String.concat ~sep:" " (List.rev tb.trace)) (status tb));
  [%expect {|
    pin1 seen 9 (set 1: not armed)       0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 7X; failed 7
    pin1 seen 10 (set 2 armed: v(10))    0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 7X; failed 7
    pin1 seen 11 (acts 12)               0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 1T 1T 7X; failed 7
    pin0 seen 8 (set 1 acts 9)           0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 6X; failed 6
    pin0 seen 9 (set 2 from 10)          0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 1T 1T 1T 1T 3X; done
    |}]
;;

let%expect_test "acts: S3 (room shows at r + 1), S4 (the word after HS acts at r + 1)" =
  let tb = create () in
  tb.bit_time <- 1;
  List.iter [ 2; 3; 4 ] ~f:(fun n ->
    load tb [ item ~st:Send (Skip (N n)); item (Skip (N 1)); item ~hs:true (Skip (N 1)); mov ~inf:true (r 1) 1; done_ ];
    go tb;
    Stdio.printf "first item %d bits: %s; %s\n" n (String.concat ~sep:" " (List.rev tb.trace)) (log_line ~drop:[] tb));
  [%expect {|
    first item 2 bits: 0T 1T 2T 3s 3T 4X; 0 commit, 0 item ITEM skip 2 | rc 0 send | seq t 0 set 0, 1 item ITEM skip 1 | rc 0 | seq t 0 set 0, 1 item done, 2 item ITEM skip 1 | rc 0 hs | seq t 0 set 0, 2 item done, 3 item done
    first item 3 bits: 0T 1T 2s 2T 3s 3T 4X; 0 commit, 0 item ITEM skip 3 | rc 0 send | seq t 0 set 0, 1 item ITEM skip 1 | rc 0 | seq t 0 set 0, 2 item done, 3 item ITEM skip 1 | rc 0 hs | seq t 0 set 0, 3 item done, 4 item done
    first item 4 bits: 0T 1T 2s 2s 2T 3s 3T 4X; 0 commit, 0 item ITEM skip 4 | rc 0 send | seq t 0 set 0, 1 item ITEM skip 1 | rc 0 | seq t 0 set 0, 3 item done, 4 item ITEM skip 1 | rc 0 hs | seq t 0 set 0, 4 item done, 5 item done
    |}]
;;

let%expect_test "S: a TIMED's condition seen at S - 1, S, S + 1 (S = 2)" =
  let tb = create () in
  let prog = [ nop (); nop (); timed ~t:4 ~c:(src (Level 0)) (Cycles 10); done_; fail 4 ] in
  List.iter [ 0; 1; 2; 3 ] ~f:(fun at ->
    tb.pins <- 0;
    load tb prog;
    go tb ~each:(fun n ->
      if n = at then tb.pins <- 1;
      None);
    Stdio.printf "pin0 seen from %d: " at;
    print_trace tb);
  [%expect {|
    pin0 seen from 0: 0R 1R 2T 3X
    pin0 seen from 1: 0R 1R 2T 3X
    pin0 seen from 2: 0R 1R 2T 3X
    pin0 seen from 3: 0R 1R 2T 2T 2T 3X
    |}]
;;

let%expect_test "E: ~on vs the condition vs the timeout at E - 1, E, E + 1 (timeout E = 3)" =
  let tb = create () in
  on_entry tb 0 (src (Level 0)) 5;
  set1 tb;
  (* cond (pin1) -> 1, timeout -> 3, ~on (pin0) -> 5 *)
  let prog = [ timed ~mid:1 ~c:(src (Level 1)) ~t:3 (Cycles 4); fail 1; done_; run ~nx:Fail ~t:3 Nop; done_; fail 5 ] in
  List.iter
    [ "nothing", []
    ; "cond seen 2 (E = 3)", [ 2, 2 ]
    ; "~on and cond seen 2", [ 2, 3 ]
    ; "~on seen 1 (cut at E - 1)", [ 1, 1 ]
    ; "~on seen 2 (cut at E)", [ 2, 1 ]
    ; "~on seen 3 (E + 1: run)", [ 3, 1 ]
    ]
    ~f:(fun (what, changes) ->
      tb.pins <- 0;
      load tb prog;
      go tb ~each:(fun n ->
        List.iter changes ~f:(fun (m, v) -> if m = n then tb.pins <- v);
        None);
      Stdio.printf "%-26s %-24s %s\n" what (String.concat ~sep:" " (List.rev tb.trace)) (status tb));
  [%expect {|
    nothing                    0T 0T 0T 0T 3X           failed 3
    cond seen 2 (E = 3)        0T 0T 0T 0T 1X           failed 1
    ~on and cond seen 2        0T 0T 0T 0T 5X           failed 5
    ~on seen 1 (cut at E - 1)  0T 0T 0T 5X              failed 5
    ~on seen 2 (cut at E)      0T 0T 0T 0T 5X           failed 5
    ~on seen 3 (E + 1: run)    0T 0T 0T 0T 3R 5X        failed 5
    |}]
;;

let%expect_test "E, EC: EC := 1 at E + 1 (a wait's E at 3, 4, 5; ~elapsed of the next at 9)" =
  let tb = create () in
  let prog = [ timed ~c:(src (Level 0)) ~t:1 (Cycles 20); nop (); nop (); timed ~c:(src (Level 1)) ~t:4 ~elapsed:(r 2, 16) (Cycles 20); done_ ] in
  List.iter [ 2; 3; 4 ] ~f:(fun at ->
    tb.pins <- 0;
    load tb prog;
    go tb ~each:(fun n ->
      if n = at then tb.pins <- tb.pins lor 1;
      if n = 8 then tb.pins <- tb.pins lor 2;
      None);
    Stdio.printf "pin0 seen %d: %s; r2 = %d\n" at (String.concat ~sep:" " (List.rev tb.trace)) (get tb (r 2)));
  [%expect {|
    pin0 seen 2: 0T 0T 0T 0T 1R 2R 3T 3T 3T 3T 4X; r2 = 6
    pin0 seen 3: 0T 0T 0T 0T 0T 1R 2R 3T 3T 3T 4X; r2 = 5
    pin0 seen 4: 0T 0T 0T 0T 0T 0T 1R 2R 3T 4X; r2 = 3
    |}]
;;

let%expect_test "R: the S1 word acts at R + 1; trailing INF work (R = its last word done)" =
  let tb = create () in
  List.iter [ 0; 1; 2 ] ~f:(fun dl ->
    let work = if dl = 0 then [] else [ mov ~inf:true ~dl:(dl - 1) (r 1) dl ] in
    load tb ([ item ~st:Send ~hs:true (Skip (N 3)) ] @ work @ [ mov (r 2) 1; done_ ]);
    go tb;
    Stdio.printf "INF cycles %d: %s; %s\n" dl (String.concat ~sep:" " (List.rev tb.trace)) (log_line tb));
  [%expect {|
    INF cycles 0: 0T 1s 1s 1R 2X; 0 commit, 2 R
    INF cycles 1: 0T 1s 1s 1T 2R 3X; 0 commit, 4 R
    INF cycles 2: 0T 1s 1s 1T 1T 2R 3X; 0 commit, 5 R
    |}]
;;

let%expect_test "commit: a stream's takes commit at R, rewind if cut by then (~on at R - 1, R, R + 1)" =
  let tb = create () in
  on_entry tb 0 (src (Level 0)) 3;
  set1 tb;
  let stream = Isa.Stream { ch = 2; has_else = false; words = N 2; into = None } in
  (* R = 31: the item's last bit; 2 words of ch2 *)
  let prog = [ item ~st:Send ~mid:1 stream; mov (r 1) 1; done_; fail 3 ] in
  List.iter [ 30; 31; 32 ] ~f:(fun cut ->
    while level tb 2 < 2 do
      host_push tb 2 0x5555
    done;
    tb.pins <- 0;
    load tb prog;
    go tb ~each:(fun n ->
      if n = cut - 1 then tb.pins <- 1;
      None);
    Stdio.printf "~on at %d: %s, ch2 level %d; %s\n" cut (status tb) (level tb 2) (log_line tb));
  [%expect {|
    ~on at 30: failed 3, ch2 level 2; 0 commit, 0 take 5555, 16 take 5555, 30 cut, 30 rewind 2
    ~on at 31: failed 3, ch2 level 2; 0 commit, 0 take 5555, 16 take 5555, 31 cut, 31 rewind 2
    ~on at 32: failed 3, ch2 level 0; 0 commit, 0 take 5555, 16 take 5555, 31 R, 31 commit 2, 33 cut
    |}]
;;

let%expect_test "commit: an underrun tested at D - 1 = 15 (word 1's D = 16; the host's word shows at 14, 15, 16)" =
  let tb = create () in
  let prog has_else = [ item ~st:Send ~t:4 (Stream { ch = 2; has_else; words = N 2; into = None }); done_; done_; done_; fail 4 ] in
  List.iter [ true, 14; true, 15; true, 16; false, 15; false, 16 ] ~f:(fun (has_else, at) ->
    host_push tb 2 0x1111;
    load tb (prog has_else);
    (* the second word's bytes at at - 2, at - 1: level 2 from at *)
    go tb ~each:(fun n -> if n = at - 2 then Some (data_at 2, 0x22) else if n = at - 1 then Some (data_at 2, 0x22) else None);
    Stdio.printf "%s, word 1 shows at %d: %d cycles, %s, chan2 %d, level %d; %s\n"
      (if has_else then "ELSE" else "no ELSE")
      at (cycles tb) (status tb) (chan_status tb 2) (level tb 2) (log_line tb);
    write tb (addr "chan" 2) 3;
    while level tb 2 > 0 do
      load tb [ pop ~ch:2 ~last:true (Reg (r 30)) 0; done_ ];
      go tb
    done);
  [%expect {|
    ELSE, word 1 shows at 14: 32 cycles, done, chan2 0, level 0; 0 commit, 0 take 1111, 16 take 2222, 31 R, 31 commit 2
    ELSE, word 1 shows at 15: 32 cycles, done, chan2 0, level 0; 0 commit, 0 take 1111, 16 take 2222, 31 R, 31 commit 2
    ELSE, word 1 shows at 16: 16 cycles, failed 4, chan2 0, level 2; 0 commit, 0 take 1111, 15 event -> 4, 15 rewind 1
    no ELSE, word 1 shows at 15: 32 cycles, done, chan2 0, level 0; 0 commit, 0 take 1111, 16 take 2222, 31 R, 31 commit 2
    no ELSE, word 1 shows at 16: 32 cycles, done, chan2 2, level 1; 0 commit, 0 take 1111, 16 underrun, 0s, 31 R, 31 commit 1
    |}]
;;

let%expect_test "PD, release: S2 ends at the release (R + 1, 2, 3; the hold is current at R + 2); PD commits at S" =
  let tb = create () in
  tb.show_pins <- true;
  write_entry tb ~e:2 "pin" 2;
  write_entry tb ~e:3 "pin" 2;
  List.iter [ 1; 2; 3 ] ~f:(fun d ->
    tb.release_delay <- d;
    load tb [ item ~st:Send (Skip (N 2)); drv 3 High; hold ~t:3 (Cycles 2); done_ ];
    go tb;
    Stdio.printf "release at R + %d: %s; %s\n" d (String.concat ~sep:" " (List.rev tb.trace)) (log_line tb));
  tb.release_delay <- 0;
  [%expect {|
    release at R + 1: 0T(zz) 1s(zz) 1R(zz) 2T(1z) 2T(1z) 3X(zz); 0 commit, 1 R, 3 commit
    release at R + 2: 0T(zz) 1s(zz) 1R(zz) 2T(1z) 2T(1z) 3X(zz); 0 commit, 1 R, 3 commit
    release at R + 3: 0T(zz) 1s(zz) 1R(zz) 2s(zz) 2T(1z) 2T(1z) 3X(zz); 0 commit, 1 R, 4 commit
    |}]
;;

let%expect_test "domain: in a run ~on cuts at its NX word's last cycle (~on seen at 1, 2, 3; word 1 ends at 3)" =
  let tb = create () in
  on_entry tb 0 (src (Level 0)) 5;
  set1 tb;
  let prog = [ nop ~mid:1 (); nop ~nx:Next ~dl:2 (); hold ~t:4 (Cycles 4); done_; done_; fail 5 ] in
  List.iter [ 1; 2; 3; 4 ] ~f:(fun at ->
    tb.pins <- 0;
    load tb prog;
    go tb ~each:(fun n ->
      if n = at then tb.pins <- 1;
      None);
    Stdio.printf "pin0 seen %d: %s; %s\n" at (String.concat ~sep:" " (List.rev tb.trace)) (status tb));
  [%expect {|
    pin0 seen 1: 0R 1R 1R 1R 5X; failed 5
    pin0 seen 2: 0R 1R 1R 1R 5X; failed 5
    pin0 seen 3: 0R 1R 1R 1R 2T 5X; failed 5
    pin0 seen 4: 0R 1R 1R 1R 2T 2T 5X; failed 5
    |}]
;;

let%expect_test "the end: X = max (the DONE word's last cycle + 1 = 3, the release at 2, 3, 4)" =
  let tb = create () in
  List.iter [ 1; 2; 3 ] ~f:(fun d ->
    tb.release_delay <- d;
    load tb [ item ~st:Send (Skip (N 2)); imm ~nx:Done (Ilogic { d = r 1; a = Zero; imm = 7; w = 16; lut = 0b1010 }) ];
    go tb;
    Stdio.printf "release at R + %d: %s, %s\n" d (String.concat ~sep:" " (List.rev tb.trace)) (status tb));
  tb.release_delay <- 0;
  [%expect {|
    release at R + 1: 0T 1s 1R 1X, done
    release at R + 2: 0T 1s 1R 1X, done
    release at R + 3: 0T 1s 1R 1s 1X, done
    |}]
;;

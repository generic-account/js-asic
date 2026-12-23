(* The control core (hw/src/core.ml) at Isa.default, run on programs built
   from Isa words. The bit unit is a behavioural stand-in (below), the
   from_host channel is one word given by the test, the to_host channel
   records its pushes.

   Traces: one entry per cycle from the start (X0 = cycle 0), "pc" and the
   cycle's kind: R run, T timed step, s stalled, X the end. *)
open! Base
open Hardcaml
module Isa = Js_asic.Isa
module Map = Js_asic.Core.Map

let p = Isa.default

module K = Js_asic.Core.Make (struct
    let p = p
    let base = 0
  end)

module Port = K.Port

module W = struct
  module I = struct
    type 'a t =
      { clock : 'a
      ; clear : 'a
      ; bus : 'a Js_asic.Reg_bus.Master.t [@rtlprefix "bus_"]
      ; pin_level : 'a [@bits p.pins]
      ; ch_word : 'a [@bits 256]
      ; chan_has : 'a [@bits p.channels]
      ; chan_words : 'a list [@length p.channels] [@bits 16]
      ; bit : 'a Port.Of_bit.t [@rtlprefix "bit_"]
      }
    [@@deriving hardcaml]
  end

  module O = struct
    type 'a t =
      { core : 'a K.O.t [@rtlprefix "core_"]
      ; pc : 'a [@bits p.pc_bits]
      ; running : 'a
      ; x : 'a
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
    let e0 = wire 16 and e1 = wire 16 in
    let o, (m : K.monitor) =
      K.create_with_monitor
        Js_asic.Prog_store.model
        { K.I.clock = i.clock
        ; clear = i.clear
        ; bus = i.bus
        ; pin_level = i.pin_level
        ; chan_e0 = e0
        ; chan_e1 = e1
        ; chan_has = i.chan_has
        ; chan_words = i.chan_words
        ; bit = i.bit
        }
    in
    let entries = split_lsb ~part_width:16 i.ch_word in
    e0 <== mux o.chan_j entries;
    e1 <== mux (o.chan_j +:. 1) entries;
    { O.core = o
    ; pc = m.pc
    ; running = m.running
    ; x = m.x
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
   [bit_time], at least 1) and completes at r, its last cycle. A DATA
   received writes [rx] into its register at r. A STREAM of n 16-bit
   words: word i's first bit is due at D_i = start + 16 i x bit_time; it
   is taken there if its channel's "has" was shown at D_i - 1, else an
   underrun (ELSE: a leaf event at D_i; else UNF and 0s). The transfer
   ends normally in the first cycle its queue is empty and a word S1
   holds is current (E + 1 at the earliest): takes commit, the grid
   stays live, and the lines release [release_delay] cycles later
   (0: a transfer that does not drive its last bit). A cut, the end or
   an event drops the queue, rewinds takes and releases in the next
   cycle. Scripted inputs ([events], [tags]) are keyed by the cycle from
   X0. *)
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
  ; mutable ch_word : int list (* entries, J = 0 first *)
  ; mutable chan_has : int
  ; mutable has_hist : (int * int) list (* cycle, chan_has shown *)
  ; mutable chan_words : int (* whole words, every channel *)
  ; mutable tags : (int * (int * int)) list (* cycle, (first register, count) *)
  ; mutable queue : item list
  ; mutable head_start : int
  ; mutable receiving : bool
  ; mutable held : bool (* lines held by the transfer *)
  ; mutable grid : bool
  ; mutable release_at : int
  ; mutable release_delay : int
  ; mutable events : (int * int) list (* cycle, vector *)
  ; mutable bit_time : int
  ; mutable rx : int
  ; mutable taken : int (* stream words taken, not committed *)
  ; mutable committed : int
  ; mutable trace : string list (* newest first *)
  ; mutable log : string list (* newest first *)
  ; mutable show_pins : bool (* pins 3 and 2 in the trace: 0, 1, z *)
  ; mutable x0 : int
  ; mutable xend : int
  }

let b2 = Bits.to_bool
let bi x = Bits.to_int !x

let nop_word =
  { Isa.head = { nx = Seq; t = 0; mid = 0; ms = false }
  ; body = Run { c = { inv = false; src = False }; dl = 0; inf = false; op = Nop }
  }
;;

let create () =
  let sim = Sim.create W.create in
  let tb =
    { sim
    ; cycle = 0
    ; pins = 0
    ; ch_word = []
    ; chan_has = 0
    ; has_hist = []
    ; chan_words = 0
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
    ; committed = 0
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

let duration tb (it : Isa.item) =
  let bits =
    match it.payload with
    | Skip (N n) -> n
    | Const { len; reps; _ } -> len * reps
    | Data { len; _ } -> len
    | Stream { words = N n; _ } -> 16 * n
    | _ -> 1
  in
  bits * tb.bit_time
;;

let head_end tb = match tb.queue with h :: _ -> Some (tb.head_start + h.d - 1) | [] -> None
let has_at tb c = Option.value (List.Assoc.find tb.has_hist ~equal:Int.equal c) ~default:0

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
  let s1 =
    match word.body with
    | Run { inf; _ } | Imm { inf; _ } -> not inf
    | Timed { cont; _ } -> not cont
    | Item _ -> is_start && not continues
  in
  (* the transfer's normal end: its queue empty, a word S1 holds current *)
  if tb.held && List.is_empty tb.queue && s1
  then (
    log "ended";
    if tb.taken > 0 then log "commit %d" tb.taken;
    tb.committed <- tb.committed + tb.taken;
    tb.taken <- 0;
    tb.held <- false;
    tb.grid <- true;
    tb.release_at <- tb.cycle + tb.release_delay);
  let head = List.hd tb.queue in
  let completes = match head_end tb with Some r -> r <= tb.cycle | None -> false in
  let stream_due =
    match head with
    | Some { stream = Some (ch, n, els); _ } ->
      let per = 16 * tb.bit_time
      and o = tb.cycle - tb.head_start in
      if o % per = 0 && o / per < n then Some (ch, els) else None
    | _ -> None
  in
  let underrun =
    match stream_due with
    | Some (ch, _) -> (has_at tb (tb.cycle - 1) lsr ch) land 1 = 0
    | None -> false
  in
  let ev =
    match List.Assoc.find tb.events ~equal:Int.equal (rel tb), stream_due with
    | Some v, _ -> Some v
    | None, Some (_, true) when underrun -> Some (Option.value_exn head).leaf
    | _ -> None
  in
  let bu = i.bit in
  let set r v = r := Bits.of_int ~width:(Bits.width !r) v in
  let setb r v = r := Bits.of_bool v in
  setb bu.room (List.length tb.queue < p.queue);
  setb bu.continues continues;
  setb bu.released ((not tb.held) && tb.cycle >= tb.release_at);
  setb bu.active (not (List.is_empty tb.queue));
  setb bu.hs_done (completes && (Option.value_exn head).hs);
  setb bu.event (Option.is_some ev);
  set bu.vector (Option.value ev ~default:0);
  set bu.unf
    (match stream_due with
     | Some (ch, false) when underrun -> 1 lsl ch
     | _ -> 0);
  let wr = if completes then Option.bind head ~f:(fun h -> h.wr) else None in
  setb bu.rf_we (Option.is_some wr);
  set bu.rf_waddr (Option.value_map wr ~default:0 ~f:fst);
  set bu.rf_wdata (Option.value_map wr ~default:0 ~f:snd);
  set i.pin_level tb.pins;
  i.ch_word
  := Bits.concat_lsb
       (List.init 16 ~f:(fun j -> Bits.of_int ~width:16 (Option.value (List.nth tb.ch_word j) ~default:0)));
  set i.chan_has tb.chan_has;
  tb.has_hist <- (tb.cycle, tb.chan_has) :: tb.has_hist;
  List.iter i.chan_words ~f:(fun w -> set w tb.chan_words);
  let tag = List.Assoc.find tb.tags ~equal:Int.equal (rel tb) in
  setb bu.tag (Option.is_some tag);
  set bu.tag_lo (Option.value_map tag ~default:0 ~f:fst);
  set bu.tag_n (Option.value_map tag ~default:0 ~f:snd);
  let bus = i.bus in
  setb bus.write (Option.is_some write);
  setb bus.read (Option.is_some read);
  (match write, read with
   | Some (a, d), _ ->
     set bus.addr a;
     set bus.wdata d
   | None, Some a -> set bus.addr a
   | None, None -> ());
  Cyclesim.cycle tb.sim;
  let o = Cyclesim.outputs ~clock_edge:Before tb.sim in
  let c = o.core in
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
  if b2 !(c.bit.push) then log "item %s" (Isa.show word);
  (* a cut or the end wins the cycle: no take, completion or event *)
  let cut = b2 !(c.bit.cut) || b2 !(c.bit.stop) in
  let completes = completes && not cut
  and ev = if cut then None else ev
  and underrun = underrun && not cut in
  if completes then log "item done";
  if Option.is_some ev then log "event -> %d" (Option.value_exn ev);
  if underrun then log "underrun";
  (match stream_due with
   | _ when cut -> ()
   | Some _ when not underrun ->
     tb.taken <- tb.taken + 1;
     log "take"
   | Some (_, false) -> log "0s"
   | _ -> ());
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
  if b2 !(c.bit.step) then tb.grid <- false;
  if b2 !(c.bit.push)
  then (
    match word.body with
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
      let first = List.is_empty tb.queue in
      if first then tb.head_start <- Int.max tb.cycle tb.head_start;
      tb.queue <- tb.queue @ [ { d = duration tb it; hs = it.hs; wr; stream; leaf } ];
      (* a stream's first word is due as it becomes current: here *)
      (match stream with
       | Some (ch, n, _) when first && n > 0 && tb.head_start = tb.cycle ->
         if (has_at tb (tb.cycle - 1) lsr ch) land 1 = 1
         then (
           tb.taken <- tb.taken + 1;
           log "take")
         else log "underrun at the first bit (not modelled)"
       | _ -> ())
    | _ -> ());
  tb.cycle <- tb.cycle + 1;
  o
;;

(* ------------------------------------------------------------------ *)
(* Host                                                                *)
(* ------------------------------------------------------------------ *)

let write tb a d = ignore (step tb ~write:(a, d) : _ W.O.t)

let read tb a =
  ignore (step tb ~read:a : _ W.O.t);
  bi (Cyclesim.outputs tb.sim).core.bus.rdata
;;

let addr ?e name b = Map.addr p name ?e b

(* Write [bits] bits of [v] into entry [e] of region [name], low byte first. *)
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

(* Start transaction [k] (entry[k] := [entry], None: kept) and run until the end, at
   most [max] cycles; [each] is called before every cycle with the cycle
   number from X0 and may return a bus write. *)
let go ?(k = 0) ?(entry = Some 0) ?(max = 200) ?(each = fun _ -> None) tb =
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

(* ------------------------------------------------------------------ *)
(* Words                                                               *)
(* ------------------------------------------------------------------ *)

let hd ?(nx = Isa.Seq) ?(t = 0) ?(mid = 0) ?(ms = false) () = { Isa.nx; t; mid; ms }
let src s = { Isa.inv = false; src = s }
let nsrc s = { Isa.inv = true; src = s }
let ff = src False

let run ?nx ?t ?mid ?ms ?(c = ff) ?(dl = 0) ?(inf = false) op =
  { Isa.head = hd ?nx ?t ?mid ?ms (); body = Run { c; dl; inf; op } }
;;

let imm ?nx ?t ?mid ?ms ?(dl = 0) ?(inf = false) op = { Isa.head = hd ?nx ?t ?mid ?ms (); body = Imm { dl; inf; op } }

let timed ?nx ?t ?mid ?ms ?(c = ff) ?elapsed ?(cont = false) len =
  { Isa.head = hd ?nx ?t ?mid ?ms (); body = Timed { c; len; elapsed; cont } }
;;

(* A hold always times out: NX = JMP to [t]. *)
let hold ?mid ?ms ~t len = timed ~nx:Jmp ~t ?mid ?ms len

let item ?nx ?t ?mid ?ms ?(rc = 0) ?(rx = false) ?(hs = false) ?st payload =
  { Isa.head = hd ?nx ?t ?mid ?ms (); body = Item { rc; rx; hs; st; payload } }
;;

let nop ?nx ?t ?mid ?ms ?dl () = run ?nx ?t ?mid ?ms ?dl Nop
let done_ = run ~nx:Done Nop
let r n = Isa.R n
let mov ?dl d v = imm ?dl (Ilogic { d; a = Zero; imm = v; w = 16; lut = 0b1010 })
let move ?dl d a = run ?dl (Logic { d; a = Zero; b = a; w = 16; lut = 0b1010 })

let cmp ?(neg = false) ?(inv_b = false) ?(chain = false) f a b kind =
  Isa.Cmp { f = Some f; a; b; kind; neg; inv_b; chain }
;;

let add ?(cin = Isa.C0) ?(inv_a = false) ?(inv_b = false) ?(w = 16) d a b = Isa.Add { d; a; b; w; cin; inv_a; inv_b }
let fsh ?(accum = false) ?(inv = false) ?(lo = 0) ?(w = 16) d a k = Isa.Fsh { d; a; k; lo; w; accum; inv }
let fshp ?(left = false) ?(byb = false) ?(inv = false) d a b = Isa.Fshp { d; a; b; w = 16; left; byb; inv }

(* ~on entry e: condition and target; set k (1-based): armed and own masks *)
let on_entry tb e c target = write_entry tb ~e "on" (Isa.cond_value p c lor (target lsl Isa.cond_bits p))
let set_entry tb k ~arm ~own = write_entry tb ~e:(k - 1) "set" (arm lor (own lsl p.on_entries))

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
    ; run ~nx:Br ~t:8 ~c:(src (Flag 0)) ~dl:1 (cmp 0 Zero Zero Eq) (* 6 BR taken *)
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
  Stdio.printf "%-28s %04x %s\n" what got (if got = want then "ok" else Printf.sprintf "BAD, want %04x" want)
;;

let%expect_test "every ALU op: results and cycles (1 + DL)" =
  let tb = create () in
  List.iter [ 0, 0x1234; 1, 0x00ff; 2, 0xf00f; 3, 0x8001; 4, 0x0005; 5, 0x1000; 6, 4; 7, 0x14; 8, 0xa5a5 ]
    ~f:(fun (n, v) -> set tb (r n) v);
  let logic ?(w = 16) d a b lut = run (Logic { d; a; b; w; lut }) in
  let c ?dl x = run ?dl x in
  load
    tb
    [ c ~dl:1 (add (r 10) (r 0) (r 1)) (* 0 *)
    ; c (add (r 11) (r 0) (r 1) ~cin:C1 ~inv_b:true)
    ; imm ~dl:2 (Iadd { d = r 12; a = r 2; imm = 0x1001; w = 16; cin = C0; inv_a = false })
    ; c (add (r 13) Zero Zero ~cin:Cy)
    ; imm (Iadd { d = r 14; a = r 0; imm = 0xff; w = 8; cin = C0; inv_a = false })
    ; logic (r 15) (r 0) (r 1) 0b1000 (* 5: and *)
    ; logic (r 16) (r 0) (r 2) 0b0110 (* xor *)
    ; mov (r 17) 0xbeef
    ; logic ~w:12 (r 18) (r 0) Zero 0b0011 (* not a, 12 bits *)
    ; c ~dl:2 (cmp 0 (r 0) (r 0) Eq)
    ; c (cmp ~neg:true 1 (r 0) (r 1) Eq) (* 10: NE *)
    ; c (cmp 2 (r 1) (r 0) Lt)
    ; c (cmp ~neg:true 3 (r 1) (r 0) Lt) (* GE *)
    ; c (cmp 4 (r 0) (r 1) Gt)
    ; c (cmp ~neg:true 5 (r 0) (r 1) Gt) (* LE *)
    ; imm (Icmp { f = Some 6; a = r 3; imm = 0x8002; kind = Lt; neg = false; chain = false }) (* 15 *)
    ; c (cmp 7 (r 0) (r 2) Lt)
    ; c (cmp ~chain:true 7 (r 1) (r 3) Lt) (* (00ff:1234) < (8001:f00f) *)
    ; c (cmp 8 (r 0) (r 5) Lt)
    ; c (cmp ~chain:true 8 (r 4) (r 4) Lt) (* (0005:1234) < (0005:1000) *)
    ; c (cmp 9 (r 4) (r 4) Eq) (* 20 *)
    ; c (cmp ~chain:true 9 (r 0) (r 0) Eq)
    ; c (fsh (r 19) (r 0) 4) (* (r1:r0) >> 4 *)
    ; c (fsh ~lo:8 (r 20) Zero 8) (* (r0:zero) >> 8, bits [8, 16) *)
    ; c (fsh ~accum:true ~w:8 (r 20) (r 1) 0)
    ; c (Sel { d = Zero; a = r 6; b = Zero; inv = false }) (* 25: PR = 4 *)
    ; c (fshp (r 21) (r 0) (r 1)) (* (r1:r0) >> 4, r1 the last word *)
    ; c (fshp ~left:true (r 22) (r 1) (r 0)) (* ((r1:r0) << 4)[31:16], r0 the last word *)
    ; c (Sel { d = Zero; a = r 7; b = Zero; inv = false }) (* PR = 0x14: q = 1, r = 4 *)
    ; c (fshp (r 23) (r 0) (r 1))
    ; c (fshp ~left:true (r 24) (r 1) (r 0)) (* 30 *)
    ; c (fshp ~byb:true (r 25) (r 0) (r 6))
    ; c (fshp ~byb:true ~left:true (r 26) (r 0) (r 6))
    ; c (Mux { d = r 27; a = r 0; b = r 1; sel = By (src (Flag 0)); inv_a = false; inv_b = false })
    ; c (Mux { d = r 28; a = r 0; b = r 1; sel = Pr_ge 3; inv_a = false; inv_b = true })
    ; c (Mux { d = r 29; a = r 0; b = r 1; sel = Pr_ge 21; inv_a = false; inv_b = false }) (* 35 *)
    ; imm (Imux { d = r 30; a = r 0; imm = 0x5555; sel = By (src (Flag 3)); inv_a = false })
    ; imm (Imux { d = r 31; a = r 0; imm = 0x5555; sel = By (nsrc (Flag 0)); inv_a = true })
    ; c (Bset { d = r 9; a = r 0; k = 15; c = src True })
    ; c (Bset { d = r 2; a = r 0; k = 4; c = nsrc True })
    ; c (Btst { f = 10; a = r 0; k = 2; inv = false }) (* 40 *)
    ; c (Btst { f = 11; a = r 0; k = 0; inv = true })
    ; c (Sel { d = r 3; a = r 6; b = r 1; inv = false })
    ; imm (Isel { d = r 4; a = r 0; imm = 0x7777; inv = true })
    ; run ~c:(src (Flag 10)) (Fop { f = 12; x = Flag 0; y = Flag 3; lut = 0x40 })
    ; run ~c:(src (Flag 10)) (Fop { f = 13; x = Flag 0; y = Flag 3; lut = 0xbf }) (* 45 *)
    ; move (Thr 2) (r 1)
    ; move Slh (r 1)
    ; move (Sl 3) (r 0) (* SL3 := SLH:r0; SLH := 0 *)
    ; move (Sl 4) (r 0)
    ; c (fsh ~inv:true ~lo:4 ~w:12 (r 5) (r 8) 0) (* 50 *)
    ; c (fshp ~inv:true ~byb:true (r 6) (r 8) (r 7)) (* r7 = 0x14 >= 16: 0 *)
    ; c (add ~inv_a:true (r 7) (r 0) Zero ~cin:C1) (* -r0 *)
    ; nop ~dl:3 ()
    ; done_
    ];
  go tb;
  Stdio.printf "%s; %s, %d cycles\n" (per_word tb) (status tb) (cycles tb);
  List.iter
    [ "add", 10, 0x1333
    ; "add ~b + 1 (sub)", 11, 0x1135
    ; "imm add (carry out)", 12, 0x0010
    ; "add 0 + 0 + CY", 13, 1
    ; "imm add /8", 14, 0x33
    ; "logic and", 15, 0x0034
    ; "logic xor", 16, 0xe23b
    ; "imm logic load", 17, 0xbeef
    ; "logic not /12", 18, 0x0dcb
    ; "fsh (b:a) >> 4", 19, 0xf123
    ; "fsh, fsh accum (concat)", 20, 0x34ff
    ; "fshp right, pr 4", 21, 0xf123
    ; "fshp left, pr 4", 22, 0x0ff1
    ; "fshp right, pr 20", 23, 0x000f
    ; "fshp left, pr 20", 24, 0x2340
    ; "fshp byb right", 25, 0x0123
    ; "fshp byb left", 26, 0x2340
    ; "mux by f0", 27, 0x1234
    ; "mux pr >= 3", 28, 0x1234
    ; "mux pr >= 21, ~b", 29, 0x00ff
    ; "imm mux by f3", 30, 0x1234
    ; "imm mux by ~f0, ~a", 31, 0xedcb
    ; "bset 15 := true", 9, 0x9234
    ; "bset 4 := ~true", 2, 0x1224
    ; "sel d := b", 3, 0x00ff
    ; "imm sel d := imm", 4, 0x7777
    ; "fsh ~ [4, 12)", 5, 0x0a50
    ; "fshp byb, amount >= 16", 6, 0x0000
    ; "add ~a + 1 (neg)", 7, 0xedcc
    ]
    ~f:(fun (what, n, want) -> check (Printf.sprintf "%s (r%d)" what n) (get tb (r n)) want);
  Stdio.printf "flags f0..f13: %s (want 11101011011110)\n"
    (String.concat (List.init 14 ~f:(fun f -> Int.to_string (flag tb f))));
  [%expect {|
    0:2 1:1 2:3 3:1 4:1 5:1 6:1 7:1 8:1 9:3 10:1 11:1 12:1 13:1 14:1 15:1 16:1 17:1 18:1 19:1 20:1 21:1 22:1 23:1 24:1 25:1 26:1 27:1 28:1 29:1 30:1 31:1 32:1 33:1 34:1 35:1 36:1 37:1 38:1 39:1 40:1 41:1 42:1 43:1 44:1 45:1 46:1 47:1 48:1 49:1 50:1 51:1 52:1 53:4; done, 62 cycles
    add (r10)                    1333 ok
    add ~b + 1 (sub) (r11)       1135 ok
    imm add (carry out) (r12)    0010 ok
    add 0 + 0 + CY (r13)         0001 ok
    imm add /8 (r14)             0033 ok
    logic and (r15)              0034 ok
    logic xor (r16)              e23b ok
    imm logic load (r17)         beef ok
    logic not /12 (r18)          0dcb ok
    fsh (b:a) >> 4 (r19)         f123 ok
    fsh, fsh accum (concat) (r20) 34ff ok
    fshp right, pr 4 (r21)       f123 ok
    fshp left, pr 4 (r22)        0ff1 ok
    fshp right, pr 20 (r23)      000f ok
    fshp left, pr 20 (r24)       2340 ok
    fshp byb right (r25)         0123 ok
    fshp byb left (r26)          2340 ok
    mux by f0 (r27)              1234 ok
    mux pr >= 3 (r28)            1234 ok
    mux pr >= 21, ~b (r29)       00ff ok
    imm mux by f3 (r30)          1234 ok
    imm mux by ~f0, ~a (r31)     edcb ok
    bset 15 := true (r9)         9234 ok
    bset 4 := ~true (r2)         1224 ok
    sel d := b (r3)              00ff ok
    imm sel d := imm (r4)        7777 ok
    fsh ~ [4, 12) (r5)           0a50 ok
    fshp byb, amount >= 16 (r6)  0000 ok
    add ~a + 1 (neg) (r7)        edcc ok
    flags f0..f13: 11101011011110 (want 11101011011110)
    |}]
;;

let fail n = run ~nx:Fail ~t:n Nop
let eq f = cmp f Zero Zero Eq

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
  (* waits; EC counts from the cycle after a timed step's last *)
  let wait ?nx ?t ?elapsed ?cont c len = timed ?nx ?t ?elapsed ?cont ~c len in
  load
    tb
    [ hold ~t:1 (Cycles 3)
    ; nop ()
    ; nop ()
    ; wait ~t:9 ~elapsed:(r 5, 16) (src (Level 0)) (Cycles 20) (* 3: pin0 seen at 8: E = 9 *)
    ; wait ~t:6 ~elapsed:(r 6, 2) (src (Level 1)) (Cycles 4) (* 4: times out to 6 *)
    ; done_
    ; wait ~nx:Jmp ~t:8 ~elapsed:(r 12, 24) (src (Level 0)) (Cycles 0) (* 6: held before S: E = S *)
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

let set1 tb = set_entry tb 1 ~arm:1 ~own:1

let%expect_test "~on cuts a timed step at once, a run at the step's end" =
  let tb = create () in
  on_entry tb 0 (src (Level 1)) 7;
  set1 tb;
  let tail = [ mov (r 9) 0x77; done_ ] in
  load tb ([ hold ~t:1 ~mid:1 ~ms:true (Cycles 30); done_; nop (); nop (); nop (); nop (); nop () ] @ tail);
  tb.pins <- 0;
  go tb ~each:(fun n ->
    if n = 5 then tb.pins <- 2;
    None);
  print_trace tb;
  print_log tb;
  (* in a run: pending from cycle 2 until the last cycle of word 2 (NX = NEXT) *)
  tb.pins <- 0;
  load
    tb
    ([ nop ~mid:1 ~ms:true (); nop ~dl:2 (); nop ~nx:Next ~dl:1 (); hold ~t:4 (Cycles 20); done_; nop (); nop () ]
     @ tail);
  go tb ~each:(fun n ->
    if n = 1 then tb.pins <- 2;
    None);
  print_trace tb;
  (* MID 0 keeps the caller's set *)
  tb.pins <- 0;
  load tb ([ nop ~nx:Call ~t:4 ~mid:1 ~ms:true (); done_; done_; done_; timed ~nx:Ret (Cycles 9); done_; done_ ] @ tail);
  go tb ~each:(fun n ->
    if n = 3 then tb.pins <- 2;
    None);
  print_trace tb;
  (* already true as the machine starts (MS clears BF): fires in its first cycle *)
  tb.pins <- 2;
  load tb ([ hold ~t:1 ~mid:1 ~ms:true (Cycles 9); done_; done_; done_; done_; done_; done_ ] @ tail);
  go tb;
  print_trace tb;
  (* an ~on target with MID 1 and no MS: BF holds the condition, no second fire *)
  tb.pins <- 0;
  on_entry tb 0 (src (Level 1)) 2;
  load tb [ hold ~t:1 ~mid:1 ~ms:true (Cycles 9); done_; hold ~t:3 ~mid:1 (Cycles 4); done_ ];
  go tb ~each:(fun n ->
    if n = 2 then tb.pins <- 2;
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
    |}]
;;

let stop_ctrl = 0x40

let%expect_test "host stop beats ~on; a stop in a run waits for the step's end" =
  let tb = create () in
  on_entry tb 0 (src (Level 1)) 3;
  set1 tb;
  tb.pins <- 0;
  load tb [ hold ~t:1 ~mid:1 ~ms:true (Cycles 30); done_; done_; done_ ];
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

let drv pin level = run (Drv { pin; level })

let%expect_test "drives: PD commits at a timed step's S (after S2), a cut's target; pins rest at X" =
  let tb = create () in
  tb.show_pins <- true;
  write_entry tb "rest" (0b11 lsl 4) (* REST (value, enable) per pin: pin 2 rests high, the others released *);
  load
    tb
    [ drv 2 High; drv 3 Low; nop (); hold ~t:4 (Cycles 2); drv 2 Released; nop ~dl:1 (); hold ~t:7 (Cycles 1); done_ ];
  go tb;
  print_trace tb;
  print_log tb;
  (* after a transfer: the run waits for E (S1), the hold for the lines (S2) *)
  tb.release_delay <- 3;
  tb.bit_time <- 2;
  load tb [ item ~st:Send (Skip (N 3)); drv 2 Low; hold ~t:3 (Cycles 2); done_ ];
  go tb;
  print_trace tb;
  print_log tb;
  (* a cut's target commits as it acts (lines held to 16; the cut releases them) *)
  tb.release_delay <- 10;
  on_entry tb 0 (src (Level 1)) 3;
  set1 tb;
  tb.pins <- 0;
  load
    tb
    [ item ~st:Send ~mid:1 ~ms:true (Skip (N 3)); drv 3 High; nop ~nx:Jmp ~t:2 ~dl:3 (); hold ~t:4 (Cycles 2); done_ ];
  go tb ~each:(fun n ->
    if n = 7 then tb.pins <- 2;
    None);
  print_trace tb;
  print_log tb;
  [%expect {|
    0R(z1) 1R(z1) 2R(z1) 3T(01) 3T(01) 4R(01) 5R(01) 5R(01) 6T(0z) 7X(z1)
      3 commit
      8 commit
    0T(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1R(z1) 2s(z1) 2s(z1) 2T(z0) 2T(z0) 3X(z1)
      0 commit
      0 item ITEM skip 3 | rc 0 send | seq t 0 set 0
      5 item done
      6 ended
      9 commit
    0T(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1s(z1) 1R(z1) 2R(z1) 2R(z1) 2R(z1) 2R(z1) 3T(11) 3T(11) 4X(z1)
      0 commit
      0 item ITEM skip 3 | rc 0 send | seq t 0 set 1 ms
      5 item done
      6 ended
     10 cut
     11 commit
    |}]
;;

let pop ?(wait = false) ?(last = false) ?(k = 0) ?(w = 16) d j = run (Pop { d; ch = 0; j; last; wait; k; w })

let%expect_test "POP: no wait when a word is there; a POP that waits (E, then it executes)" =
  let tb = create () in
  tb.ch_word <- [ 0xabcd; 0x1234 ];
  tb.chan_has <- 1;
  load tb [ pop ~wait:true (Reg (r 0)) 0; pop ~last:true ~k:4 ~w:8 (Reg (r 1)) 1; done_ ];
  go tb;
  print_trace tb;
  print_log tb;
  Stdio.printf "r0 %04x r1 %04x\n" (get tb (r 0)) (get tb (r 1));
  tb.chan_has <- 0;
  load tb [ pop ~wait:true (Reg (r 2)) 0; pop ~last:true ~k:3 (Flg 5) 0; done_ ];
  go tb ~each:(fun n ->
    if n = 3 then tb.chan_has <- 1;
    None);
  print_trace tb;
  print_log tb;
  Stdio.printf "r2 %04x f5 %d\n" (get tb (r 2)) (flag tb 5);
  [%expect {|
    0R 1R 2X
      1 remove ch0
    r0 abcd r1 0023
    0s 0s 0s 0s 0s 0R 1R 2X
      0 commit
      6 remove ch0
    r2 abcd f5 1
    |}]
;;

let chan_status tb ch = read tb (addr "chan" ch)

let%expect_test "PUSH: entries, a flag, imm; no room at J = 0 drops the word (OVF)" =
  let tb = create () in
  set tb (r 0) 0x1234;
  set_flag tb 3 true;
  let push ?(last = false) ?(inv = false) a j = run (Push { a; ch = 1; j; last; inv }) in
  let ipush ?(last = false) imm j = Isa.Ipush { imm; ch = 1; j; last } in
  let prog =
    [ push (Reg (r 0)) 0
    ; push ~last:true (Flg 3) 1
    ; imm (ipush ~last:true 0xbeef 0)
    ; push ~inv:true ~last:true (Flg 3) 0
    ; done_
    ]
  in
  tb.chan_has <- 2;
  load tb prog;
  go tb;
  print_log tb;
  Stdio.printf "chan1 %d\n" (chan_status tb 1);
  tb.chan_has <- 0;
  go tb;
  print_log tb;
  Stdio.printf "chan1 %d" (chan_status tb 1);
  write tb (addr "chan" 1) 1;
  Stdio.printf ", cleared %d\n" (chan_status tb 1);
  [%expect {|
      0 push ch1[0] 1234
      1 push ch1[1] 0001 last
      2 push ch1[0] beef last
      3 push ch1[0] 0000 last
    chan1 0
    chan1 1, cleared 0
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
    ; mov (r 5) 0x55 (* S1: until E *)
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
     29 ended
    r3 005a r4 005b r5 0055
    0T 1s 1s 1s 4R 5X
      0 commit
      0 item ITEM skip 20 | rc 0 send | seq t 0 set 0
      3 event -> 4
    r5 0055 r6 0044
    |}]
;;

(* For each IR construct: words whose cycles are the DSL's cost (isa.ml
   section 9). Each program ends with a pure DONE (no cycle). *)
let%expect_test "IR constructs: cycles = the cost tables" =
  let tb = create () in
  List.iter [ 0, 0x1234; 1, 0x00ff; 2, 0x0005; 3, 0; 4, 2; 5, 3; 6, 5; 8, 0xabcd; 9, 0x0001 ] ~f:(fun (n, v) ->
    set tb (r n) v);
  set_flag tb 1 true;
  set_flag tb 2 true;
  tb.ch_word <- [ 0xabcd; 0x0042 ];
  tb.chan_has <- 0b11;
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
    ; ( "x := mux2 f1 a b"
      , 1 + 1
      , [ run ~dl:1 (Mux { d = x; a; b; sel = By (src (Flag 1)); inv_a = false; inv_b = false }) ]
      , Some 0x1234 )
    ; ( "x := mux r4 [a; b; r2]"
      , 2 + 1 + 1
      , [ run (Sel { d = x; a = r 4; b = a; inv = false })
        ; run (Mux { d = x; a = b; b = x; sel = Pr_ge 1; inv_a = false; inv_b = false })
        ; run ~dl:1 (Mux { d = x; a = r 2; b = x; sel = Pr_ge 2; inv_a = false; inv_b = false })
        ]
      , Some 0x0005 )
    ; ( "x := mux r4 [0x77; b; r2] (IMM SEL)"
      , 2 + 1 + 1
      , [ imm (Isel { d = x; a = r 4; imm = 0x77; inv = false })
        ; run (Mux { d = x; a = b; b = x; sel = Pr_ge 1; inv_a = false; inv_b = false })
        ; run ~dl:1 (Mux { d = x; a = r 2; b = x; sel = Pr_ge 2; inv_a = false; inv_b = false })
        ]
      , Some 0x0005 )
    ; "x := log_shift srl a r5", 1 + 1, [ run ~dl:1 (fshp ~byb:true x a (r 5)) ], Some 0x0246
    ; ( "x := log_shift srl (b:a) r5"
      , 2 + 2
      , [ run (Sel { d = Zero; a = r 5; b = Zero; inv = false }); run (fshp x a b); run ~dl:1 (fshp xh b b) ]
      , Some 0xe246 )
    ; "x := a (a move)", 1, [ move x a ], Some 0x1234
    ; "thr ch1 := a (a store)", 1, [ move (Thr 1) a ], None
    ; "sl0 := b:a (SLH first)", 2, [ move Slh b; move (Sl 0) a ], None
    ; "push ch1 a", 1 + 0, [ run (Push { a = Reg a; ch = 1; j = 0; last = true; inv = false }) ], None
    ; ( "push ch1 (b:a) (2 entries)"
      , 2 + 0
      , [ run (Push { a = Reg a; ch = 1; j = 0; last = false; inv = false })
        ; run (Push { a = Reg b; ch = 1; j = 1; last = true; inv = false })
        ]
      , None )
    ; ( "pop ch0 ~into:x (a word)"
      , 1
      , [ run (Pop { d = Reg x; ch = 0; j = 0; last = true; wait = true; k = 0; w = 16 }) ]
      , Some 0xabcd )
    ; ( "pop ch0 ~into:(xh:x) (2 entries)"
      , 2
      , [ run (Pop { d = Reg x; ch = 0; j = 0; last = false; wait = true; k = 0; w = 16 })
        ; run (Pop { d = Reg xh; ch = 0; j = 1; last = true; wait = false; k = 0; w = 16 })
        ]
      , Some 0xabcd )
    ; "branch (a ==: b) [] []", 1 + 1, [ cmpw ~dl:1 ~nx:Br ~t:1 ~c:(src (Flag 0)) 0 a b Eq ], None
    ; "drive pin0 high", 1, [ run (Drv { pin = 0; level = High }) ], None
    ; "goto (NOP + JMP)", 1, [ nop ~nx:Jmp ~t:1 () ], None
    ; "fail e", 0, [ fail 3 ], None
    ; "machine ~on (MID, MS on hold 7)", 7 + 0, [ hold ~t:1 ~mid:1 ~ms:true (Cycles 7) ], None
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
    ; ( "x := a +: b; hold (cycles_of x)"
      , 2 + 0x1333
      , [ addw ~dl:1 x a b; hold ~t:2 (From { r = x; two = false; floor = 0 }) ]
      , Some 0x1333 )
    ]
  in
  List.iter cases ~f:(fun (what, cost, words, want) ->
    load tb (words @ [ done_ ]);
    set tb x 0;
    go tb ~max:6000;
    let c = cycles tb in
    let value =
      match want with
      | None -> ""
      | Some v ->
        let got = get tb x in
        if got = v then Printf.sprintf " x %04x" got else Printf.sprintf " x %04x BAD, want %04x" got v
    in
    Stdio.printf "%-38s %d words %4d cycles %s%s\n" what (List.length words) c
      (if c = cost then "= cost" else Printf.sprintf "BAD, cost %d" cost)
      value);
  [%expect {|
    x := a &: b                            1 words    2 cycles = cost x 0034
    x := ~:a &: b (LUT)                    1 words    2 cycles = cost x 00cb
    f0 := f1 &: f2 (FOP)                   1 words    2 cycles = cost
    x := a &: 0x0f0f                       1 words    2 cycles = cost x 0204
    x := a +: b (32 bits)                  2 words    4 cycles = cost x 1239
    x := a -: b                            1 words    2 cycles = cost x 1135
    x := ~:(a +: b) (INV_A, INV_B)         1 words    2 cycles = cost x eccc
    f0 := a <: b (32 bits)                 2 words    3 cycles = cost
    f0 := ~:(a ==: b) (NEG)                1 words    2 cycles = cost
    x := ~:a                               1 words    1 cycles = cost x edcb
    x := a[7:0] @: b[7:0]                  2 words    3 cycles = cost x 34ff
    x := a[7:0] @: zero 8                  1 words    2 cycles = cost x 3400
    x := r9[7:0] @: r8[15:8]               2 words    3 cycles = cost x 01ab
    x := f1 @: a[14:0] (BSET)              2 words    3 cycles = cost x 9234
    x := select a 11 4                     1 words    2 cycles = cost x 0023
    f0 := select a 2 2 (BTST)              1 words    2 cycles = cost
    x := mux2 f1 a b                       1 words    2 cycles = cost x 1234
    x := mux r4 [a; b; r2]                 3 words    4 cycles = cost x 0005
    x := mux r4 [0x77; b; r2] (IMM SEL)    3 words    4 cycles = cost x 0005
    x := log_shift srl a r5                1 words    2 cycles = cost x 0246
    x := log_shift srl (b:a) r5            3 words    4 cycles = cost x e246
    x := a (a move)                        1 words    1 cycles = cost x 1234
    thr ch1 := a (a store)                 1 words    1 cycles = cost
    sl0 := b:a (SLH first)                 2 words    2 cycles = cost
    push ch1 a                             1 words    1 cycles = cost
    push ch1 (b:a) (2 entries)             2 words    2 cycles = cost
    pop ch0 ~into:x (a word)               1 words    1 cycles = cost x abcd
    pop ch0 ~into:(xh:x) (2 entries)       2 words    2 cycles = cost x abcd
    branch (a ==: b) [] []                 1 words    2 cycles = cost
    drive pin0 high                        1 words    1 cycles = cost
    goto (NOP + JMP)                       1 words    1 cycles = cost
    fail e                                 1 words    0 cycles = cost
    machine ~on (MID, MS on hold 7)        1 words    7 cycles = cost
    hold 7                                 1 words    7 cycles = cost
    hold (cycles_of r6)                    1 words    5 cycles = cost
    wait pin1 ~timeout:9 (times out)       1 words    9 cycles = cost
    wait ... ~elapsed:x (24 bits: a pair)  1 words    9 cycles = cost x 0009
    send 8 bits (bit time 2)               1 words   16 cycles = cost
    x := a +: b; hold (cycles_of x)        2 words 4917 cycles = cost x 1333
    |}]
;;

let%expect_test "condition unit: slot LUT, rises, stable (and its restart), has_thr; THR and SL stores" =
  let tb = create () in
  let si s = Isa.source_index p s in
  let sb = Isa.src_bits p in
  let slot e ins lut =
    write_entry tb ~e "slot" (List.foldi ins ~init:(lut lsl (4 * sb)) ~f:(fun j acc s -> acc lor (si s lsl (j * sb))))
  in
  let stable e input sl = write_entry tb ~e "stable" (si input lor (sl lsl sb)) in
  slot 0 [ Level 0; Level 1; False; False ] 0x8888 (* in0 & in1 *);
  stable 0 (Level 3) 4;
  stable 1 (Flag 4) 3;
  stable 2 (Slot 0) 2;
  write_entry tb ~e:3 "channel" (2 lsl Map.thr0_lo) (* THR[3] = 2 *);
  let wait c = timed ~t:1 ~c:(src c) (Cycles 0) in
  let at changes n =
    List.iter changes ~f:(fun (m, f) -> if m = n then f ());
    None
  in
  let show what prog changes =
    load tb prog;
    go tb ~each:(at changes);
    Stdio.printf "%-36s " what;
    print_trace tb
  in
  show "slot: pin0 at 2, pin1 at 5" [ wait (Slot 0); done_ ] [ (2, fun () -> tb.pins <- 1); (5, fun () -> tb.pins <- 3) ];
  tb.pins <- 0;
  show "rises: pin2 at 3" [ wait (Rises 2); done_ ] [ (3, fun () -> tb.pins <- 4) ];
  tb.pins <- 0;
  show "stable (pin3, SL 4): pin3 at 2" [ wait (Stable 0); done_ ] [ (2, fun () -> tb.pins <- 8) ];
  tb.pins <- 0;
  show "stable of a slot (SL 2): at 2, 5" [ wait (Stable 2); done_ ] [ (2, fun () -> tb.pins <- 1); (5, fun () -> tb.pins <- 3) ];
  tb.pins <- 0;
  tb.chan_words <- 1;
  show "has_thr (THR 2): 2 words at 4" [ wait (Has_thr 3); done_ ] [ (4, fun () -> tb.chan_words <- 2) ];
  let set_f4 = imm (Icmp { f = Some 4; a = Zero; imm = 0; kind = Eq; neg = false; chain = false }) in
  show "stable (f4, SL 3): f4 written at 0" [ set_f4; wait (Stable 1); done_ ] [];
  show "... and written again at 2: restart" [ set_f4; nop (); set_f4; wait (Stable 1); done_ ] [];
  (* stores: THR[3] := 3, SL[1] := 0x0001:0x0000 (65536), then SL[1] := 2 *)
  set tb (r 0) 3;
  set tb (r 1) 1;
  set tb (r 2) 2;
  tb.chan_words <- 2;
  show "THR[3] := 3: 3 words at 4" [ move (Thr 3) (r 0); nop (); wait (Has_thr 3); done_ ] [ (4, fun () -> tb.chan_words <- 3) ];
  show "SL[1] := 65536: times out (TO 6)" [ move Slh (r 1); move (Sl 1) Zero; set_f4; timed ~c:(src (Stable 1)) ~t:5 (Cycles 6); done_; fail 5 ] [];
  show "SL[1] := 2 (SLH back to 0)" [ move (Sl 1) (r 2); set_f4; nop (); wait (Stable 1); done_ ] [];
  [%expect {|
    slot: pin0 at 2, pin1 at 5           0T 0T 0T 0T 0T 0T 0T 1X
    rises: pin2 at 3                     0T 0T 0T 0T 0T 1X
    stable (pin3, SL 4): pin3 at 2       0T 0T 0T 0T 0T 0T 0T 1X
    stable of a slot (SL 2): at 2, 5     0T 0T 0T 0T 0T 0T 0T 0T 1X
    has_thr (THR 2): 2 words at 4        0T 0T 0T 0T 0T 0T 1X
    stable (f4, SL 3): f4 written at 0   0R 1T 1T 1T 1T 2X
    ... and written again at 2: restart  0R 1R 2R 3T 3T 3T 3T 4X
    THR[3] := 3: 3 words at 4            0R 1R 2T 2T 2T 2T 3X
    SL[1] := 65536: times out (TO 6)     0R 1R 2R 3T 3T 3T 3T 3T 3T 5X
    SL[1] := 2 (SLH back to 0)           0R 1R 2R 3T 3T 4X
    |}]
;;

let%expect_test "host: entry table, writes only while idle, status, stop while idle" =
  let tb = create () in
  Stdio.printf "status '%s'\n" (status tb);
  load tb ~at:4 [ mov (r 0) 0x1111; hold ~t:6 (Cycles 10); done_ ];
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
    else if n = 7
    then (
      Stdio.printf "while running: '%s'\n" (status tb);
      None)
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
    while running: 'busy'
    4R 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 6X
    r0 1111 'done'
    'done'
    4R 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 6X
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

(* ------------------------------------------------------------------ *)
(* Boundary cycles: E - 1, E, E + 1                                    *)
(* ------------------------------------------------------------------ *)

let%expect_test "boundary: a condition seen the cycle a wait starts (S = 2)" =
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
    pin0 seen from 2: 0R 1R 2T 2T 3X
    pin0 seen from 3: 0R 1R 2T 2T 2T 3X
    |}]
;;

let%expect_test "boundary: ~on vs the step's end vs timeout in one cycle (timeout at 3)" =
  let tb = create () in
  on_entry tb 0 (src (Level 0)) 5;
  set1 tb;
  (* cond (pin1) -> 1, timeout -> 3, ~on (pin0) -> 5 *)
  let prog = [ timed ~mid:1 ~ms:true ~c:(src (Level 1)) ~t:3 (Cycles 4); fail 1; done_; run ~nx:Fail ~t:3 Nop; done_; fail 5 ] in
  List.iter
    [ "nothing", []
    ; "cond at 3", [ 2, 2 ]
    ; "~on and cond at 3", [ 2, 3 ]
    ; "~on at 2 (E - 1)", [ 1, 1 ]
    ; "~on at 3 (E)", [ 2, 1 ]
    ; "~on at 4 (E + 1)", [ 3, 1 ]
    ]
    ~f:(fun (what, changes) ->
      tb.pins <- 0;
      load tb prog;
      go tb ~each:(fun n ->
        List.iter changes ~f:(fun (m, v) -> if m = n then tb.pins <- v);
        None);
      Stdio.printf "%-18s %-24s %s\n" what (String.concat ~sep:" " (List.rev tb.trace)) (status tb));
  [%expect {|
    nothing            0T 0T 0T 0T 3X           failed 3
    cond at 3          0T 0T 0T 0T 1X           failed 1
    ~on and cond at 3  0T 0T 0T 0T 5X           failed 5
    ~on at 2 (E - 1)   0T 0T 0T 5X              failed 5
    ~on at 3 (E)       0T 0T 0T 0T 5X           failed 5
    ~on at 4 (E + 1)   0T 0T 0T 0T 3R 5X        failed 5
    |}]
;;

let%expect_test "boundary: an underrun is tested at D - 1 (word 1's D = 16)" =
  let tb = create () in
  tb.ch_word <- [ 0x1111 ];
  let prog has_else =
    [ item ~st:Send ~t:4 (Stream { ch = 0; has_else; words = N 2; into = None }); done_; done_; done_; fail 4 ]
  in
  List.iter [ true, 14; true, 15; true, 16; false, 15 ] ~f:(fun (has_else, gap) ->
    tb.chan_has <- 1;
    load tb (prog has_else);
    go tb ~each:(fun n ->
      tb.chan_has <- (if n = gap then 0 else 1);
      None);
    Stdio.printf "%s, has 0 at %d: %d cycles, %s, chan0 %d; %s\n"
      (if has_else then "ELSE" else "no ELSE")
      gap (cycles tb) (status tb) (chan_status tb 0)
      (String.concat ~sep:", "
         (List.filter_map (List.rev tb.log) ~f:(fun s ->
            let s = String.strip s in
            Option.some_if (not (String.is_substring s ~substring:"item")) s)));
    write tb (addr "chan" 0) 3);
  [%expect {|
    ELSE, has 0 at 14: 32 cycles, done, chan0 0; 0 commit, 0 take, 16 take, 32 ended, 32 commit 2
    ELSE, has 0 at 15: 17 cycles, failed 4, chan0 0; 0 commit, 0 take, 16 event -> 4, 16 underrun, 16 rewind 1
    ELSE, has 0 at 16: 32 cycles, done, chan0 0; 0 commit, 0 take, 16 take, 32 ended, 32 commit 2
    no ELSE, has 0 at 15: 32 cycles, done, chan0 2; 0 commit, 0 take, 16 underrun, 16 0s, 32 ended, 32 commit 1
    |}]
;;

let%expect_test "boundary: a stream cut by ~on, then retried (rewind; word 1 taken at 16)" =
  let tb = create () in
  tb.ch_word <- [ 0x2222 ];
  tb.chan_has <- 1;
  on_entry tb 0 (src (Level 0)) 2;
  set1 tb;
  let stream = Isa.Stream { ch = 0; has_else = false; words = N 2; into = None } in
  let prog = [ item ~st:Send ~mid:1 ~ms:true stream; done_; item ~st:Send stream; done_ ] in
  List.iter [ 15; 16; 17 ] ~f:(fun cut ->
    tb.pins <- 0;
    load tb prog;
    go tb ~each:(fun n ->
      if n = cut - 1 then tb.pins <- 1;
      None);
    Stdio.printf "~on at %d: %d cycles, %s; %s\n" cut (cycles tb) (status tb)
      (String.concat ~sep:", "
         (List.filter_map (List.rev tb.log) ~f:(fun s ->
            let s = String.strip s in
            Option.some_if (not (String.is_substring s ~substring:"item")) s))));
  [%expect {|
    ~on at 15: 48 cycles, done; 0 commit, 0 take, 15 cut, 15 rewind 1, 16 commit, 16 take, 32 take, 48 ended, 48 commit 2
    ~on at 16: 49 cycles, done; 0 commit, 0 take, 16 cut, 16 rewind 1, 17 commit, 17 take, 33 take, 49 ended, 49 commit 2
    ~on at 17: 50 cycles, done; 0 commit, 0 take, 16 take, 17 cut, 17 rewind 2, 18 commit, 18 take, 34 take, 50 ended, 50 commit 2
    |}]
;;

let%expect_test "boundary: a stalled word's armed set (it acts at 10)" =
  let tb = create () in
  on_entry tb 0 (src (Level 0)) 6;
  on_entry tb 1 (src (Level 1)) 7;
  set_entry tb 1 ~arm:0b01 ~own:0b11;
  set_entry tb 2 ~arm:0b10 ~own:0b11;
  (* the START's transfer ends at r = 9; the hold (set 2) waits in S1 *)
  let prog = [ item ~st:Send ~mid:1 ~ms:true (Skip (N 10)); hold ~t:3 ~mid:2 (Cycles 5); done_; done_; done_; done_; fail 6; fail 7 ] in
  List.iter
    [ "pin1 at 8 (seen, acts 9)", 2, 8
    ; "pin1 at 9", 2, 9
    ; "pin1 at 10", 2, 10
    ; "pin0 at 8 (set 1 acts 9)", 1, 8
    ; "pin0 at 9 (set 2 at 10)", 1, 9
    ]
    ~f:(fun (what, v, at) ->
      tb.pins <- 0;
      load tb prog;
      go tb ~each:(fun n ->
        if n = at then tb.pins <- v;
        None);
      Stdio.printf "%-26s %s; %s\n" what (String.concat ~sep:" " (List.rev tb.trace)) (status tb));
  [%expect {|
    pin1 at 8 (seen, acts 9)   0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 7X; failed 7
    pin1 at 9                  0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 7X; failed 7
    pin1 at 10                 0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 1T 7X; failed 7
    pin0 at 8 (set 1 acts 9)   0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 6X; failed 6
    pin0 at 9 (set 2 at 10)    0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 1T 1T 1T 1T 3X; done
    |}]
;;

let%expect_test "CP follows writes to its RF word: host bytes, the W port, a pair, a tag" =
  let tb = create () in
  write_entry tb ~e:0 "copy" (1 lor (5 lsl 1));
  write_entry tb ~e:1 "copy" (1 lor (6 lsl 1));
  write_entry tb ~e:2 "copy" (7 lsl 1) (* EN = 0 *);
  let cps () =
    String.concat ~sep:" "
      (List.map (Cyclesim.outputs tb.sim).core.bit.cp ~f:(fun c -> Printf.sprintf "%04x" (bi c)))
  in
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
    host:          aaaa 5500 0000 0000
    W port, pair:  0000 1234 0000 0000 (r5:r4 0000:0004)
    r5, r6 tagged: 0000 0000 0000 0000
    |}]
;;

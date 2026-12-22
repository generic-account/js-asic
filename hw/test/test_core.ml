(* The control core (hw/src/core.ml) at Isa.default, run on programs built
   from Isa words. The bit unit is a behavioural stand-in (below), the
   from_host channel is one word given by the test, the to_host channel
   records its pushes.

   Traces: one entry per cycle from the start, "pc" and the cycle's kind:
   R run, T timed step (s: stalled), X the end. *)
open! Base
open Hardcaml
module Isa = Js_asic.Isa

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
      ; ch_word : 'a [@bits 128]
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
      ; live : 'a
      ; acting : 'a
      ; run : 'a
      ; timed : 'a
      ; cut : 'a
      ; commit : 'a
      ; ec : 'a [@bits p.elapsed_bits]
      }
    [@@deriving hardcaml]
  end

  let create (i : _ I.t) =
    let open Signal in
    let entry = wire 16 in
    let o, (m : K.monitor) =
      K.create_with_monitor
        Js_asic.Prog_store.model
        { K.I.clock = i.clock
        ; clear = i.clear
        ; bus = i.bus
        ; pin_level = i.pin_level
        ; chan_entry = entry
        ; chan_has = i.chan_has
        ; chan_words = i.chan_words
        ; bit = i.bit
        }
    in
    entry <== mux o.chan_j (split_lsb ~part_width:16 i.ch_word);
    { O.core = o
    ; pc = m.pc
    ; running = m.running
    ; x = m.x
    ; live = m.live
    ; acting = m.acting
    ; run = m.run
    ; timed = m.timed
    ; cut = m.cut
    ; commit = m.commit
    ; ec = m.ec
    }
  ;;
end

module Sim = Cyclesim.With_interface (W.I) (W.O)

(* ------------------------------------------------------------------ *)
(* Bit unit stand-in                                                   *)
(* ------------------------------------------------------------------ *)

(* An item takes [d] cycles from becoming current to its last read r
   (bits x [bit_time]); a received DATA writes [rx] into its register at
   r. The first item of a fresh transfer is current as it is pushed; the
   next becomes current at r of the one before. The transfer ends at r of
   the last item while the core says [finish]. Lines are held from a
   fresh START until [release_delay] cycles after the end. *)
type item =
  { d : int
  ; hs : bool
  ; wr : (int * int) option
  }

type tb =
  { sim : Sim.t
  ; mutable cycle : int
  ; mutable pins : int
  ; mutable ch_word : int list (* entries, J = 0 first *)
  ; mutable chan_has : int
  ; mutable chan_words : int (* whole words, every channel *)
  ; mutable tags : (int * (int * int)) list (* cycle, (first register, count) *)
  ; mutable crcv : (int * int) list (* cycle, CRC register copy *)
  ; mutable queue : item list
  ; mutable head_end : int
  ; mutable receiving : bool
  ; mutable active : bool
  ; mutable grid : bool
  ; mutable release_at : int
  ; mutable release_delay : int
  ; mutable events : (int * int) list (* cycle, vector *)
  ; mutable bit_time : int
  ; mutable rx : int
  ; mutable trace : string list (* newest first *)
  ; mutable log : string list (* newest first *)
  ; mutable show_pins : bool (* pins 3 and 2 in the trace: 0, 1, z *)
  ; mutable x0 : int
  ; mutable xend : int
  }

let b2 = Bits.to_bool
let bi x = Bits.to_int !x

let nop_word =
  { Isa.head = { nx = Seq; t = 0; am = 0; ai = false }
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
    ; chan_words = 0
    ; tags = []
    ; crcv = []
    ; queue = []
    ; head_end = 0
    ; receiving = false
    ; active = false
    ; grid = false
    ; release_at = 0
    ; release_delay = 0
    ; events = []
    ; bit_time = 1
    ; rx = 0xa5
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
    | _ -> 1
  in
  Int.max 1 (bits * tb.bit_time)
;;

(* One cycle; [bus] is a write (addr, data) or a read address. *)
let step ?write ?read tb =
  let i = Cyclesim.inputs tb.sim in
  let now = Cyclesim.outputs tb.sim in
  let word =
    try Isa.decode p (Bits.to_int64 !(now.core.bit.word)) with
    | _ -> nop_word
  in
  let completes = (not (List.is_empty tb.queue)) && tb.head_end = tb.cycle in
  let head = List.hd tb.queue in
  let bu = i.bit in
  let set r v = r := Bits.of_int ~width:(Bits.width !r) v in
  let setb r v = r := Bits.of_bool v in
  setb bu.room (List.length tb.queue < p.queue);
  setb bu.continues
    (tb.grid && match word.body with Item { st = Some _; _ } -> true | _ -> false);
  setb bu.released (not tb.active && tb.cycle >= tb.release_at);
  setb bu.hs_done (completes && (Option.value_exn head).hs);
  setb bu.ended (completes && List.length tb.queue = 1 && b2 !(now.core.bit.finish));
  let ev = List.Assoc.find tb.events ~equal:Int.equal tb.cycle in
  setb bu.event (Option.is_some ev);
  set bu.vector (Option.value ev ~default:0);
  let wr = if completes then Option.bind head ~f:(fun h -> h.wr) else None in
  setb bu.rf_we (Option.is_some wr);
  set bu.rf_waddr (Option.value_map wr ~default:0 ~f:fst);
  set bu.rf_wdata (Option.value_map wr ~default:0 ~f:snd);
  set i.pin_level tb.pins;
  i.ch_word
  := Bits.concat_lsb
       (List.init 8 ~f:(fun j ->
          Bits.of_int ~width:16 (Option.value (List.nth tb.ch_word j) ~default:0)));
  set i.chan_has tb.chan_has;
  List.iter i.chan_words ~f:(fun w -> set w tb.chan_words);
  let tag = List.Assoc.find tb.tags ~equal:Int.equal tb.cycle in
  setb bu.tag (Option.is_some tag);
  set bu.tag_lo (Option.value_map tag ~default:0 ~f:fst);
  set bu.tag_n (Option.value_map tag ~default:0 ~f:snd);
  let crcv = List.Assoc.find tb.crcv ~equal:Int.equal tb.cycle in
  setb bu.crcv_we (Option.is_some crcv);
  set bu.crcv (Option.value crcv ~default:0);
  let bus = i.bus in
  setb bus.write (Option.is_some write);
  setb bus.read false;
  (match write, read with
   | Some (a, d), _ ->
     set bus.addr a;
     set bus.wdata d
   | None, Some a -> set bus.addr a
   | None, None -> ());
  Cyclesim.cycle tb.sim;
  let o = Cyclesim.outputs ~clock_edge:Before tb.sim in
  let c = o.core in
  (* trace and log *)
  if b2 !(o.running)
  then (
    let kind =
      if b2 !(o.x) then "X" else if b2 !(o.run) then "R" else if b2 !(o.acting) then "T" else "s"
    in
    let pins =
      if tb.show_pins
      then (
        let v = bi c.pin_value and e = bi c.pin_enable in
        let one n = if (e lsr n) land 1 = 0 then "z" else Int.to_string ((v lsr n) land 1) in
        Printf.sprintf "(%s%s)" (one 3) (one 2))
      else ""
    in
    tb.trace <- Printf.sprintf "%d%s%s" (bi o.pc) kind pins :: tb.trace;
    if b2 !(o.x) then tb.xend <- tb.cycle);
  let log fmt = Printf.ksprintf (fun s -> tb.log <- Printf.sprintf "%3d %s" (tb.cycle - tb.x0) s :: tb.log) fmt in
  if b2 !(c.chan_push)
  then log "push ch%d[%d] %04x%s" (bi c.chan_ch) (bi c.chan_j) (bi c.chan_push_data) (if b2 !(c.chan_push_last) then " last" else "");
  if b2 !(c.chan_overflow) then log "overflow ch%d" (bi c.chan_ch);
  if b2 !(c.chan_remove) then log "remove ch%d" (bi c.chan_ch);
  if b2 !(o.commit) then log "commit";
  if b2 !(c.bit.cut) then log "cut";
  if b2 !(c.bit.push) then log "item %s" (Isa.show word);
  if completes then log "item done%s" (if tb.receiving then " (rx)" else "");
  if b2 !(bu.ended) then log "ended";
  if Option.is_some ev then log "event";
  (* the stand-in's state *)
  if completes
  then (
    tb.queue <- List.tl_exn tb.queue;
    match tb.queue with
    | h :: _ -> tb.head_end <- tb.cycle + h.d
    | [] -> ());
  if b2 !(bu.ended)
  then (
    tb.active <- false;
    tb.grid <- true;
    tb.release_at <- tb.cycle + 1 + tb.release_delay);
  if b2 !(c.bit.cut) || b2 !(c.bit.stop) || Option.is_some ev
  then (
    tb.queue <- [];
    tb.grid <- false;
    if tb.active then tb.release_at <- tb.cycle + 1 + tb.release_delay;
    tb.active <- false);
  (match word.body with
   | Timed _ when b2 !(o.acting) -> tb.grid <- false
   | _ -> ());
  if b2 !(c.bit.push)
  then (
    match word.body with
    | Item it ->
      if Option.is_some it.st && not (b2 !(bu.continues))
      then (
        tb.active <- true;
        tb.receiving <- Poly.equal it.st (Some Receive));
      if Option.is_some it.st then tb.active <- true;
      let wr =
        match it.payload with
        | Data { src = Reg r; _ } when tb.receiving -> Some (Isa.reg_index p r, tb.rx)
        | _ -> None
      in
      let d = duration tb it in
      if List.is_empty tb.queue then tb.head_end <- tb.cycle + d - 1;
      tb.queue <- tb.queue @ [ { d; hs = it.hs; wr } ]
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

let read16 tb a = read tb a lor (read tb (a + 1) lsl 8)
let write16 tb a v = write tb a (v land 0xff); write tb (a + 1) (v lsr 8)
let reg_addr r = 0x80 + (2 * Isa.reg_index p r)
let get tb r = read16 tb (reg_addr r)
let set tb r v = write16 tb (reg_addr r) v
let flag tb f = (read tb (0x100 + (f / 8)) lsr (f % 8)) land 1

let set_flag tb f v =
  let b = read tb (0x100 + (f / 8)) in
  write tb (0x100 + (f / 8)) (if v then b lor (1 lsl (f % 8)) else b land lnot (1 lsl (f % 8)))
;;

let load tb ?(at = 0) words =
  write16 tb 0x02 at;
  List.iter words ~f:(fun w ->
    let x = Isa.encode p w in
    for b = 0 to 7 do
      write tb (0x04 + b) (Int64.to_int_exn (Int64.( land ) (Int64.shift_right_logical x (8 * b)) 0xffL))
    done)
;;

let status tb =
  let s = read tb 0 in
  String.concat
    ~sep:" "
    (List.filter_opt
       [ Option.some_if (s land 1 <> 0) "busy"
       ; Option.some_if (s land 2 <> 0) "done"
       ; Option.some_if (s land 4 <> 0) (Printf.sprintf "failed %d" (read tb 1))
       ; Option.some_if (s land 8 <> 0) "stopped"
       ])
;;

(* Start transaction [k] (entry[k] := [entry]) and run until the end, at
   most [max] cycles; [each] is called before every cycle with the cycle
   number from X0 and may return a bus write. *)
let go ?(k = 0) ?(entry = 0) ?(max = 200) ?(each = fun _ -> None) tb =
  write16 tb (0x10 + (2 * k)) entry;
  tb.trace <- [];
  tb.log <- [];
  tb.x0 <- tb.cycle + 1;
  write tb 0 k;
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

let hd ?(nx = Isa.Seq) ?(t = 0) ?(am = 0) ?(ai = false) () = { Isa.nx; t; am; ai }
let src s = { Isa.inv = false; src = s }
let ff = src False

let run ?nx ?t ?am ?ai ?(c = ff) ?(dl = 0) ?(inf = false) op =
  { Isa.head = hd ?nx ?t ?am ?ai (); body = Run { c; dl; inf; op } }
;;

let imm ?nx ?t ?am ?ai ?(dl = 0) ?(inf = false) op =
  { Isa.head = hd ?nx ?t ?am ?ai (); body = Imm { dl; inf; op } }
;;

let timed ?nx ?t ?am ?ai ?(c = ff) ?elapsed ?(cont = false) len =
  { Isa.head = hd ?nx ?t ?am ?ai (); body = Timed { c; len; elapsed; cont } }
;;

(* A hold always times out: NX = JMP to [t], the word after it. *)
let hold ?am ?ai ~t len = timed ~nx:Jmp ~t ?am ?ai len

let item ?nx ?t ?am ?ai ?(rc = 0) ?(rx = false) ?(hs = false) ?st payload =
  { Isa.head = hd ?nx ?t ?am ?ai (); body = Item { rc; rx; hs; st; payload } }
;;

let nop ?nx ?t ?am ?ai ?dl () = run ?nx ?t ?am ?ai ?dl Nop
let done_ = run ~nx:Done Nop
let r n = Isa.R n
let mov ?dl d v = imm ?dl (Ilogic { d; a = Zero; imm = v; w = 16; lut = 0b1010 })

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
    ; run ~nx:Br ~t:8 ~c:(src (Flag 0)) ~dl:1 (Cmp { f = 0; a = Zero; b = Zero; kind = Eq; chain = false })
      (* 6 BR taken *)
    ; nop ()
    ; run ~nx:Br ~t:3 ~c:(src (Flag 1)) ~dl:1 (Cmp { f = 1; a = Zero; b = Zero; kind = Ne; chain = false })
      (* 8 BR not taken *)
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
    0R 0R 1R 1R 1R 2X
    failed 42, 5 cycles
    |}]
;;

(* Cycles per word, in order: "pc:n". *)
let per_word tb =
  let rec go acc = function
    | [] -> List.rev acc
    | x :: rest ->
      let pc = String.rstrip ~drop:Char.is_alpha x in
      (match acc with
       | (q, n) :: acc' when String.equal q pc -> go ((q, n + 1) :: acc') rest
       | _ -> go ((pc, 1) :: acc) rest)
  in
  List.filter (go [] (List.rev tb.trace)) ~f:(fun (q, _) ->
    not (String.is_suffix (List.hd_exn tb.trace) ~suffix:"X" && String.equal q (String.rstrip ~drop:Char.is_alpha (List.hd_exn tb.trace))))
  |> List.map ~f:(fun (q, n) -> Printf.sprintf "%s:%d" q n)
  |> String.concat ~sep:" "
;;

let check what got want =
  Stdio.printf "%-28s %04x %s\n" what got (if got = want then "ok" else Printf.sprintf "BAD, want %04x" want)
;;

let%expect_test "every ALU op: results and cycles (1 + DL)" =
  let tb = create () in
  List.iter [ 0, 0x1234; 1, 0x00ff; 2, 0xf00f; 3, 0x8001; 4, 0x0005; 5, 0x1000; 6, 4; 7, 0x14 ] ~f:(fun (n, v) ->
    set tb (r n) v);
  let add ?(dl = 0) ?(cin = Isa.C0) ?(inv_b = false) ?(w = 16) d a b =
    run ~dl (Add { d; a; b; w; cin; inv_a = false; inv_b })
  in
  let logic ?(w = 16) d a b lut = run (Logic { d; a; b; w; lut }) in
  let cmp ?(dl = 0) ?(chain = false) f a b kind = run ~dl (Cmp { f; a; b; kind; chain }) in
  let fshp ?(left = false) ?(byb = false) d a b = run (Fshp { d; a; b; w = 16; left; byb }) in
  load
    tb
    [ add ~dl:1 (r 10) (r 0) (r 1) (* 0 *)
    ; add (r 11) (r 0) (r 1) ~cin:C1 ~inv_b:true
    ; imm ~dl:2 (Iadd { d = r 12; a = r 2; imm = 0x1001; w = 16; cin = C0; inv_a = false; inv_b = false })
    ; add (r 13) Zero Zero ~cin:Cy
    ; imm (Iadd { d = r 14; a = r 0; imm = 0xff; w = 8; cin = C0; inv_a = false; inv_b = false })
    ; logic (r 15) (r 0) (r 1) 0b1000 (* 5: and *)
    ; logic (r 16) (r 0) (r 2) 0b0110 (* xor *)
    ; imm (Ilogic { d = r 17; a = Zero; imm = 0xbeef; w = 16; lut = 0b1010 }) (* load *)
    ; logic ~w:12 (r 18) (r 0) Zero 0b0011 (* not a, 12 bits *)
    ; cmp ~dl:2 0 (r 0) (r 0) Eq
    ; cmp 1 (r 0) (r 1) Ne (* 10 *)
    ; cmp 2 (r 1) (r 0) Lt
    ; cmp 3 (r 1) (r 0) Ge
    ; cmp 4 (r 0) (r 1) Gt
    ; cmp 5 (r 0) (r 1) Le
    ; imm (Icmp { f = 6; a = r 3; imm = 0x8002; kind = Lt; chain = false }) (* 15 *)
    ; cmp 7 (r 0) (r 2) Lt
    ; cmp ~chain:true 7 (r 1) (r 3) Lt (* (00ff:1234) < (8001:f00f) *)
    ; cmp 8 (r 0) (r 5) Lt
    ; cmp ~chain:true 8 (r 4) (r 4) Lt (* (0005:1234) < (0005:1000) *)
    ; cmp 9 (r 4) (r 4) Eq (* 20 *)
    ; cmp ~chain:true 9 (r 0) (r 0) Eq
    ; run (Fsh { d = r 19; a = r 0; b = r 1; w = 16; k = 4; accum = false })
    ; run (Fsh { d = r 20; a = Zero; b = r 0; w = 16; k = 8; accum = false })
    ; run (Fsh { d = r 20; a = r 1; b = Zero; w = 8; k = 0; accum = true })
    ; run (Sel { d = Zero; a = r 6; b = Zero }) (* 25: PR = 4 *)
    ; fshp (r 21) (r 0) (r 1)
    ; fshp ~left:true (r 22) (r 1) (r 0)
    ; run (Sel { d = Zero; a = r 7; b = Zero }) (* PR = 0x14: q = 1, s = 4 *)
    ; fshp (r 23) (r 0) (r 1)
    ; fshp ~left:true (r 24) (r 1) (r 0) (* 30 *)
    ; fshp ~byb:true (r 25) (r 0) (r 6)
    ; fshp ~byb:true ~left:true (r 26) (r 0) (r 6)
    ; run (Mux { d = r 27; a = r 0; b = r 1; sel = By (Flag 0) })
    ; run (Mux { d = r 28; a = r 0; b = r 1; sel = Pr_ge 3 })
    ; run (Mux { d = r 29; a = r 0; b = r 1; sel = Pr_ge 21 }) (* 35 *)
    ; imm (Imux { d = r 30; a = r 0; imm = 0x5555; sel = By (Flag 3) })
    ; imm (Imux { d = r 31; a = r 0; imm = 0x5555; sel = By (Flag 0) })
    ; run (Bset { d = r 32; a = r 0; k = 15; c = src True })
    ; run (Bset { d = r 33; a = r 0; k = 4; c = { inv = true; src = True } })
    ; run (Btst { f = 10; a = r 0; k = 2 }) (* 40 *)
    ; run (Btst { f = 11; a = r 0; k = 0 })
    ; run (Sel { d = r 34; a = r 6; b = r 1 })
    ; imm (Isel { d = r 35; a = r 0; imm = 0x7777 })
    ; run ~c:(src (Flag 10)) (Fop { f = 12; x = Flag 0; y = Flag 3; lut = 0x40 })
    ; run ~c:(src (Flag 10)) (Fop { f = 13; x = Flag 0; y = Flag 3; lut = 0xbf }) (* 45 *)
    ; run (Thr { a = r 1; ch = 2 })
    ; run (Sld { a = r 0; b = r 1; i = 3 })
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
    ; "mux pr >= 21", 29, 0x00ff
    ; "imm mux by f3", 30, 0x1234
    ; "imm mux by f0", 31, 0x5555
    ; "bset 15 := true", 32, 0x9234
    ; "bset 4 := ~true", 33, 0x1224
    ; "sel d := b", 34, 0x00ff
    ; "imm sel d := imm", 35, 0x7777
    ]
    ~f:(fun (what, n, want) -> check (Printf.sprintf "%s (r%d)" what n) (get tb (r n)) want);
  check "imm sel pr := a" (get tb Pr) 0x1234;
  check "thr ch2" (read16 tb 0x154) 0x00ff;
  check "sld stable3 lo" (read16 tb 0x12c) 0x1234;
  check "sld stable3 hi" (read16 tb 0x12e) 0x00ff;
  Stdio.printf "flags f0..f13: %s (want 11101011011010)\n"
    (String.concat (List.init 14 ~f:(fun f -> Int.to_string (flag tb f))));
  [%expect {|
    0:2 1:1 2:3 3:1 4:1 5:1 6:1 7:1 8:1 9:3 10:1 11:1 12:1 13:1 14:1 15:1 16:1 17:1 18:1 19:1 20:1 21:1 22:1 23:1 24:1 25:1 26:1 27:1 28:1 29:1 30:1 31:1 32:1 33:1 34:1 35:1 36:1 37:1 38:1 39:1 40:1 41:1 42:1 43:1 44:1 45:1 46:1 47:1 48:4; done, 57 cycles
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
    mux pr >= 21 (r29)           00ff ok
    imm mux by f3 (r30)          1234 ok
    imm mux by f0 (r31)          5555 ok
    bset 15 := true (r32)        9234 ok
    bset 4 := ~true (r33)        1224 ok
    sel d := b (r34)             00ff ok
    imm sel d := imm (r35)       7777 ok
    imm sel pr := a              1234 ok
    thr ch2                      00ff ok
    sld stable3 lo               1234 ok
    sld stable3 hi               00ff ok
    flags f0..f13: 11101011011010 (want 11101011011010)
    |}]
;;

let%expect_test "branch: BR samples C in the word's last cycle" =
  let tb = create () in
  let eq f = Isa.Cmp { f; a = Zero; b = Zero; kind = Eq; chain = false } in
  load
    tb
    [ run ~nx:Br ~t:5 ~c:(src (Flag 1)) (eq 1) (* DL 0: sees f1 before the write: not taken *)
    ; run ~nx:Br ~t:5 ~c:(src (Flag 2)) ~dl:1 (eq 2) (* DL 1: taken *)
    ; done_
    ; done_
    ; done_
    ; run ~nx:Br ~t:2 ~c:{ inv = true; src = Flag 2 } Nop (* 5: ~f2: not taken *)
    ; run ~nx:Fail ~t:7 Nop
    ];
  go tb;
  print_trace tb;
  Stdio.printf "%s\n" (status tb);
  [%expect {|
    0R 1R 1R 5R 6X
    failed 7
    |}]
;;

let%expect_test "hold and wait (timeout, ~elapsed)" =
  let tb = create () in
  (* hold 5; hold from registers: max (r0, floor, 1) *)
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
  (* wait pin0 high, ~elapsed into r5: EC counts from the hold's end *)
  let wait ?nx ?t ?elapsed c n = timed ?nx ?t ?elapsed ~c (Cycles n) in
  load
    tb
    [ hold ~t:1 (Cycles 3)
    ; nop ()
    ; nop ()
    ; wait ~t:9 ~elapsed:(r 5, 16) (src (Level 0)) 20 (* 3 *)
    ; wait ~t:6 ~elapsed:(r 6, 2) (src (Level 1)) 4 (* 4: times out to 6 *)
    ; done_
    ; wait ~nx:Jmp ~t:8 ~elapsed:(Elv 0, 17) (src (Level 0)) 0 (* 6: no timeout; pin0 is high *)
    ; done_
    ; done_ (* 8 *)
    ; run ~nx:Fail ~t:9 Nop
    ];
  go tb ~each:(fun n ->
    if n = 8 then tb.pins <- 1;
    None);
  print_trace tb;
  Stdio.printf "r5 %d (cycles since the hold ended), r6 %d (min (EC, 3)), elv %d; %s\n"
    (get tb (r 5)) (get tb (r 6)) (get tb (Elv 0)) (status tb);
  [%expect {|
    0:5 1:3 2:4 3:1 4:3: 16 cycles (5 + 3 + 4 + 1 + 3)
    0T 0T 0T 1R 2R 3T 3T 3T 3T 4T 4T 4T 4T 6T 8X
    r5 6 (cycles since the hold ended), r6 3 (min (EC, 3)), elv 1; done
    |}]
;;

(* ~on entry e: condition and target. *)
let on_entry tb e c target =
  write tb (0x20 + (4 * e)) (Isa.cond_value p c);
  write16 tb (0x22 + (4 * e)) target
;;

let%expect_test "~on cuts a timed step at once, a run at the step's end" =
  let tb = create () in
  on_entry tb 0 (src (Level 1)) 7;
  load tb [ hold ~t:1 ~am:1 (Cycles 30); done_; nop (); nop (); nop (); nop (); nop (); mov (r 9) 0x77; done_ ];
  tb.pins <- 0;
  go tb ~each:(fun n ->
    if n = 5 then tb.pins <- 2;
    None);
  print_trace tb;
  print_log tb;
  (* in a run: pending from cycle 1 until the last cycle of word 2 (NX = NEXT) *)
  tb.pins <- 0;
  load
    tb
    ([ nop ~am:1 ()
     ; nop ~am:1 ~dl:2 ()
     ; nop ~am:1 ~nx:Next ~dl:1 ()
     ; hold ~t:4 ~am:1 (Cycles 20)
     ; done_
     ; nop ()
     ; nop ()
     ]
     @ [ mov (r 9) 0x77; done_ ]);
  go tb ~each:(fun n ->
    if n = 1 then tb.pins <- 2;
    None);
  print_trace tb;
  (* already true as the machine starts: fires at once; AI keeps the AM of the caller *)
  tb.pins <- 0;
  load tb [ nop ~nx:Call ~t:4 ~am:1 (); done_; done_; done_; timed ~ai:true ~nx:Ret (Cycles 9); done_; done_; done_ ];
  go tb ~each:(fun n ->
    if n = 3 then tb.pins <- 2;
    None);
  print_trace tb;
  tb.pins <- 2;
  load tb [ hold ~t:1 ~am:1 (Cycles 9); done_ ];
  go tb;
  print_trace tb;
  [%expect {|
    0T 0T 0T 0T 0T 0T 7R 8X
      5 cut
    0R 1R 1R 1R 2R 2R 7R 8X
    0R 4T 4T 4T 7X
    0T 7X
    |}]
;;

let%expect_test "host stop beats ~on; a stop in a run waits for the step's end" =
  let tb = create () in
  on_entry tb 0 (src (Level 1)) 3;
  tb.pins <- 0;
  load tb [ hold ~t:1 ~am:1 (Cycles 30); done_; done_; done_ ];
  go tb ~each:(fun n ->
    if n = 5
    then (
      tb.pins <- 2;
      Some (1, 0))
    else None);
  print_trace tb;
  Stdio.printf "%s\n" (status tb);
  tb.pins <- 0;
  load tb [ nop (); nop ~dl:2 (); nop ~nx:Jmp ~t:0 () ];
  go tb ~each:(fun n -> if n = 1 then Some (1, 0) else None);
  print_trace tb;
  Stdio.printf "%s\n" (status tb);
  [%expect {|
    0T 0T 0T 0T 0T 0T 0X
    stopped
    0R 1R 1R 1R 2R 2X
    stopped
    |}]
;;

let%expect_test "pending drives commit at the next timed step (after S2)" =
  let tb = create () in
  tb.show_pins <- true;
  let drv pin level = run (Drv { pin; level }) in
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
  [%expect {|
    0R(zz) 1R(zz) 2R(zz) 3T(01) 3T(01) 4R(01) 5R(01) 5R(01) 6T(0z) 7X(zz)
      3 commit
      8 commit
    0T(zz) 1s(zz) 1s(zz) 1s(zz) 1s(zz) 1s(zz) 1R(zz) 2s(zz) 2s(zz) 2T(z0) 2T(z0) 3X(zz)
      0 item ITEM skip 3 | rc 0 send | seq t 0 am 0
      5 item done
      5 ended
      9 commit
    |}]
;;

let%expect_test "POP: no wait when a word is there; a POP that waits" =
  let tb = create () in
  let pop ?(wait = false) ?(last = false) ?(k = 0) ?(w = 16) d j = run (Pop { d; ch = 0; j; last; wait; k; w }) in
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
    0s 0s 0s 0s 0R 1R 2X
      5 remove ch0
    r2 abcd f5 1
    |}]
;;

let%expect_test "PUSH: entries, a flag, imm; no room at J = 0 drops the word" =
  let tb = create () in
  set tb (r 0) 0x1234;
  set_flag tb 3 true;
  let push ?(last = false) a j = run (Push { a; ch = 1; j; last }) in
  let ipush ?(last = false) imm j = Isa.Ipush { imm; ch = 1; j; last } in
  let prog = [ push (Reg (r 0)) 0; push ~last:true (Flg 3) 1; imm (ipush ~last:true 0xbeef 0); done_ ] in
  tb.chan_has <- 2;
  load tb prog;
  go tb;
  print_log tb;
  tb.chan_has <- 0;
  go tb;
  print_log tb;
  [%expect {|
    0 push ch1[0] 1234
    1 push ch1[1] 0001 last
    2 push ch1[0] beef last
    0 overflow ch1
    2 overflow ch1
    |}]
;;

let%expect_test "a transfer: items, S3, HS and frame work, an event" =
  let tb = create () in
  tb.bit_time <- 2;
  tb.rx <- 0x5a;
  (* receive: 8 bits into r3 with HS, frame work on it (INF), 4 bits more *)
  load
    tb
    [ item ~st:Receive ~hs:true (Data { src = Reg (r 3); len = 8; count = All; into = None })
    ; imm ~inf:true (Iadd { d = r 4; a = r 3; imm = 1; w = 16; cin = C0; inv_a = false; inv_b = false })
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
  go tb ~each:(fun n ->
    if n = 3 then tb.events <- [ tb.cycle, 4 ];
    None);
  tb.events <- [];
  print_trace tb;
  print_log tb;
  Stdio.printf "r5 %04x r6 %04x\n" (get tb (r 5)) (get tb (r 6));
  [%expect {|
    0T 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1s 1T 2T 3T 4s 4s 4T 5s 5s 5s 5s 5s 5s 5s 5R 6X
      0 item ITEM data r3 /8 | rc 0 hs receive | seq t 0 am 0
     15 item done (rx)
     17 item ITEM skip 2 | rc 0 | seq t 0 am 0
     18 item ITEM skip 2 | rc 0 | seq t 0 am 0
     20 item done (rx)
     21 item ITEM skip 2 | rc 0 | seq t 0 am 0
     24 item done (rx)
     28 item done (rx)
     28 ended
    r3 005a r4 005b r5 0055
    0T 1s 1s 1s 4R 5X
      0 item ITEM skip 20 | rc 0 send | seq t 0 am 0
      3 event
    r5 0055 r6 0044
    |}]
;;

(* isa.ml section 8: for each IR construct, words whose cycles are the
   DSL's cost (ops: 1 per operator per 16-bit word, a concat 1 per piece,
   a mux n-1 per word + 1, ~: 0; a step: its stores + its ops; timed
   steps: their time). Each program ends with a pure DONE (no cycle). *)
let%expect_test "IR constructs: cycles = the cost tables" =
  let tb = create () in
  List.iter [ 0, 0x1234; 1, 0x00ff; 2, 0x0005; 3, 0; 4, 2; 5, 3; 6, 5 ] ~f:(fun (n, v) -> set tb (r n) v);
  set_flag tb 1 true;
  set_flag tb 2 true;
  tb.ch_word <- [ 0xabcd ];
  tb.chan_has <- 0b11;
  tb.bit_time <- 2;
  let x = r 10 and xh = r 11 in
  let a = r 0 and b = r 1 in
  let logic ?(dl = 0) ?(w = 16) d a b lut = run ~dl (Logic { d; a; b; w; lut }) in
  let add ?(dl = 0) ?(cin = Isa.C0) ?(inv_b = false) d a b = run ~dl (Add { d; a; b; w = 16; cin; inv_a = false; inv_b }) in
  let cmp ?(dl = 0) ?(nx = Isa.Seq) ?(t = 0) ?(c = ff) ?(chain = false) f a b kind =
    run ~nx ~t ~c ~dl (Cmp { f; a; b; kind; chain })
  in
  let fsh ?(dl = 0) ?(accum = false) ?(w = 16) d a b k = run ~dl (Fsh { d; a; b; w; k; accum }) in
  let cases =
    [ "x := a &: b", 1 + 1, [ logic ~dl:1 x a b 0b1000 ]
    ; "f0 := f1 &: f2 (FOP)", 1 + 1, [ run ~dl:1 (Fop { f = 0; x = Flag 1; y = Flag 2; lut = 0x88 }) ]
    ; "x := a &: 0x0f0f", 1 + 1, [ imm ~dl:1 (Ilogic { d = x; a; imm = 0x0f0f; w = 16; lut = 0b1000 }) ]
    ; "x := a +: b (32 bits)", 2 + 2, [ add ~dl:1 x a (r 2); add ~dl:1 ~cin:Cy xh b (r 3) ]
    ; "x := a -: b", 1 + 1, [ add ~dl:1 ~cin:C1 ~inv_b:true x a b ]
    ; "f0 := a <: b (32 bits)", 2 + 1, [ cmp 0 a (r 2) Lt; cmp ~dl:1 ~chain:true 0 b (r 3) Lt ]
    ; "f0 := ~:(a ==: b)", 1 + 1, [ cmp ~dl:1 0 a b Ne ]
    ; "x := ~:a", 0 + 1, [ logic x a Zero 0b0011 ]
    ; "x := a[7:0] @: b[7:0]", 2 + 1, [ fsh ~w:8 x b Zero 0; fsh ~dl:1 ~accum:true x Zero a 8 ]
    ; "x := a[7:0] @: zero 8", 1 + 1, [ fsh ~dl:1 x Zero a 8 ]
    ; "x := f1 @: a[14:0] (BSET)", 2 + 1, [ fsh ~w:15 x a Zero 0; run ~dl:1 (Bset { d = x; a = x; k = 15; c = src (Flag 1) }) ]
    ; "x := select a 11 4", 1 + 1, [ fsh ~dl:1 ~w:8 x a Zero 4 ]
    ; "f0 := select a 2 2 (BTST)", 1 + 1, [ run ~dl:1 (Btst { f = 0; a; k = 2 }) ]
    ; "x := mux2 f1 a b", 1 + 1, [ run ~dl:1 (Mux { d = x; a; b; sel = By (Flag 1) }) ]
    ; ( "x := mux r4 [a; b; r2]"
      , 2 + 1 + 1
      , [ run (Sel { d = x; a = r 4; b = a })
        ; run (Mux { d = x; a = b; b = x; sel = Pr_ge 1 })
        ; run ~dl:1 (Mux { d = x; a = r 2; b = x; sel = Pr_ge 2 })
        ] )
    ; "x := log_shift srl a r5", 1 + 1, [ run ~dl:1 (Fshp { d = x; a; b = r 5; w = 16; left = false; byb = true }) ]
    ; ( "x := log_shift srl (b:a) r5"
      , 2 + 2
      , [ run (Sel { d = Zero; a = r 5; b = Zero })
        ; run (Fshp { d = x; a; b; w = 16; left = false; byb = false })
        ; run ~dl:1 (Fshp { d = xh; a = b; b = Zero; w = 16; left = false; byb = false })
        ] )
    ; "x := a (a move)", 1, [ logic x Zero a 0b1010 ]
    ; "push ch1 a", 1 + 0, [ run (Push { a = Reg a; ch = 1; j = 0; last = true }) ]
    ; "pop ch0 ~into:x (a word)", 1, [ run (Pop { d = Reg x; ch = 0; j = 0; last = true; wait = true; k = 0; w = 16 }) ]
    ; "branch (a ==: b) [] []", 1 + 1, [ cmp ~dl:1 ~nx:Br ~t:1 ~c:(src (Flag 0)) 0 a b Eq ]
    ; "drive pin0 high", 1, [ run (Drv { pin = 0; level = High }) ]
    ; "goto (NOP + JMP)", 1, [ nop ~nx:Jmp ~t:1 () ]
    ; "fail e", 0, [ run ~nx:Fail ~t:3 Nop ]
    ; "machine ~on: SLD", 1, [ run (Sld { a; b; i = 0 }) ]
    ; "hold 7", 7, [ hold ~t:1 (Cycles 7) ]
    ; "hold (cycles_of r6)", 5, [ hold ~t:1 (From { r = r 6; two = false; floor = 0 }) ]
    ; "wait pin1 ~timeout:9 (times out)", 9, [ timed ~c:(src (Level 1)) ~t:1 (Cycles 9) ]
    ; "send 8 bits (bit time 2)", 16, [ item ~st:Send (Data { src = Reg a; len = 8; count = All; into = None }) ]
    ; "x := a +: b; hold (cycles_of x)", 2 + 0x1333, [ add ~dl:1 x a b; hold ~t:2 (From { r = x; two = false; floor = 0 }) ]
    ]
  in
  List.iter cases ~f:(fun (what, cost, words) ->
    load tb (words @ [ done_ ]);
    go tb ~max:6000;
    let c = cycles tb in
    Stdio.printf "%-34s %d words %4d cycles %s\n" what (List.length words) c
      (if c = cost then "= cost" else Printf.sprintf "BAD, cost %d" cost));
  [%expect {|
    x := a &: b                        1 words    2 cycles = cost
    f0 := f1 &: f2 (FOP)               1 words    2 cycles = cost
    x := a &: 0x0f0f                   1 words    2 cycles = cost
    x := a +: b (32 bits)              2 words    4 cycles = cost
    x := a -: b                        1 words    2 cycles = cost
    f0 := a <: b (32 bits)             2 words    3 cycles = cost
    f0 := ~:(a ==: b)                  1 words    2 cycles = cost
    x := ~:a                           1 words    1 cycles = cost
    x := a[7:0] @: b[7:0]              2 words    3 cycles = cost
    x := a[7:0] @: zero 8              1 words    2 cycles = cost
    x := f1 @: a[14:0] (BSET)          2 words    3 cycles = cost
    x := select a 11 4                 1 words    2 cycles = cost
    f0 := select a 2 2 (BTST)          1 words    2 cycles = cost
    x := mux2 f1 a b                   1 words    2 cycles = cost
    x := mux r4 [a; b; r2]             3 words    4 cycles = cost
    x := log_shift srl a r5            1 words    2 cycles = cost
    x := log_shift srl (b:a) r5        3 words    4 cycles = cost
    x := a (a move)                    1 words    1 cycles = cost
    push ch1 a                         1 words    1 cycles = cost
    pop ch0 ~into:x (a word)           1 words    1 cycles = cost
    branch (a ==: b) [] []             1 words    2 cycles = cost
    drive pin0 high                    1 words    1 cycles = cost
    goto (NOP + JMP)                   1 words    1 cycles = cost
    fail e                             1 words    0 cycles = cost
    machine ~on: SLD                   1 words    1 cycles = cost
    hold 7                             1 words    7 cycles = cost
    hold (cycles_of r6)                1 words    5 cycles = cost
    wait pin1 ~timeout:9 (times out)   1 words    9 cycles = cost
    send 8 bits (bit time 2)           1 words   16 cycles = cost
    x := a +: b; hold (cycles_of x)    2 words 4917 cycles = cost
    |}]
;;

let%expect_test "condition unit: slot LUT, rises, stable (and its restart), has_thr" =
  let tb = create () in
  let si s = Isa.source_index p s in
  List.iteri [ si (Level 0); si (Level 1); si False; si False ] ~f:(fun j v -> write tb (0x40 + j) v);
  write16 tb 0x44 0x8888 (* in0 & in1 *);
  write tb 0x110 (Isa.cond_value p (src (Level 3)));
  write16 tb 0x114 4;
  write tb 0x118 (Isa.cond_value p (src (Flag 4)));
  write16 tb 0x11c 3;
  write16 tb (0x150 + 6) 2 (* THR[3] = 2 *);
  let wait c = timed ~t:1 ~c:(src c) (Cycles 0) in
  let at changes n =
    List.iter changes ~f:(fun (m, f) -> if m = n then f ());
    None
  in
  load tb [ wait (Slot 0); done_ ];
  go tb ~each:(at [ 2, (fun () -> tb.pins <- 1); 5, fun () -> tb.pins <- 3 ]);
  print_trace tb;
  tb.pins <- 0;
  load tb [ wait (Rises 2); done_ ];
  go tb ~each:(at [ 3, fun () -> tb.pins <- 4 ]);
  print_trace tb;
  tb.pins <- 0;
  load tb [ wait (Stable 0); done_ ];
  go tb ~each:(at [ 2, fun () -> tb.pins <- 8 ]);
  print_trace tb;
  tb.chan_words <- 1;
  load tb [ wait (Has_thr 3); done_ ];
  go tb ~each:(at [ 4, fun () -> tb.chan_words <- 2 ]);
  print_trace tb;
  let set_f4 = imm (Icmp { f = 4; a = Zero; imm = 0; kind = Eq; chain = false }) in
  load tb [ set_f4; wait (Stable 1); done_ ];
  go tb;
  print_trace tb;
  load tb [ set_f4; nop (); set_f4; wait (Stable 1); done_ ];
  go tb;
  print_trace tb;
  [%expect {|
    0T 0T 0T 0T 0T 0T 1X
    0T 0T 0T 0T 1X
    0T 0T 0T 0T 0T 0T 0T 1X
    0T 0T 0T 0T 0T 1X
    0R 1T 1T 1T 1T 2X
    0R 1R 2R 3T 3T 3T 3T 4X
    |}]
;;

let%expect_test "host: entry table, writes only while idle, status" =
  let tb = create () in
  Stdio.printf "status '%s'\n" (status tb);
  load tb ~at:4 [ mov (r 0) 0x1111; hold ~t:6 (Cycles 10); done_ ];
  Stdio.printf "load address now %d\n" (read16 tb 0x02);
  write tb 0 9 (* no transaction 9: ignored *);
  Stdio.printf "after start 9: '%s'\n" (status tb);
  go tb ~k:1 ~entry:4 ~each:(fun n ->
    if n = 3 then Some (reg_addr (r 0), 0x22) (* busy: dropped *)
    else if n = 4 then Some (0x80 + (2 * 39), 0x33) (* busy: dropped *)
    else None);
  print_trace tb;
  Stdio.printf "r0 %04x r39 %04x '%s'\n" (get tb (r 0)) (get tb (r 39)) (status tb);
  write tb 1 0 (* stop while idle: ignored *);
  Stdio.printf "'%s'\n" (status tb);
  [%expect {|
    status ''
    load address now 7
    after start 9: ''
    4R 5T 5T 5T 5T 5T 5T 5T 5T 5T 5T 6X
    r0 1111 r39 0000 'done'
    'done'
    |}]
;;

let%expect_test "zero tags: a tagged word reads 0 until written" =
  let tb = create () in
  List.iter [ 7; 8; 9 ] ~f:(fun n -> set tb (r n) (0x700 + n));
  let add_word d a = imm (Iadd { d; a; imm = 1; w = 16; cin = C0; inv_a = false; inv_b = false }) in
  load tb [ nop (); add_word (r 10) (r 8); mov (r 8) 0x88; add_word (r 11) (r 8); done_ ];
  tb.tags <- [ tb.cycle + 3, (7, 2) ] (* in X0: r7, r8 *);
  go tb;
  tb.tags <- [];
  Stdio.printf "r7 %04x r8 %04x r9 %04x r10 %04x r11 %04x\n"
    (get tb (r 7)) (get tb (r 8)) (get tb (r 9)) (get tb (r 10)) (get tb (r 11));
  set tb (r 7) 0x1234;
  Stdio.printf "r7 after a host write %04x\n" (get tb (r 7));
  (* CRCV: the bit unit's copy of the CRC register, read by a word *)
  load tb [ nop (); add_word (r 12) (Crcv 1); done_ ];
  tb.crcv <- [ tb.cycle + 3, 0xcafe_f00d ];
  go tb;
  tb.crcv <- [];
  Stdio.printf "crcv %04x:%04x, r12 %04x\n" (get tb (Crcv 1)) (get tb (Crcv 0)) (get tb (r 12));
  [%expect {|
    r7 0000 r8 0088 r9 0709 r10 0001 r11 0089
    r7 after a host write 1234
    crcv cafe:f00d, r12 caff
    |}]
;;

(* The bit unit (hw/src/bit_unit.ml) driven by a scripted core stub.

   The stub runs a list of ops as the sequencer would (isa.ml section 3):
   an ITEM acts when the queue has room (S3), a START or a run word after
   the transfer before has retired (S1: [active] low), a fresh START or
   the end once tx and our clock are released (S2), the word after an HS
   item at r+1 (S4); an event vectors at t+1 (the stub then runs the
   end). RF, flags and host channels are models with the bit unit's
   ports; pins: the bit unit's drive reaches the wire a cycle later (pin
   sharing), the engine sees the wire 2 cycles after that; a peer drives
   by a script, open-drain wires AND.

   Traces, one line per cycle with something to show (cycle numbers from
   the first word):
     pN=0/1/z   the bit unit's drive of pin N as issued (z released;
                - not driven by the bit unit)
     push k     op k enters the queue (a START: S)
     hs         an HS item completes (r)
     ev>v       an event in t, vector v
     rel/~rel   [released] rises / falls; act0: [active] falls
     rN=x       an RF write; tag a+n: zero tags; fN=b: a flag write
     take/commit/rewind/push chN(=x), unf/ovf chN
     X          the end (stop)
   Every expected trace is worked by hand from proto.mli; the reasoning
   is in the comment above each test. *)
open! Base
open Hardcaml
module Isa = Js_asic.Isa
module Bc = Js_asic.Bit_config

let p = Isa.default
let ls = Bc.stride (Bc.line_fields p)
let cs = Bc.stride (Bc.context_fields p)
let ks = Bc.stride (Bc.crc_fields p)

module Bu = Js_asic.Bit_unit.Make (struct
    let p = p
    let line_at = 0
    let context_at = p.lines * ls
    let crc_at = (p.lines * ls) + (p.contexts * cs)
  end)

(* the outputs and the internal invariants, checked every cycle *)
module Ov = struct
  type 'a t =
    { o : 'a Bu.O.t [@rtlprefix "o_"]
    ; inv : 'a [@bits 5]
    }
  [@@deriving hardcaml]
end

module Sim = Cyclesim.With_interface (Bu.I) (Ov)

let create_v i =
  let o, m = Bu.create_with_monitor i in
  { Ov.o; inv = m.inv }
;;

type op =
  | It of
      { item : Isa.item
      ; nx : Isa.nx
      ; t : int
      }
  | Hdr of Isa.item (* an UNTIL header; T = 99 *)
  | Run of int (* a run word of n cycles *)
  | End

let it ?(nx = Isa.Seq) ?(t = 0) ?(rc = 0) ?(rx = false) ?(hs = false) ?st payload =
  It { item = { rc; rx; hs; st; payload }; nx; t }

let send = Isa.Send
let recv = Isa.Receive
let data ?(count = Isa.All) ?into ?(inv = false) r len = Isa.Data { src = Reg (R r); len; count; into; inv }
let const ?(expect = false) value len = Isa.Const { value; len; reps = 1; expect }
let ctx0 : Isa.context =
  { line = 0; crc = None; parity = None; stuff = None; chars = None; mon = false; arb = false; mon_in = false; inst = 0; won = None; h_reg = None; h_mon = None }

let line0 : Bc.line =
  { timing = Period { smp = `Half; sjw = 0 }; tx = Some 0; rx = Some 1; ck = None; lanes = 1; idle = High; lsb_first = false; coding = Nrz; l0 = 8; l1 = 0; r0 = None; r1 = None }

type sc =
  { lines : (int * Bc.line) list
  ; ctxs : (int * Isa.context) list
  ; crcs : (int * Bc.crc) list
  ; rf : (int * int) list
  ; fl : int list
  ; prog : op list
  ; peer : int -> int -> bool option (* pin, wire cycle *)
  ; bus : (int * int) list (* rx pin, tx pin: the rx wire also carries tx *)
  ; od : int list
  ; chans : (int * int list) list
  ; wb : (int * int) list
  ; room : int -> int -> bool
  ; cycles : int
  ; show : int list
  ; cut_at : int option
  ; src : int -> int -> bool (* source index, cycle: extra sources (flags already) *)
  }

let sc0 =
  { lines = [ (0, line0) ]
  ; ctxs = [ (0, ctx0) ]
  ; crcs = []
  ; rf = []
  ; fl = []
  ; prog = []
  ; peer = (fun _ _ -> None)
  ; bus = []
  ; od = []
  ; chans = []
  ; wb = []
  ; room = (fun _ _ -> true)
  ; cycles = 200
  ; show = [ 0 ]
  ; cut_at = None
  ; src = (fun _ _ -> false)
  }

let bits w v = Bits.of_int ~width:w v
let bl l = Bits.concat_lsb (List.map l ~f:Bits.of_bool)

let run (s : sc) =
  let sim = Sim.create ~config:Cyclesim.Config.trace_all create_v in
  let i = Cyclesim.inputs sim and ov = Cyclesim.outputs ~clock_edge:Before sim in
  let o = ov.o in
  let set r v = r := v in
  let cyc () =
    Cyclesim.cycle_before_clock_edge sim;
    Cyclesim.cycle_at_clock_edge sim;
    Cyclesim.cycle_after_clock_edge sim
  in
  i.clear := Bits.vdd;
  cyc ();
  i.clear := Bits.gnd;
  (* configuration over the bus *)
  let wr addr bytes =
    List.iteri bytes ~f:(fun k b ->
      set i.bus_addr (bits 16 (addr + k));
      set i.bus_wdata (bits 8 b);
      i.bus_write := Bits.vdd;
      cyc ())
  in
  List.iter s.lines ~f:(fun (k, l) -> wr (k * ls) (Bc.line_bytes p l));
  List.iter s.ctxs ~f:(fun (k, c) -> wr ((p.lines * ls) + (k * cs)) (Bc.context_bytes p c));
  List.iter s.crcs ~f:(fun (k, c) -> wr ((p.lines * ls) + (p.contexts * cs) + (k * ks)) (Bc.crc_bytes p c));
  i.bus_write := Bits.gnd;
  (* models *)
  let rf = Array.create ~len:p.rf_words 0 in
  List.iter s.rf ~f:(fun (k, v) -> rf.(k) <- v);
  let fl = Array.create ~len:p.flags false in
  List.iter s.fl ~f:(fun k -> fl.(k) <- true);
  let chw = Array.create ~len:p.channels [||] and head = Array.create ~len:p.channels 0 and cur = Array.create ~len:p.channels 0 in
  List.iter s.chans ~f:(fun (c, l) -> chw.(c) <- Array.of_list l);
  let pushed = ref [] in
  let n = s.cycles + 8 in
  let drv = Array.init p.pins ~f:(fun _ -> Array.create ~len:(n + 8) None) in
  (* drv.(pin).(t + 3) = the bit unit's drive issued in t (Some level / None) *)
  let rec wire pin t =
    let ours = if t - 1 + 3 >= 0 then drv.(pin).(t - 1 + 3) else None in
    let base = match ours with Some l -> l | None -> true in
    let peer = match s.peer pin t with Some l -> l | None -> true in
    let bus = match List.Assoc.find s.bus pin ~equal:Int.equal with Some tx -> wire tx t | None -> true in
    base && peer && bus
  in
  let seen pin t = wire pin (t - 2) in
  let words = Array.of_list s.prog in
  let enc op =
    match op with
    | It { item; nx; t } -> Isa.encode p { head = { nx; t; mid = 0 }; body = Item item }
    | Hdr item -> Isa.encode p { head = { nx = Next; t = 99; mid = 0 }; body = Item item }
    | Run _ | End -> Isa.encode p { head = { nx = Done; t = 0; mid = 0 }; body = Run { c = { inv = false; src = False }; dl = 0; inf = false; op = Nop } }
  in
  let idx = ref 0 and run_left = ref 0 and hs_wait = ref false and stopped = ref false in
  let prev_rel = ref true and prev_act = ref false and prev_pin = Array.create ~len:p.pins "-" in
  let lines = ref [] in
  let src_bits t =
    let lv k = seen k t in
    List.concat
      [ List.init p.flags ~f:(fun k -> fl.(k))
      ; List.init p.pins ~f:lv
      ; List.init p.pins ~f:(fun k -> lv k && not (seen k (t - 1)))
      ; List.init p.pins ~f:(fun k -> (not (lv k)) && seen k (t - 1))
      ; List.init (p.slots + p.stables + (2 * p.channels)) ~f:(fun _ -> false)
      ; [ false; true ]
      ]
    |> List.mapi ~f:(fun k b -> b || s.src k t)
  in
  let t = ref 0 in
  while !t < s.cycles && not !stopped do
    let t0 = !t in
    let ev = ref [] in
    let add x = ev := x :: !ev in
    let op = if !idx < Array.length words then words.(!idx) else End in
    set i.word (Bits.of_int64 ~width:64 (enc op));
    set i.pc (bits p.pc_bits !idx);
    i.push := Bits.gnd;
    i.stop := Bits.gnd;
    let finish = match op with Run _ | End | Hdr _ -> true | It _ -> false in
    i.finish := Bits.of_bool finish;
    i.s2 := Bits.gnd;
    let cut = Option.equal Int.equal s.cut_at (Some t0) in
    i.cut := Bits.of_bool cut;
    i.step := Bits.gnd;
    set i.flags (bl (Array.to_list fl) |> fun b -> b);
    set i.sources (bl (src_bits t0));
    set i.pin_level (bl (List.init p.pins ~f:(fun k -> seen k t0)));
    set i.pin_od (bl (List.init p.pins ~f:(fun k -> List.mem s.od k ~equal:Int.equal)));
    i.pd_commit := Bits.zero p.pins;
    set i.ch_avail (bl (List.init p.channels ~f:(fun c -> cur.(c) < Array.length chw.(c))));
    set i.ch_room (bl (List.init p.channels ~f:(fun c -> s.room c t0)));
    List.iteri i.ch_data ~f:(fun c r -> set r (bits 16 (if cur.(c) < Array.length chw.(c) then chw.(c).(cur.(c)) else 0)));
    List.iteri i.ch_wb ~f:(fun c r -> set r (bits 4 (Option.value (List.Assoc.find s.wb c ~equal:Int.equal) ~default:7)));
    List.iter i.cp ~f:(fun r -> set r (bits 16 0));
    let rd a = if a < p.rf_words then rf.(a) else 0 in
    let settle () =
      for _ = 1 to 3 do
        Cyclesim.cycle_before_clock_edge sim;
        let a = Bits.to_int !(o.rf_a_addr) and b = Bits.to_int !(o.rf_b_addr) in
        set i.rf_a (bits 16 (rd a));
        set i.rf_a1 (bits 16 (rd ((a + 1) % (1 lsl p.reg_bits))));
        set i.rf_b (bits 16 (rd b))
      done;
      Cyclesim.cycle_before_clock_edge sim
    in
    settle ();
    let b r = Bits.to_bool !r in
    (* the stub's word acts? *)
    let active = b o.active and room = b o.room in
    (* S2: a fresh START or the end, once S1 is over *)
    i.s2 := Bits.of_bool ((not active) && match op with End -> true | It { item = { st = Some _; _ }; _ } -> true | _ -> false);
    settle ();
    let iv = Bits.to_int !(ov.inv) in
    for k = 0 to 4 do
      if (iv lsr k) land 1 = 0 then add (Printf.sprintf "INV%d" k)
    done;
    let released = b o.released in
    let acts =
      if cut then false
      else
        match op with
        | It { item = { st = Some _; _ }; _ } -> (not active) && room && (b o.continues || released)
        | It _ -> room && not !hs_wait
        | Hdr _ -> not active
        | Run _ -> !run_left > 0 || not active
        | End -> (not active) && released
    in
    (match op with
     | (It _ | Hdr _) when acts ->
       i.push := Bits.vdd;
       add (Printf.sprintf "push %d" !idx)
     | End when acts ->
       i.stop := Bits.vdd;
       add "X"
     | _ -> ());
    settle ();
    (* outputs *)
    List.iter s.show ~f:(fun k ->
      let own = Bits.bit !(o.pin_own) k and en = Bits.bit !(o.pin_enable) k and v = Bits.bit !(o.pin_value) k in
      let str = if not (Bits.to_bool own) then "-" else if not (Bits.to_bool en) then "z" else if Bits.to_bool v then "1" else "0" in
      if not (String.equal str prev_pin.(k)) then add (Printf.sprintf "p%d=%s" k str);
      prev_pin.(k) <- str);
    for k = 0 to p.pins - 1 do
      let own = Bits.to_bool (Bits.bit !(o.pin_own) k) and en = Bits.to_bool (Bits.bit !(o.pin_enable) k) in
      drv.(k).(t0 + 3) <- (if own && en then Some (Bits.to_bool (Bits.bit !(o.pin_value) k)) else None)
    done;
    if b o.hs_done then add "hs";
    if b o.ev then add (Printf.sprintf "ev>%d" (Bits.to_int !(o.vector)));
    if not (Bool.equal released !prev_rel) then add (if released then "rel" else "~rel");
    prev_rel := released;
    if !prev_act && not active then add "act0";
    prev_act := active;
    if b o.rf_we then (
      let a = Bits.to_int !(o.rf_waddr) and d = Bits.to_int !(o.rf_wdata) in
      add (Printf.sprintf "r%d=%x" a d);
      if a < p.rf_words then rf.(a) <- d);
    if b o.tag then (
      let a = Bits.to_int !(o.tag_lo) and k = Bits.to_int !(o.tag_n) in
      add (Printf.sprintf "tag %d+%d" a k);
      for j = a to a + k - 1 do
        if j < p.rf_words then rf.(j) <- 0
      done);
    let flw we a d =
      if b we then (
        let a = Bits.to_int !a and d = b d in
        add (Printf.sprintf "f%d=%d" a (Bool.to_int d));
        if a < p.flags then fl.(a) <- d)
    in
    flw o.fl0_we o.fl0_addr o.fl0_data;
    flw o.fl1_we o.fl1_addr o.fl1_data;
    for c = 0 to p.channels - 1 do
      let on r = Bits.to_bool (Bits.bit !r c) in
      if on o.ch_take then add (Printf.sprintf "take ch%d" c);
      if on o.ch_commit then add (Printf.sprintf "commit ch%d" c);
      if on o.ch_rewind then add (Printf.sprintf "rewind ch%d" c);
      if on o.ch_push then (
        let d = Bits.to_int !(o.ch_push_data) in
        pushed := (c, d) :: !pushed;
        add (Printf.sprintf "push ch%d=%x" c d));
      if on o.unf then add (Printf.sprintf "unf ch%d" c);
      if on o.ovf then add (Printf.sprintf "ovf ch%d" c);
      (* channel model: take, then commit; rewind wins *)
      if on o.ch_take then cur.(c) <- cur.(c) + 1;
      if on o.ch_commit then head.(c) <- cur.(c);
      if on o.ch_rewind then cur.(c) <- head.(c)
    done;
    (* sequencer *)
    let evt = b o.ev in
    (if acts then
       match op with
       | It { item; _ } ->
         hs_wait := item.hs;
         Int.incr idx
       | Hdr _ -> Int.incr idx
       | Run k ->
         if !run_left = 0 then run_left := k;
         Int.decr run_left;
         if !run_left = 0 then Int.incr idx
       | End -> stopped := true);
    if b o.hs_done then hs_wait := false;
    if evt then (
      (* the vector issues at t+1: the stub runs the end *)
      idx := Array.length words;
      hs_wait := false;
      run_left := 0);
    if cut then idx := Array.length words;
    if not (List.is_empty !ev) then lines := Printf.sprintf "%3d: %s" t0 (String.concat ~sep:" " (List.rev !ev)) :: !lines;
    cyc ();
    Int.incr t
  done;
  List.iter (List.rev !lines) ~f:Stdio.print_endline;
  if not !stopped then Stdio.print_endline "(no end)";
  rf, fl, List.rev !pushed
;;

let print_rf rf l = Stdio.print_endline (String.concat ~sep:" " (List.map l ~f:(fun k -> Printf.sprintf "r%d=%x" k rf.(k))))

(* A peer's bits on the wire: bit k of [l] in [start + len k, start + len (k+1)). *)
let peer_bits ?(len = 8) start l t =
  let k = (t - start) / len in
  if t >= start && k < List.length l then Some (List.nth_exn l k) else None

let byte_bits ?(lsb = false) v n = List.init n ~f:(fun k -> (v lsr if lsb then k else n - 1 - k) land 1 = 1)
let on_pin pin f q t = if q = pin then f t else None

(* period 8, NRZ, MSB first: 0xA5 = 1010 0101; fresh: the first change at
   S; r of each sent bit nobody reads = its read point (change + 4); the
   last at 60 completes the item; tx releases at the change that would
   follow (64), where the end word (S1 from 61, S2) acts. *)
let%expect_test "period send" =
  let _ = run { sc0 with rf = [ (0, 0xA5) ]; prog = [ it ~st:send (data 0 8); End ] } in
  [%expect {|
     0: push 0 p0=1
     1: ~rel
     8: p0=0
    16: p0=1
    24: p0=0
    40: p0=1
    48: p0=0
    56: p0=1
    61: act0
    64: X p0=- rel
    |}]

(* A fresh period receive without resync or chars starts at once: changes
   at 0, 8, ..., reads (seen time) at 4 + 8k. The peer puts bit k on the
   wire in [8k - 2, 8k + 6), seen 2 later. 0x3C is written at the last
   read (60), where the HS item completes; S1 is over at 61 and a receive
   has nothing to release: the end acts at 61. *)
let%expect_test "period receive" =
  let rf, _, _ =
    run
      { sc0 with
        prog = [ it ~hs:true ~st:recv (data 1 8); End ]
      ; peer = on_pin 1 (peer_bits (-2) (byte_bits 0x3C 8))
      }
  in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0
     60: hs r1=3c
     61: X act0
    r1=3c
    |}]

(* UART 8E1 (chars, even parity, OK flag f3, H_REG 50), LSB first. Char 1
   (0x41: two 1s, parity should be 0, the peer sends 1): start bit on the
   wire at 10, seen at 12: the reader waits for that fall, the grid
   restarts there, reads at 16 (start), 24 + 8k (data), 88 (parity), 96
   (stop: the item's last bit). r1 is written at the last data bit's read
   (80); at the stop f3 := OK & good = 0. The item has HS: the next word
   acts at 97. Char 2 (0x42, parity right, stop 0): fall on the wire at
   98, seen at 100; data reads at 112 .. 168 (r2 written at 168), parity
   176, stop 184: read 0, a framing error: the reg event (H_REG 50) at 184,
   f3 := 0 again; the queue drops, active falls at 185 and the end acts. *)
let%expect_test "uart 8E1 receive: parity and framing errors" =
  let ctx = { ctx0 with chars = Some (Some `Even, 1, Some 3); h_reg = Some 50 } in
  let ch1 = (false :: byte_bits ~lsb:true 0x41 8) @ [ true; true ] in
  let ch2 = (false :: byte_bits ~lsb:true 0x42 8) @ [ false; false ] in
  let rf, _, _ =
    run
      { sc0 with
        lines = [ (0, { line0 with lsb_first = true }) ]
      ; ctxs = [ (0, ctx) ]
      ; prog = [ it ~hs:true ~st:recv (data 1 8); it ~hs:true (data 2 8); End ]
      ; peer = on_pin 1 (peer_bits 10 (ch1 @ ch2))
      ; cycles = 260
      }
  in
  print_rf rf [ 1; 2 ];
  [%expect {|
      0: push 0
     80: r1=41
     96: hs f3=0
     97: push 1 act0
    168: r2=42
    184: ev>50 f3=0
    185: X act0
    r1=41 r2=42
    |}]

(* UART 8E1 send of 0x41: start bit at S (fresh: at once), data LSB first
   1000 0010 at 8 .. 64, parity 0 at 72, stop 1 at 80; the stop's read
   point (84) completes the item; tx releases (idle high) at the next
   change (88), the end acts there. *)
let%expect_test "uart 8E1 send" =
  let ctx = { ctx0 with chars = Some (Some `Even, 1, None) } in
  let _ =
    run
      { sc0 with
        lines = [ (0, { line0 with lsb_first = true }) ]
      ; ctxs = [ (0, ctx) ]
      ; rf = [ (0, 0x41) ]
      ; prog = [ it ~hs:true ~st:send (data 0 8); End ]
      }
  in
  [%expect {|
     0: push 0 p0=0
     1: ~rel
     8: p0=1
    16: p0=0
    56: p0=1
    64: p0=0
    80: p0=1
    84: hs
    85: act0
    88: X p0=- rel
    |}]

(* CAN-like arbitration: period 16, read at 10 (+3: our edge, read back),
   so r = 16k + 13. tx 0, rx 1 on one bus with the peer. ARB context 0
   (won f5) holds the 4-bit ID r0 = 1010; the peer sends ID 1000. Bit 2:
   1 sent, 0 read at 45: lost (f5 := 0, no event); from there a receive:
   tx idles in bit 3 (change 48), the ID is read into r0 (8 at 61), the
   data field (MON context 1, now theirs) into r1 (peer 0110: 6 at 125).
   The ACK slot (RX = 1, context 2) is the loser's to drive: 0 at its
   change 128, an unread bit of ours (r = 138); the delimiter (theirs now)
   idles tx at 144, read at 157; S1 over at 158, nothing left to release. *)
let%expect_test "can: arbitration loss, the loser drives the ACK" =
  let line = { line0 with timing = Period { smp = `L1; sjw = 0 }; l0 = 16; l1 = 10 } in
  let peer = (byte_bits 0x8 4) @ (byte_bits 0x6 4) @ [ true; true ] in
  let rf, _, _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; ctxs = [ (0, { ctx0 with arb = true; won = Some 5 }); (1, { ctx0 with mon = true; h_mon = Some 60 }); (2, ctx0) ]
      ; rf = [ (0, 0xA); (1, 0x9) ]
      ; prog =
          [ it ~st:send ~rc:0 (data 0 4); it ~rc:1 (data 1 4); it ~rc:2 ~rx:true (const 0 1); it ~rc:2 (const 1 1); End ]
      ; bus = [ (1, 0) ]
      ; peer = on_pin 1 (peer_bits ~len:16 1 peer)
      }
  in
  print_rf rf [ 0; 1 ];
  [%expect {|
      0: push 0 p0=1 f5=1
      1: push 1 ~rel
     16: p0=0
     32: p0=1
     45: f5=0
     49: rel
     61: r0=8
     62: push 2
    125: r1=6
    126: push 3
    128: p0=0
    129: ~rel
    144: p0=1
    145: rel
    158: X p0=- act0
    r0=8 r1=6
    |}]

(* USB-like stuffing (after 6, any value) with NRZI, period 8. Send 0x3F:
   bits 0,0,1,1,1,1,1,1 end in six 1s, so a stuff bit 0 follows: the
   item's last bit (r 68). NRZI from tx's level (released: 1): 0 toggles
   (0 at 0, 1 at 8), 1s keep, the stuff 0 toggles (0 at 64); release at
   72 (idle high). *)
let%expect_test "usb: stuffing, trailing stuff bit, nrzi" =
  let line = { line0 with coding = Nrzi } in
  let _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; ctxs = [ (0, { ctx0 with stuff = Some (6, None) }) ]
      ; rf = [ (0, 0x3F) ]
      ; prog = [ it ~hs:true ~st:send (data 0 8); End ]
      }
  in
  [%expect {|
     0: push 0 p0=0
     1: ~rel
     8: p0=1
    64: p0=0
    68: hs
    69: act0
    72: X p0=- rel
    |}]

(* The reader drops the stuff bit: wire levels 1 x6 (six 1s), 0 (the stuff
   0 toggles), 0, 0 (two 1s keep); reads at 4 + 8k: r1 = 0xFF at 68. *)
let%expect_test "usb: receive drops the stuff bit" =
  let line = { line0 with coding = Nrzi } in
  let rf, _, _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; ctxs = [ (0, { ctx0 with stuff = Some (6, None) }) ]
      ; prog = [ it ~hs:true ~st:recv (data 1 8); End ]
      ; peer = on_pin 1 (peer_bits (-2) [ true; true; true; true; true; true; false; false; false ])
      }
  in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0
     68: hs r1=ff
     69: X act0
    r1=ff
    |}]

(* I2C: our open-drain clock (pin 2, Rise, idle high), t_low 6, t_high 8,
   t_hold 2; SDA pin 0 (tx = rx, OD). Fresh: low at once (0), SDA at 2
   (bit 1: released). Low ends after 6 (5): released at 6, seen high at 9
   (wire 7): the high phase and the read start there (no +3), our fall 8
   later (16 is its last cycle): bit 2's first edge at 17, SDA 0 at 19,
   released at 23; the peer stretches (holds the wire low to 40): seen
   high at 42, the item's last read (HS: the ACK item acts at 43); fall at
   50 (49 the last high cycle), SDA idles (the ACK is the peer's) at 52,
   released 56, seen high 59: the ACK read (0) matches; the peer pulls
   the clock low at 62 (seen 64, before our fall): the high phase ends
   there, no bit follows, the clock rests (released) at 64. *)
let%expect_test "i2c: open-drain clock, stretch and sync" =
  let line =
    { line0 with timing = Clocked { fall = false; cki = High; hold = 2 }; tx = Some 0; rx = Some 0; ck = Some 2; idle = Released; l0 = 6; l1 = 8 }
  in
  let peer q t =
    match q with
    | 2 -> if (t >= 20 && t < 40) || (t >= 62 && t < 80) then Some false else None
    | 0 -> if t >= 53 && t < 70 then Some false else None
    | _ -> None
  in
  let _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; rf = [ (0, 0x2) ]
      ; od = [ 0; 2 ]
      ; show = [ 0; 2 ]
      ; prog = [ it ~hs:true ~st:send (data 0 2); it ~hs:true ~rx:true (const ~expect:true 0 1); End ]
      ; peer
      }
  in
  [%expect {|
     0: push 0 p2=0
     1: ~rel
     2: p0=z
     6: p2=z
    17: p2=0
    19: p0=0
    23: p2=z
    42: hs
    43: push 1 act0
    50: p2=0
    52: p0=z
    56: p2=z
    59: hs
    60: act0
    64: X p0=- p2=- rel
    |}]

(* SPI mode 0, our clock (Rise, idle low), t_low = t_high = 4, t_hold 1:
   MOSI pin 0 sends 1010 and reads MISO (pin 1) into r1 (~into): bit k's
   first edge at 8k, MOSI at 8k + 1, rise at 8k + 4, read seen at 8k + 7;
   r1 = 0110 at 31. At 32 no bit follows: the clock rests, tx releases. *)
let%expect_test "spi mode 0: our clock, into" =
  let line = { line0 with timing = Clocked { fall = false; cki = Low; hold = 1 }; ck = Some 2; idle = Low; l0 = 4; l1 = 4 } in
  let rf, _, _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; rf = [ (0, 0xA) ]
      ; show = [ 0; 2 ]
      ; prog = [ it ~hs:true ~st:send (data ~into:(Reg (R 1)) 0 4); End ]
      ; peer = on_pin 1 (peer_bits 1 (byte_bits 0x6 4))
      }
  in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0 p2=0
      1: p0=1 ~rel
      4: p2=1
      8: p2=0
      9: p0=0
     12: p2=1
     16: p2=0
     17: p0=1
     20: p2=1
     24: p2=0
     25: p0=0
     28: p2=1
     31: hs r1=6
     32: X p0=- p2=- rel act0
    r1=6
    |}]

(* SPI slave, mode 0 (clocked_by, Rise, t_hold 1): no edge seen before:
   the first bit at once (S); the peer's clock rises on the wire at 10,
   falls at 14, ... (seen 2 later): reads at 12, 20, 28; changes at the
   falls seen + 1 (17, 25); the last read (28) completes; the fall seen at
   32 + 1 = 33 is the change that would follow: tx releases (idle low). *)
let%expect_test "clocked_by: spi slave mode 0" =
  let line = { line0 with timing = Clocked_by { fall = false; hold = 1 }; ck = Some 2; idle = Low } in
  let peer q t = if q = 2 then Some ((t >= 10 && t < 14) || (t >= 18 && t < 22) || (t >= 26 && t < 30)) else None in
  let _ =
    run { sc0 with lines = [ (0, line) ]; rf = [ (0, 0x5) ]; prog = [ it ~hs:true ~st:send (data 0 3); End ]; peer }
  in
  [%expect {|
     0: push 0 p0=1
     1: ~rel
    17: p0=0
    25: p0=1
    28: hs
    29: act0
    33: X p0=- rel
    |}]

(* pulses (WS2812-like): zero (high 2, low 5), one (high 5, low 2), read
   where they differ (2). Bits 1, 0: high at 0, low at 5, the next symbol
   at 7 (high), low at 9; read points 2 and 9 (the item completes at 9);
   the next symbol would start at 14: released (idle low). *)
let%expect_test "pulses: send" =
  let line = { line0 with timing = Pulses { zero = ((High, 2), (Low, 5)); one = ((High, 5), (Low, 2)) }; idle = Low; l0 = 0 } in
  let _ = run { sc0 with lines = [ (0, line) ]; rf = [ (0, 0x2) ]; prog = [ it ~hs:true ~st:send (data 0 2); End ] } in
  [%expect {|
     0: push 0 p0=1
     1: ~rel
     5: p0=0
     7: p0=1
     9: p0=0 hs
    10: act0
    14: X p0=- rel
    |}]

(* Manchester (1 = low then high), period 8, read at 3/4: bits 1, 0: 0 at
   0, the middle 1 at 4; 1 at 8 (no change), 0 at 12; reads 6, 14;
   release at 16 (idle high). *)
let%expect_test "manchester: send" =
  let line = { line0 with timing = Period { smp = `Three_quarters; sjw = 0 }; coding = Manchester } in
  let _ = run { sc0 with lines = [ (0, line) ]; rf = [ (0, 0x2) ]; prog = [ it ~hs:true ~st:send (data 0 2); End ] } in
  [%expect {|
     0: push 0 p0=0
     1: ~rel
     4: p0=1
    12: p0=0
    14: hs
    15: act0
    16: X p0=- rel
    |}]

(* Quad lanes (tx pins 0..3, first listed first): 0xA5 MSB first is two bit
   times: 1010 at 0, 0101 at 8; reads 4, 12; release (idle high) at 16. *)
let%expect_test "lanes: quad send" =
  let line = { line0 with lanes = 4; rx = None } in
  let _ =
    run { sc0 with lines = [ (0, line) ]; rf = [ (0, 0xA5) ]; show = [ 0; 1; 2; 3 ]; prog = [ it ~hs:true ~st:send (data 0 8); End ] }
  in
  [%expect {|
     0: push 0 p0=1 p1=0 p2=1 p3=0
     1: ~rel
     8: p0=0 p1=1 p2=0 p3=1
    12: hs
    13: act0
    16: X p0=- p1=- p2=- p3=- rel
    |}]

(* ---- items (period 8, read at 4; a receive's grid starts at S, the peer
   puts bit k on the wire in [8k - 2, 8k + 6)) ---- *)

let rx_bits l = on_pin 1 (peer_bits (-2) l)
let stream ?(els = false) ch n = Isa.Stream { ch; has_else = els; words = N n; into = None }

(* EXPECT 101 reads 1, 1: the second read (12) differs: a leaf event to
   the item's T (NX = SEQ: the leaf column is T). *)
let%expect_test "expect: a difference is a leaf event" =
  let _ = run { sc0 with prog = [ it ~t:77 ~st:recv (const ~expect:true 0b101 3); End ]; peer = rx_bits [ true; true; true ] } in
  [%expect {|
     0: push 0
    12: ev>77
    13: X act0
    |}]

(* SKIP: nobody drives (tx idle) for 2 bits between two DATA items: 1 0,
   idle, idle, 0 1. Item 2 enters when item 0's completion (12) frees
   room (13). *)
let%expect_test "skip" =
  let _ =
    run { sc0 with rf = [ (0, 0b10); (1, 0b01) ]; prog = [ it ~st:send (data 0 2); it (Isa.Skip (N 2)); it (data 1 2); End ] }
  in
  [%expect {|
     0: push 0 p0=1
     1: push 1 ~rel
     8: p0=0
    13: push 2
    16: p0=1
    17: rel
    32: p0=0
    33: ~rel
    40: p0=1
    45: act0
    48: X p0=- rel
    |}]

(* A one-word channel and STREAM ~words:2 ~else_: word 1 (0x81) is taken
   at S (AV shown at S; the take strobes at D + 1 = 1); at the read before
   word 2 (60) no word is available: the leaf event at 60, the take
   rewinds; tx releases at word 2's first change (64). *)
let%expect_test "stream: underrun at the read before, with else" =
  let _ =
    run { sc0 with chans = [ (0, [ 0x81 ]) ]; prog = [ it ~t:70 ~st:send (stream ~els:true 0 2); End ] }
  in
  [%expect {|
     0: push 0 p0=1
     1: ~rel take ch0
     8: p0=0
    56: p0=1
    60: ev>70 rewind ch0
    61: act0
    64: X p0=- rel
    |}]

(* Without ELSE: word 2 goes as 0s (UNF, no take); the transfer ends at
   its last read point (124) where the take commits (the end word is
   current: R); release at 128. *)
let%expect_test "stream: underrun without else, commit at R" =
  let _ = run { sc0 with chans = [ (0, [ 0x81 ]) ]; prog = [ it ~st:send (stream 0 2); End ] } in
  [%expect {|
      0: push 0 p0=1
      1: ~rel take ch0
      8: p0=0
     56: p0=1
     64: p0=0 unf ch0
    124: commit ch0
    125: act0
    128: X p0=- rel
    |}]

(* UNTIL header (until f7, count r5, OK f8, T 99), then a receive of
   4-bit words to ch1 (S = 1: reads at 5 + 8k): pushes at the words' last
   reads (29, 61). f7 is seen from 62, so the until acts at 63: E, the
   next read (69) does not happen; COUNT r5 := 2 and OK f8 := OKW (no
   CRC: 0) at E. *)
let%expect_test "until: the end, COUNT and OK" =
  let u header = Isa.Until { ch = 1; has_else = false; header; until = { inv = false; src = Flag 7 }; count_to = R 5; count_w = 16; ok = Some 8 } in
  let _, _, pushed =
    run
      { sc0 with
        wb = [ (1, 3) ]
      ; prog = [ Hdr { rc = 0; rx = false; hs = false; st = None; payload = u true }; it ~st:recv (u false); End ]
      ; peer = on_pin 1 (peer_bits (-1) (byte_bits 0xA5 8 @ [ true; true; true ]))
      ; src = (fun k t -> k = 7 && t >= 62)
      }
  in
  ignore pushed;
  [%expect {|
     0: push 0
     1: push 1
    29: push ch1=a
    61: push ch1=5
    63: ev>99 r5=2 f8=0
    64: X act0
    |}]

(* CRC width 2, poly 3, init 0: after data 1, 0 the register is 01; the
   CHECK sends it MSB first (0, 1). *)
let crc2 : Bc.crc = { width = 2; poly = 3; init = 0; xor_out = 0 }

let%expect_test "check: crc send" =
  let _ =
    run
      { sc0 with
        ctxs = [ (0, { ctx0 with crc = Some 0 }) ]
      ; crcs = [ (0, crc2) ]
      ; rf = [ (0, 0b10) ]
      ; prog = [ it ~st:send (data 0 2); it (Isa.Check { parity = false; ok = None }); End ]
      }
  in
  [%expect {|
     0: push 0 p0=1
     1: push 1 ~rel
     8: p0=0
    24: p0=1
    29: act0
    32: X p0=- rel
    |}]

(* The reader compares: 1 0 then 0 1 matches (f9 := 1 at the last read,
   28); 1 0 then 1 1 does not (f9 := 0). *)
let%expect_test "check: crc receive, OK" =
  let go l =
    let _ =
      run
        { sc0 with
          ctxs = [ (0, { ctx0 with crc = Some 0 }) ]
        ; crcs = [ (0, crc2) ]
        ; prog = [ it ~st:recv (data 1 2); it (Isa.Check { parity = false; ok = Some 9 }); End ]
        ; peer = rx_bits l
        }
    in
    ()
  in
  go [ true; false; false; true ];
  go [ true; false; true; true ];
  [%expect {|
     0: push 0
     1: push 1
    12: r1=2
    28: f9=1
    29: X act0
     0: push 0
     1: push 1
    12: r1=2
    28: f9=0
    29: X act0
    |}]

(* Even parity of 1 1 0 is 0. *)
let%expect_test "check: parity send" =
  let _ =
    run
      { sc0 with
        ctxs = [ (0, { ctx0 with parity = Some (false, false) }) ]
      ; rf = [ (0, 0b110) ]
      ; prog = [ it ~st:send (data 0 3); it (Isa.Check { parity = true; ok = None }); End ]
      }
  in
  [%expect {|
     0: push 0 p0=1
     1: push 1 ~rel
    16: p0=0
    29: act0
    32: X p0=- rel
    |}]

(* HUNT 101 (HS): reads 0 1 0 1: the last three match at the 4th read
   (28); the field's word acts at 29 and reads 1 1 at 36, 44. *)
let%expect_test "hunt: match, then the field" =
  let rf, _, _ =
    run
      { sc0 with
        prog = [ it ~hs:true ~st:recv (Isa.Hunt { pattern = 0b101; len = 3; bound = Unbounded }); it (data 1 2); End ]
      ; peer = rx_bits [ false; true; false; true; true; true ]
      }
  in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0
     28: hs
     29: push 1 act0
     44: r1=3
     45: X act0
    r1=3
    |}]

(* bound 3, pattern 111, the wire 000..: the third read (20) has no match:
   the leaf event. *)
let%expect_test "hunt: not found by its bound" =
  let _ =
    run
      { sc0 with
        prog = [ it ~t:66 ~st:recv (Isa.Hunt { pattern = 0b111; len = 3; bound = Bits 3 }); End ]
      ; peer = rx_bits [ false; false; false; false ]
      }
  in
  [%expect {|
     0: push 0
    20: ev>66
    21: X act0
    |}]

(* DATA of 20 bits with ~bits:4 (MSB first: bits 19..16, r3's low four):
   r3 at the 4th read (28) = the item's completion, r2 zero-tagged. A
   START whose first item has no bits (count 0) completes as it becomes
   current, all its words tagged (E = S). *)
let%expect_test "data: words, partial count, zero tags" =
  let rf, _, _ =
    run { sc0 with rf = [ (2, 0xFFFF); (3, 0xFFFF) ]; prog = [ it ~st:recv (data ~count:(Fixed 4) 2 20); End ]; peer = rx_bits [ true; false; true; true ] }
  in
  print_rf rf [ 2; 3 ];
  let _ = run { sc0 with rf = [ (2, 1); (3, 1) ]; prog = [ it ~st:recv (data ~count:(Fixed 0) 2 32); End ] } in
  [%expect {|
      0: push 0
     28: r3=b tag 2+1
     29: X act0
    r2=0 r3=b
      0: push 0 tag 2+2
      1: X
    |}]

(* A cut at 30 (in word 1): the take rewinds in the cut cycle, tx (0)
   releases at 31 (idle high), the end acts there. *)
let%expect_test "cut: rewind, release at t+1" =
  let _ = run { sc0 with chans = [ (0, [ 0x81; 0x42 ]) ]; prog = [ it ~st:send (stream 0 2); End ]; cut_at = Some 30 } in
  [%expect {|
     0: push 0 p0=1
     1: ~rel take ch0
     8: p0=0
    30: rewind ch0
    31: X p0=- rel act0
    |}]

(* monitored (H_MON 60), period 16, read at 10 + 3 (read back): sent 1 1;
   the peer pulls the bus low in bit 1 (wire 17 ..): the read at 29
   differs: the mon event; tx releases at the next change (32). *)
let%expect_test "monitored: a difference is a mon event" =
  let line = { line0 with timing = Period { smp = `L1; sjw = 0 }; l0 = 16; l1 = 10 } in
  let _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; ctxs = [ (0, { ctx0 with mon = true; h_mon = Some 60 }) ]
      ; rf = [ (0, 0x3) ]
      ; prog = [ it ~st:send (data 0 2); End ]
      ; bus = [ (1, 0) ]
      ; peer = on_pin 1 (fun t -> if t >= 17 && t < 33 then Some false else None)
      }
  in
  [%expect {|
     0: push 0 p0=1
     1: ~rel
    29: ev>60
    30: act0
    32: X p0=- rel
    |}]

(* Manchester receive, period 8: bits 0 (high, low) and 1 (low, high)
   from idle high: the first transition (wire 14, seen 16) is bit 0's
   middle; its bit is the level a quarter bit later (18: low, 0); the next
   transition at least 3/4 bit on (wire 22, seen 24): bit 1 read at 26
   (high). *)
let%expect_test "manchester: receive" =
  let line = { line0 with timing = Period { smp = `Three_quarters; sjw = 0 }; coding = Manchester } in
  let rf, _, _ =
    run
      { sc0 with
        lines = [ (0, line) ]
      ; prog = [ it ~hs:true ~st:recv (data 1 2); End ]
      ; peer = on_pin 1 (fun t -> if t >= 14 && t < 22 then Some false else None)
      }
  in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0
     26: hs r1=1
     27: X act0
    r1=1
    |}]

(* Resync (SJW 2), period 16, read at 10: a fresh receive's grid starts at
   S (0), as the interpreter's (dsl/interp: period_bit): bit 0 reads 1 at
   10 (wire 8). The fall seen at 12 (wire 10), after that recessive read
   and 4 before the change at 16, shortens bit 0 by min(4, 2) = 2: changes
   at 14, 30, 46, reads at 24 (0), 40 (1). The fall seen at 48, 2 after
   bit 3's change and before its read, lengthens it by 2: its read at 58
   (0); r1 = 1010 written there. *)
let%expect_test "period: resync" =
  let line = { line0 with timing = Period { smp = `L1; sjw = 2 }; l0 = 16; l1 = 10 } in
  let peer t = if t >= 10 && t < 26 then Some false else if t >= 46 && t < 62 then Some false else None in
  let rf, _, _ = run { sc0 with lines = [ (0, line) ]; prog = [ it ~hs:true ~st:recv (data 1 4); End ]; peer = on_pin 1 peer } in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0
     58: hs r1=a
     59: X act0
    r1=a
    |}]

(* clocked_by SPI mode 1 (Fall, change on the rise, t_hold 1): an earlier
   frame's rise (wire 2, seen 4) left high, the clock is low at S (20):
   the first bit waits for the next rise (seen 32): change at 33; fall
   seen 36 (read), rise 40 (change 41), fall 44 (the last read). No change
   edge follows: tx releases as the end reaches S2 (45). *)
let%expect_test "clocked_by: spi mode 1, release at S2" =
  let line = { line0 with timing = Clocked_by { fall = true; hold = 1 }; ck = Some 2; idle = Low } in
  let peer q t = if q = 2 then Some ((t >= 2 && t < 6) || (t >= 30 && t < 34) || (t >= 38 && t < 42)) else None in
  let _ = run { sc0 with lines = [ (0, line) ]; rf = [ (0, 0x2) ]; prog = [ Run 20; it ~hs:true ~st:send (data 0 2); End ]; peer } in
  [%expect {|
    20: push 1
    33: p0=1
    34: ~rel
    41: p0=0
    44: hs
    45: X p0=- rel act0
    |}]

(* pulses receive (the same symbols, rx pin 1, idle low): a fresh receive
   waits for a change to the first level (high). The peer sends 1 at 10
   (high 10..14, low 15, 16) and 0 at 17 (high 17, 18, low from 19), seen
   2 later: the rise seen at 12 reads at 12 + 2 = 14 (high: 1); the next
   rise, seen at 19 (the shorter symbol, 7, on), reads at 21 (low: 0); the
   item completes there, r1 = 10b; the end acts at 22. *)
let%expect_test "pulses: receive" =
  let line = { line0 with timing = Pulses { zero = ((High, 2), (Low, 5)); one = ((High, 5), (Low, 2)) }; idle = Low; l0 = 0 } in
  let peer q t = if q = 1 then Some ((t >= 10 && t < 15) || (t >= 17 && t < 19)) else None in
  let rf, _, _ = run { sc0 with lines = [ (0, line) ]; prog = [ it ~hs:true ~st:recv (data 1 2); End ]; peer } in
  print_rf rf [ 1 ];
  [%expect {|
      0: push 0
     21: hs r1=2
     22: X act0
    r1=2
    |}]

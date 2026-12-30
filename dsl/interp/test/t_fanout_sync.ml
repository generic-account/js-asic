(* Board tests: fanout boards with a clock (biss, hdlc, i2s, jtag, mdio;
   qspi and sd are in t_fanout_lanes, ps2 in t_fanout_pulse), each against a behavioural model of the other side
   written here (a peer of a clock the chip drives: Harness.peer, a copy
   per side in the e2e). A model runs before each cycle and sees every net's level
   of the cycle before; what it drives is on its net from this cycle on, so
   it answers an edge on the wire 1 cycle later. Expected values come from
   the standard each protocol cites (in the comments). *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

(* ---------------- Models ---------------- *)

(* lvl, pin, watch, sim, sim_for, peer: Harness *)

let busy c inst = I.status c inst = I.Busy
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let diffs l = match l with [] -> [] | x :: r -> fst (List.fold_left (fun (acc, p) y -> (acc @ [ y - p ], y)) ([], x) r)
let uniq l = List.sort_uniq compare l
let between lo hi l = List.filter (fun c -> c >= lo && c < hi) l
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let lsb_bits n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let of_msb l = List.fold_left (fun a b -> (a lsl 1) lor if b then 1 else 0) 0 l
let of_lsb l = List.fold_right (fun b a -> (a lsl 1) lor if b then 1 else 0) l 0

(* ---------------- MDIO (IEEE 802.3 clause 22) ---------------- *)

(* A PHY at [addr] (22.2.4.5): it samples MDIO on each MDC rise; after
   PRE and ST (01) it takes OP, PHYAD, REGAD; on a read it drives TA's
   second bit (0) and DATA, each just after a rise (22.3.4: 0..300 ns), and
   lets go after the rise that reads D0. [on_read reg] counts reads. *)
type phy = { regs : int array; mutable bmsr_reads : int (* reads of register 1 *); mutable ready_on : int (* BMSR's bit 5 set at this read (0: never) *) }

let mdio_phy ~addr (p : phy) (w : world) =
  let regs = p.regs in
  let on_read r = if r = 1 then (p.bmsr_reads <- p.bmsr_reads + 1; if p.bmsr_reads = p.ready_on then regs.(1) <- regs.(1) lor 0x20) in
  let out = w.pin "mdio" and mdc = watch w "mdc" in
  let hist = ref 0 and st = ref `Idle and n = ref 0 and hdr = ref 0 and data = ref 0 in
  fun () ->
    let _, rose, _ = mdc () in
    if rose then (
      let b = if w.lvl "mdio" then 1 else 0 in
      match !st with
      | `Idle ->
          hist := ((!hist lsl 1) lor b) land 7;
          if !hist = 0b101 then (st := `Hdr; n := 0; hdr := 0)
      | `Hdr ->
          hdr := (!hdr lsl 1) lor b;
          incr n;
          if !n = 12 then (
            let op = !hdr lsr 10 and phy = (!hdr lsr 5) land 31 and reg = !hdr land 31 in
            hist := 0;
            if phy <> addr then st := `Idle
            else if op = 0b10 then (on_read reg; data := regs.(reg); st := `Ta reg)
            else if op = 0b01 then (n := 0; data := 0; st := `Wr reg)
            else st := `Idle)
      | `Ta _ ->
          out := Some false;
          n := 16;
          st := `Rd
      | `Rd ->
          if !n > 0 then (
            out := Some ((!data lsr (!n - 1)) land 1 = 1);
            decr n)
          else (out := None; st := `Idle)
      | `Wr reg ->
          data := (!data lsl 1) lor b;
          incr n;
          if !n = 18 then (
            if !data lsr 16 = 0b10 then regs.(reg) <- !data land 0xFFFF;
            st := `Idle))

(* MDC: 200 ns low, 200 ns high (12 + 12 cycles; 22.3.4: each at least
   160 ns, the period at least 400 ns). The controller changes MDIO
   t_hold (20 ns, 2 cycles) after it issues MDC's fall: on the wire 2
   cycles after the fall, 10 cycles (167 ns) before the rise, so set up
   and held well over 10 ns (22.3.4). A frame is 65 clocks: PRE 32, ST 2,
   OP 2, PHYAD 5, REGAD 5, TA 2, DATA 16, IDLE 1. *)
let mdio () =
  print_endline "mdio: write, read back, absent PHY, poll (PHY model)";
  let bn = bench [ Proto.ir Mdio.mdio_board ] [ ("mdc", [ (0, uo 0) ]); ("mdio", [ (0, uio 0) ]) ] in
  let c = chip bn 0 and m = "mdio_controller" in
  let model =
    peer bn (fun w ->
        let p = { regs = Array.make 32 0; bmsr_reads = 0; ready_on = 3 } in
        p.regs.(1) <- 0x7809;
        (p, mdio_phy ~addr:3 p w))
  in
  let p = model.mine and phy = model.tick in
  let regs = p.regs in
  let transact name params =
    List.iter (fun (n, w, v) -> I.write c m n (bits w v)) params;
    I.start c m name;
    step bn;
    let from = bn.now in
    sim bn ~until:(fun () -> not (busy c m)) phy;
    from
  in
  let t0 = transact "write" [ ("phy", 5, 3); ("register", 5, 4); ("wdata", 16, 0xBEEF); ("no_preamble", 1, 0) ] in
  check_eq "write: done" show_status I.Done (I.status c m);
  check_eq "PHY register 4" show_hex 0xBEEF regs.(4);
  let mdc = edges_from bn "mdc" t0 and md = edges_from bn "mdio" t0 in
  check_eq "write: 65 MDC rises" show_int 65 (List.length (rises mdc));
  check_eq "MDC half periods (12 cycles = 200 ns)" show_ints [ 12 ] (uniq (diffs (List.map fst mdc)));
  let fall_wire = falls mdc in
  check "write: every MDIO edge 2 cycles after an MDC fall (t_hold 20 ns)"
    (md <> [] && List.for_all (fun (e, _) -> List.mem (e - 2) fall_wire || e < List.hd fall_wire) md);
  let t1 = transact "read" [] in
  check_eq "read: done" show_status I.Done (I.status c m);
  check_eq "read: value" show_hex 0xBEEF (int (I.read c m "value"));
  check_eq "read: 65 MDC rises" show_int 65 (List.length (rises (edges_from bn "mdc" t1)));
  ignore (transact "read" [ ("phy", 5, 7) ]);
  check_eq "absent PHY: No_response" show_status (I.Failed 0) (I.status c m);
  ignore
    (transact "poll"
       [ ("phy", 5, 3); ("register", 5, 1); ("mask", 16, 0x20); ("want", 16, 0x20); ("interval", 24, 500); ("tries", 8, 5) ]);
  check_eq "poll: done" show_status I.Done (I.status c m);
  check_eq "poll: BMSR reads" show_int 3 p.bmsr_reads;
  check_eq "poll: value" show_hex 0x7829 (int (I.read c m "value"));
  (* the bench's copy only: the other copies may still be in the first
     poll (their side runs late: stretch), and the second poll times out
     on bit 2 either way *)
  p.bmsr_reads <- 0;
  regs.(1) <- 0x7809;
  ignore (transact "poll" [ ("mask", 16, 0x04); ("want", 16, 0x04); ("tries", 8, 2) ]);
  check_eq "poll: timeout after 1 + 2 reads" show_status (I.Failed 1) (I.status c m);
  check_eq "poll: reads" show_int 3 p.bmsr_reads

(* r4-tvfix (bug L, docs/verification.md): a read with no PHY fails at
   the TA bit's end: MDC's last high half is a full 12 cycles (the barrel
   aborted at the TA read, cutting it to 8), and no data bit is clocked *)
let mdio_absent () =
  print_endline "mdio_absent: a read with no PHY (TA high) fails at the TA bit's end";
  let bn = bench [ Proto.ir Mdio.mdio_board ] [ ("mdc", [ (0, uo 0) ]); ("mdio", [ (0, uio 0) ]) ] in
  let c = chip bn 0 and m = "mdio_controller" in
  List.iter (fun (n, w, v) -> I.write c m n (bits w v)) [ ("phy", 5, 7); ("register", 5, 1); ("no_preamble", 1, 1) ];
  I.start c m "read";
  step bn;
  let t0 = bn.now in
  sim bn ~until:(fun () -> not (busy c m)) (fun () -> ());
  sim_for bn 200 (fun () -> ());
  check_eq "absent PHY: No_response" show_status (I.Failed 0) (I.status c m);
  let mdc = edges_from bn "mdc" t0 in
  check_eq "16 MDC rises (ST OP PHYAD REGAD TA)" show_int 16 (List.length (rises mdc));
  check_eq "MDC half periods (12 cycles), the last one too" show_ints [ 12 ] (uniq (diffs (List.map fst mdc)))

(* ---------------- JTAG (IEEE 1149.1) ---------------- *)

type tap =
  | Tlr | Rti | Sel_dr | Cap_dr | Sh_dr | Ex1_dr | Pause_dr | Ex2_dr | Upd_dr
  | Sel_ir | Cap_ir | Sh_ir | Ex1_ir | Pause_ir | Ex2_ir | Upd_ir

(* Figure 6-1: the state after a TCK rise with TMS. *)
let tap_next s tms =
  match s, tms with
  | Tlr, true -> Tlr | Tlr, false -> Rti
  | Rti, true -> Sel_dr | Rti, false -> Rti
  | Sel_dr, true -> Sel_ir | Sel_dr, false -> Cap_dr
  | (Cap_dr | Sh_dr), true -> Ex1_dr | (Cap_dr | Sh_dr), false -> Sh_dr
  | Ex1_dr, true -> Upd_dr | Ex1_dr, false -> Pause_dr
  | Pause_dr, true -> Ex2_dr | Pause_dr, false -> Pause_dr
  | Ex2_dr, true -> Upd_dr | Ex2_dr, false -> Sh_dr
  | (Upd_dr | Upd_ir), true -> Sel_dr | (Upd_dr | Upd_ir), false -> Rti
  | Sel_ir, true -> Tlr | Sel_ir, false -> Cap_ir
  | (Cap_ir | Sh_ir), true -> Ex1_ir | (Cap_ir | Sh_ir), false -> Sh_ir
  | Ex1_ir, true -> Upd_ir | Ex1_ir, false -> Pause_ir
  | Pause_ir, true -> Ex2_ir | Pause_ir, false -> Pause_ir
  | Ex2_ir, true -> Upd_ir | Ex2_ir, false -> Sh_ir

(* A TAP with a 4-bit IR (capture 0101: 01 nearest TDO, 7.1.1), IDCODE
   (0001, 32 bits), USER (1000, 13 bits) and BYPASS (1111). Capture and
   shift on the rise, update on the fall in Update-xR, TDO from the fall
   (4.5); TRST* low resets it (6.1.1.1). *)
type tap_model = {
  mutable st : tap;
  mutable ir : int;
  mutable ir_sr : int;
  mutable dr_sr : int;
  mutable user : int;
  mutable rises_ : int;
}

let tap_model ~idcode ~stuck (w : world) =
  let m = { st = Tlr; ir = 1; ir_sr = 0; dr_sr = 0; user = 0x0123; rises_ = 0 } in
  let tdo = w.pin "tdo" and tck = watch w "tck" in
  let dr_len () = match m.ir with 1 -> 32 | 8 -> 13 | _ -> 1 in
  let tick () =
    let _, rose, fell = tck () in
    if not (w.lvl "trst") then m.st <- Tlr;
    if rose then (
      m.rises_ <- m.rises_ + 1;
      let tdi = if w.lvl "tdi" then 1 else 0 in
      (match m.st with
      | Cap_ir -> m.ir_sr <- 0b0101
      | Cap_dr -> m.dr_sr <- (match m.ir with 1 -> idcode | 8 -> m.user | _ -> 0)
      | Sh_ir -> m.ir_sr <- (m.ir_sr lsr 1) lor (tdi lsl 3)
      | Sh_dr -> m.dr_sr <- (m.dr_sr lsr 1) lor (tdi lsl (dr_len () - 1))
      | _ -> ());
      m.st <- tap_next m.st (w.lvl "tms");
      if m.st = Tlr then m.ir <- 1);
    if fell then (
      (match m.st with Upd_ir -> m.ir <- m.ir_sr | Upd_dr -> if m.ir = 8 then m.user <- m.dr_sr | _ -> ());
      tdo := Some (stuck || match m.st with Sh_ir -> m.ir_sr land 1 = 1 | Sh_dr -> m.dr_sr land 1 = 1 | _ -> true))
  in
  (m, tick)

(* TCK: half_period 6, so 6 cycles low and 6 high (t_high at least 5).
   TMS and TDI change t_hold (2 cycles) after TCK's fall is issued: on the
   wire 2 cycles after the fall, 4 before the rise that reads them. *)
let jtag () =
  print_endline "jtag: reset, IR scan (IDCODE), DR scans of 32 and 13 bits, run_test, bad capture (TAP model)";
  let bn =
    bench [ Proto.ir Jtag.jtag_board ]
      [ ("tck", [ (0, uo 0) ]); ("tms", [ (0, uo 1) ]); ("tdi", [ (0, uo 2) ]); ("tdo", [ (0, ui 0) ]); ("trst", [ (0, uio 0) ]) ]
  in
  let c = chip bn 0 and h = "jtag_host" in
  let model = peer bn (tap_model ~idcode:0x4BA00477 ~stuck:false) in
  let m = model.mine and tap = model.tick in
  I.write c h "half_period" (bits 8 6);
  let transact name ?(push = []) params =
    List.iter (fun (n, w, v) -> I.write c h n (bits w v)) params;
    List.iter (fun v -> ignore (I.push c h "tdi_bytes" (bits 8 v))) push;
    I.start c h name;
    step bn;
    let from = bn.now in
    sim bn ~until:(fun () -> not (busy c h)) tap;
    from
  in
  each model (fun m -> m.st <- Sh_dr) (* anywhere *);
  let t0 = transact "reset" [] in
  check_eq "reset: done" show_status I.Done (I.status c h);
  check "reset: TAP in Run-Test/Idle" (m.st = Rti);
  (* drive low (a run step), hold 1 us: S..S+59, drive released (1 cycle):
     the release lands at the next hold's S, 61 cycles after the low *)
  check_eq "TRST* low for 1 us + the drive step (61 cycles)" show_ints [ 61 ] (diffs (List.map fst (edges_from bn "trst" t0)));
  let t1 = transact "scan_ir" ~push:[ 0x01 ] [ ("length", 16, 4) ] in
  check_eq "scan_ir: done" show_status I.Done (I.status c h);
  check_eq "IR captured 0101" show_hexes [ 0x5 ] (drain c h "tdo_bytes");
  check_eq "IR = IDCODE" show_int 1 m.ir;
  check "back in Run-Test/Idle" (m.st = Rti);
  run bn 10;
  let tck = edges_from bn "tck" t1 and tms = edges_from bn "tms" t1 and tdi = edges_from bn "tdi" t1 in
  (* 4 TMS clocks, 4 scan clocks, 2 TMS clocks; e.g. TCK 204^ 210v ..,
     TMS 200^ 224v 292^ 329v, TDI 271v 307^ (its release: the change of
     the bit that would follow, t_hold after its first edge, 305) *)
  check_eq "scan_ir: 10 TCK rises" show_int 10 (List.length (rises tck));
  let fl = falls tck and r = rises tck in
  let r0 = List.hd r in
  check "TCK: 6 high, 6 low within a send" (List.for_all (fun x -> List.mem (x + 6) fl) r);
  check "TDI edges 2 cycles after a TCK fall (t_hold)" (List.for_all (fun (e, _) -> List.mem (e - 2) fl) tdi);
  (* TMS: the first walk bit changes 4 cycles before the first rise; the
     drive of TMS between the last two scan sends lands as the second
     continues the grid, in TCK's high phase (jtag.ml: final_byte); every
     TMS and TDI edge is at least 2 cycles from every rise (set up and
     held around the rise that samples it, 1149.1 4.3) *)
  check "TMS, TDI: no edge within 2 cycles of a TCK rise"
    (List.for_all (fun (e, _) -> List.for_all (fun x -> abs (e - x) > 2) r) (tms @ tdi));
  check_eq "TMS" show_edges [ (r0 - 4, true) ] (List.filteri (fun i _ -> i = 0) tms);
  ignore (transact "scan_dr" ~push:[ 0; 0; 0; 0 ] [ ("length", 16, 32) ]);
  check_eq "scan_dr: done" show_status I.Done (I.status c h);
  check_eq "IDCODE, LSB first" show_hexes [ 0x77; 0x04; 0xA0; 0x4B ] (drain c h "tdo_bytes");
  ignore (transact "scan_ir" ~push:[ 0x08 ] [ ("length", 16, 4) ]);
  check_eq "IR = USER" show_int 8 m.ir;
  ignore (drain c h "tdo_bytes");
  ignore (transact "scan_dr" ~push:[ 0xBC; 0x1A ] [ ("length", 16, 13) ]);
  check_eq "13-bit DR: old value out (last byte's 5 bits low)" show_hexes [ 0x23; 0x01 ] (drain c h "tdo_bytes");
  check_eq "13-bit DR: updated" show_hex 0x1ABC m.user;
  let n0 = m.rises_ in
  ignore (transact "run_test" [ ("run_clocks", 16, 10) ]);
  check_eq "run_test: 10 clocks in Run-Test/Idle" show_int 10 (m.rises_ - n0);
  check "run_test: still in Run-Test/Idle" (m.st = Rti)

let jtag_stuck () =
  print_endline "jtag: TDO stuck high: Bad_ir_capture";
  let bn =
    bench [ Proto.ir Jtag.jtag_board ]
      [ ("tck", [ (0, uo 0) ]); ("tms", [ (0, uo 1) ]); ("tdi", [ (0, uo 2) ]); ("tdo", [ (0, ui 0) ]); ("trst", [ (0, uio 0) ]) ]
  in
  let c = chip bn 0 and h = "jtag_host" in
  let tap = (peer bn (tap_model ~idcode:0 ~stuck:true)).tick in
  I.write c h "half_period" (bits 8 6);
  I.write c h "length" (bits 16 4);
  ignore (I.push c h "tdi_bytes" (bits 8 0xF));
  I.start c h "scan_ir";
  sim bn ~until:(fun () -> bn.now > 2 && not (busy c h)) tap;
  check_eq "Bad_ir_capture" show_status (I.Failed 1) (I.status c h);
  check_eq "TDO read: 1111" show_hexes [ 0xF ] (drain c h "tdo_bytes")

(* ---------------- HDLC (ISO/IEC 13239, X.25 2.2) ---------------- *)

(* The FCS (2.2.7) as CRC-16/X-25 is usually written: bits LSB first,
   reflected poly 0x8408, preset ones, complemented; sent low byte first. *)
let x25 bytes =
  let crc =
    List.fold_left
      (fun c b ->
        let c = ref (c lxor b) in
        for _ = 1 to 8 do
          c := if !c land 1 = 1 then (!c lsr 1) lxor 0x8408 else !c lsr 1
        done;
        !c)
      0xFFFF bytes
  in
  crc lxor 0xFFFF

(* A receiver written from 2.2: a 0 after five 1s is dropped (2.2.5); 0
   and six 1s and 0 is a flag (2.2.11); seven 1s abort (2.2.10). Frames
   (between flags, at least a byte) as bytes, LSB first, and `Abort. *)
let deframe bits =
  let frames = ref [] and cur = ref [] and ones = ref 0 and in_frame = ref false in
  let flush () =
    let b = List.rev !cur in
    let n = List.length b in
    (* the flag's 0 and six 1s have gone into [cur]: drop 7 *)
    let b = List.filteri (fun i _ -> i < n - 7) b in
    if List.length b >= 8 then
      frames := `Frame (List.init (List.length b / 8) (fun k -> of_lsb (List.filteri (fun i _ -> i / 8 = k) b))) :: !frames;
    cur := []
  in
  List.iter
    (fun b ->
      if b then (
        incr ones;
        cur := true :: !cur;
        if !ones = 7 && !in_frame then (frames := `Abort :: !frames; in_frame := false; cur := []))
      else (
        if !ones = 6 then (if !in_frame then flush () else cur := []; in_frame := true)
        else if !ones = 5 then () (* inserted *)
        else cur := false :: !cur;
        ones := 0))
    bits;
  List.rev !frames

(* The DCE's clock, both TxC and RxC: 40 cycles a bit (1.5 MHz; the lines
   take 2 MHz), 20 low and 20 high. TxD is looped to RxD. The transmitter
   changes TxD where it sees TxC fall (t_hold 0): on the wire 3 cycles
   after the fall (2 to see it, 1 to drive), 17 before the rise that the
   receiver and the decoder here read.
   e2e (r5 W7f): the core reference wins. The host's pacing is not what
   differs: the closed-loop reference gets each push when the RTL's host
   made it (2231.. 3617 for frame 1, not the bench's 2000), and both
   references agree with the RTL on every host value. The old program's
   first bit changes TxD at once (cycle 2, checked below on the bench's
   interpreter); the core transmitter sends a raw 1 first (W7d), so its
   first flag starts at a TxC fall, one bit (40 cycles) later, and the
   RTL follows the core: E2E_REF=old sees every edge 40 late and FAILs
   at the comparison's cut (16803 vs the RTL's 16843, past it). *)
let hdlc () =
  print_endline "hdlc: frames with zero insertion and an abort, transmitter looped to receiver";
  check_eq "x25 check value (\"123456789\")" show_hex 0x906E (x25 (List.init 9 (fun i -> Char.code "123456789".[i])));
  let bn = bench [ Proto.ir Hdlc.hdlc_board ] [ ("clk", [ (0, ui 0); (0, ui 1) ]); ("data", [ (0, uo 0); (0, ui 2) ]) ] in
  let c = chip bn 0 and tx = "hdlc_transmitter" and rx = "hdlc_receiver" in
  let clk = pin bn "clk" and sampled = ref [] and data_edges = ref [] in
  let w = watch (bench_world bn 0) "clk" in
  let clock () =
    clk := Some (bn.now / 20 mod 2 = 1);
    let _, rose, _ = w () in
    if rose then sampled := lvl bn "data" :: !sampled
  in
  ignore data_edges;
  let frame1 = [ 0xFF; 0x03; 0x7E; 0x3F; 0xF8; 0x00 ] in
  I.start c tx "transmit";
  I.start c rx "receive_frames";
  sim_for bn 2000 clock (* idle flags *);
  let send bytes =
    List.iter (fun v -> ignore (I.push c tx "tx_bytes" (bits 8 v))) bytes;
    ignore (I.push c tx "tx_length" (bits 16 (List.length bytes)))
  in
  send frame1;
  sim bn ~limit:200_000 ~until:(fun () -> I.level c rx "rx_status" > 0) clock;
  let fcs = x25 frame1 in
  let want = frame1 @ [ fcs land 0xFF; fcs lsr 8 ] in
  check_eq "frame 1: bytes and FCS (low byte first)" show_hexes want (drain c rx "rx_bytes");
  check_eq "frame 1: status good, 8 bytes" show_hexes [ 8 ] (drain c rx "rx_status");
  (* frame 2: 40 bytes, aborted from the host after 10 bytes are through *)
  let frame2 = List.init 40 (fun i -> (i * 37) land 0xFF) in
  send frame2;
  sim bn ~limit:400_000 ~until:(fun () -> I.level c rx "rx_bytes" >= 10) clock;
  ignore (I.push c tx "abort_request" (bits 1 1));
  sim bn ~limit:400_000 ~until:(fun () -> I.level c rx "rx_status" > 0) clock;
  let got = drain c rx "rx_bytes" in
  check "frame 2: the bytes before the abort" (List.length got >= 10 && got = List.filteri (fun i _ -> i < List.length got) frame2);
  check_eq "frame 2: status aborted (3) with its count" show_hexes [ (3 lsl 16) lor List.length got ] (drain c rx "rx_status");
  sim_for bn 2000 clock;
  check_eq "frame 2: its bytes dropped from tx_bytes" show_int 0 (I.level c tx "tx_bytes");
  (* frame 3 after the abort; a 1-byte frame is short (2.2.9): status 2 *)
  let frame3 = [ 0x12; 0x34; 0x56 ] in
  send frame3;
  sim bn ~limit:200_000 ~until:(fun () -> I.level c rx "rx_status" > 0) clock;
  let fcs3 = x25 frame3 in
  check_eq "frame 3: bytes and FCS" show_hexes (frame3 @ [ fcs3 land 0xFF; fcs3 lsr 8 ]) (drain c rx "rx_bytes");
  check_eq "frame 3: good" show_hexes [ 5 ] (drain c rx "rx_status");
  send [ 0x99; 0x98 ];
  sim bn ~limit:200_000 ~until:(fun () -> I.level c rx "rx_status" > 0) clock;
  ignore (drain c rx "rx_bytes");
  check_eq "2 bytes + FCS = 4: good (32 bits between flags, 2.2.9)" show_hexes [ 4 ] (drain c rx "rx_status");
  sim_for bn 400 clock;
  (* the wire, decoded independently *)
  let fr = deframe (List.rev !sampled) in
  let show = function `Abort -> "abort" | `Frame l -> show_hexes l in
  check_eq "wire: frames, zero insertion removed" (fun l -> String.concat " " (List.map show l))
    [ `Frame want; `Abort; `Frame (frame3 @ [ fcs3 land 0xFF; fcs3 lsr 8 ]);
      `Frame ([ 0x99; 0x98 ] @ let f = x25 [ 0x99; 0x98 ] in [ f land 0xFF; f lsr 8 ]) ]
    fr;
  let fl = falls (edges bn "clk") in
  (* but two: the first bit of a fresh send changes at once (issued at 1,
     no change edge before it: proto.mli clocked_by), and the abort's ~on
     cuts the frame, releasing TxD (high) at once, not at a fall *)
  let odd = List.filter (fun (e, _) -> not (List.mem (e - 3) fl)) (edges bn "data") in
  check_eq "TxD edges 3 cycles after a TxC fall, but the first and the cut" show_int 2 (List.length odd);
  check_eq "the first" show_edges [ (2, false) ] (List.filteri (fun i _ -> i = 0) odd);
  check_eq "transmitter serving" show_status I.Busy (I.status c tx)

(* ---------------- SSI and BiSS C ---------------- *)

(* BiSS C CRC6: x^6 + x + 1 (0x43), start 0, over the data MSB first, sent
   inverted. *)
let crc6 bits = List.fold_left (fun r b -> let f = b <> ((r lsr 5) land 1 = 1) in ((r lsl 1) lxor if f then 0x03 else 0) land 0x3F) 0 bits

type enc = {
  mutable p : int;
  mutable gray_ : bool;
  mutable ack : int;
  mutable never : bool; (* never answers *)
  mutable ne : bool;
  mutable nw : bool;
  mutable bad_crc : bool;
  mutable frames : int;
  mutable held_low : bool; (* SLO held low (the encoder in its monoflop time) *)
  mutable mark : int; (* a frame count the test counts from *)
}

let enc0 = { p = 0; gray_ = false; ack = 0; never = false; ne = true; nw = true; bad_crc = false; frames = 0; held_low = false; mark = 0 }

(* The encoder: SLO high when ready. The first MA fall latches the
   position. SSI: a bit on each rise from the first, MSB first, then low.
   BiSS C: SLO stays high at the first rise, then from the second: Ack
   ([ack] lows), Start, CDS (0), position, nE, nW, ~CRC6, then low. Then
   low until MA has been high for t_m (or the BiSS timeout) = 20 us. *)
let encoder ~biss ~nbits e0 (w : world) =
  let e = { e0 with frames = 0 } in
  let slo = w.pin "slo" and ma = watch w "ma" in
  let st = ref `Idle and high_for = ref 0 in
  slo := Some true;
  e, fun () ->
    let lv, rose, fell = ma () in
    if e.held_low then slo := Some false else
    match !st with
    | `Idle ->
        if fell then (
          e.frames <- e.frames + 1;
          let v = if e.gray_ then e.p lxor (e.p lsr 1) else e.p in
          let pos = msb_bits nbits v in
          st :=
            `Shift
              (if not biss then pos
               else if e.never then List.init 1000 (fun i -> i = 0)
               else
                 let data = pos @ [ e.ne; e.nw ] in
                 let c = crc6 data lxor 0x3F lxor if e.bad_crc then 1 else 0 in
                 (true :: List.init e.ack (fun _ -> false)) @ [ true; false ] @ data @ msb_bits 6 c))
    | `Shift l ->
        (* MA high for 20 us mid-frame: the master gave up; back to ready *)
        high_for := if lv && not rose then !high_for + 1 else 0;
        if !high_for >= 1200 then (slo := Some true; st := `Idle)
        else if rose then (
          match l with
          | b :: rest ->
              slo := Some b;
              st := `Shift rest
          | [] ->
              slo := Some false;
              high_for := 0;
              st := `Mono)
    | `Mono ->
        high_for := if lv then !high_for + 1 else 0;
        if !high_for >= 1200 then (slo := Some true; st := `Idle)

(* MA: ma_half 30, so 30 high and 30 low (1 MHz). Sampled on the fall:
   SSI reads the first fall (ready: 1), 13 bits, the 0 after the LSB:
   15 falls; the encoder changes SLO a cycle after each rise on the wire,
   30 before the fall that reads it. *)
let ssi () =
  print_endline "biss board: SSI, binary and Gray (encoder model)";
  let bn = bench [ Proto.ir Biss.encoder_board ] [ ("ma", [ (0, uo 0) ]); ("slo", [ (0, ui 0) ]) ] in
  let c = chip bn 0 and m = "encoder_master" in
  let model = peer bn (encoder ~biss:false ~nbits:13 { enc0 with p = 0x1ABC }) in
  let enc = model.tick in
  I.write c m "ma_half" (bits 9 30);
  I.write c m "position_bits" (bits 6 13);
  I.write c m "gray" (bits 1 0);
  I.start c m "read_ssi";
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) enc;
  check_eq "SSI: done" show_status I.Done (I.status c m);
  check_eq "SSI: position" show_hex 0x1ABC (int (I.read c m "position"));
  let ma = edges bn "ma" in
  check_eq "SSI: 15 MA falls" show_int 15 (List.length (falls ma));
  check_eq "SSI: MA half periods 30 (1 MHz)" show_ints [ 30 ] (uniq (diffs (List.map fst ma)));
  sim_for bn 1300 enc;
  check "SSI: MA idles high after the frame (released at the next bit's first edge)" (lvl bn "ma");
  check "SLO high again t_m after the frame" (lvl bn "slo");
  each model (fun e ->
      e.p <- 0x0F0F;
      e.gray_ <- true);
  I.write c m "gray" (bits 1 1);
  I.start c m "read_ssi";
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) enc;
  check_eq "SSI Gray: position" show_hex 0x0F0F (int (I.read c m "position"));
  (* an encoder still in its monoflop time: Busy *)
  I.start c m "read_ssi";
  step bn;
  each model (fun e -> e.held_low <- true);
  sim bn ~until:(fun () -> not (busy c m)) enc;
  check_eq "SSI: SLO low (not ready): Busy" show_status (I.Failed 0) (I.status c m)

let biss () =
  print_endline "biss board: BiSS C single frames and polling (encoder model)";
  let bn = bench [ Proto.ir Biss.encoder_board ] [ ("ma", [ (0, uo 0) ]); ("slo", [ (0, ui 0) ]) ] in
  let c = chip bn 0 and m = "encoder_master" in
  let model = peer bn (encoder ~biss:true ~nbits:13 { enc0 with p = 0x0123; ack = 3; nw = false }) in
  let enc = model.tick in
  I.write c m "ma_half" (bits 9 12);
  I.write c m "position_bits" (bits 6 13);
  I.write c m "max_ack" (bits 8 10);
  I.write c m "interval" (bits 16 600);
  (* the host leaves the slave its timeout (20 us) between transactions:
     see biss_race *)
  let read () =
    sim_for bn 1500 enc;
    I.start c m "read_biss";
    step bn;
    sim bn ~until:(fun () -> not (busy c m)) enc
  in
  read ();
  check_eq "BiSS: done" show_status I.Done (I.status c m);
  check_eq "BiSS: position" show_hex 0x0123 (int (I.read c m "position"));
  check_eq "BiSS: warning (nW low)" show_int 1 (int (I.read c m "warning"));
  (* falls: the first (1), the second (1), 3 Ack, Start, CDS, 13, nE, nW, 6 *)
  check_eq "BiSS: MA falls" show_int (2 + 3 + 1 + 1 + 13 + 2 + 6) (List.length (falls (edges bn "ma")));
  each model (fun e -> e.bad_crc <- true);
  read ();
  check_eq "BiSS: bad CRC6: Crc_error" show_status (I.Failed 3) (I.status c m);
  each model (fun e ->
      e.bad_crc <- false;
      e.ne <- false);
  read ();
  check_eq "BiSS: nE low: Encoder_error" show_status (I.Failed 4) (I.status c m);
  each model (fun e ->
      e.ne <- true;
      e.never <- true);
  I.write c m "max_ack" (bits 8 5);
  read ();
  check_eq "BiSS: no Start within max_ack: No_start" show_status (I.Failed 2) (I.status c m);
  each model (fun e -> e.never <- false);
  I.write c m "max_ack" (bits 8 10);
  sim_for bn 70_000 enc (* the stuck encoder's frame runs out *);
  (* polling: three good frames, the position counting up (each copy
     from its own frames) *)
  each model (fun e -> e.mark <- e.frames);
  I.start c m "poll_biss";
  sim bn ~limit:2_000_000
    ~until:(fun () -> I.level c m "samples" >= 3)
    (fun () ->
      enc ();
      each model (fun e -> if e.frames > e.mark && e.frames - e.mark <= 3 then e.p <- 0x0100 + e.frames - e.mark));
  I.stop c m;
  run bn 5;
  (* the first frame latches the position before the test moves it on *)
  check_eq "poll: samples (0, nW, position)" show_hexes
    [ (1 lsl 32) lor 0x123; (1 lsl 32) lor 0x101; (1 lsl 32) lor 0x102 ]
    (drain c m "samples")

(* biss.ml's "the slave's timeout: SLO low, then high" wait does not wait
   for the timeout. The frame's last read is at the last CRC bit's MA fall;
   the steps after it run in MA's low phase; the wait starts once the
   receive releases MA, at the next bit's first edge (the rise), and it
   sees SLO as it was 2 cycles before: still the last CRC bit. The slave
   starts its timeout (SLO low) at that rise, which the master sees 3
   cycles after it issued it. With a last CRC bit of 1, the wait is true
   as it starts. Trace (ma_half 12, position 0x123, nE nW 1 1): the last
   CRC bit's fall on the wire at 762, the release rise at 774, SLO falls
   at 775 (the model, 1 cycle late), the transaction ends at 783 with SLO
   low. So (1) a slave stuck in its timeout is never reported
   (No_timeout), and (2) after a failed frame (Crc_error: the transaction
   ends at the release), a read_biss started at once finds SLO still high
   in [ready] and reads the slave's timeout as its frame: No_start. *)
let biss_race () =
  print_endline "biss board: BiSS C, the timeout wait (protocol race)";
  let bn = bench [ Proto.ir Biss.encoder_board ] [ ("ma", [ (0, uo 0) ]); ("slo", [ (0, ui 0) ]) ] in
  let c = chip bn 0 and m = "encoder_master" in
  check "the frame's last CRC bit is 1" (crc6 (msb_bits 13 0x123 @ [ true; true ]) land 1 = 0);
  let model = peer bn (encoder ~biss:true ~nbits:13 { enc0 with p = 0x0123; ack = 3 }) in
  let tick = model.tick in
  I.write c m "ma_half" (bits 9 12);
  I.write c m "position_bits" (bits 6 13);
  I.write c m "max_ack" (bits 8 10);
  sim_for bn 100 tick;
  I.start c m "read_biss";
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) tick;
  let ended = bn.now in
  check_eq "read: done" show_status I.Done (I.status c m);
  let slo_fall = List.hd (List.rev (falls (edges bn "slo"))) in
  check "BUG (biss.ml): ended with the slave in its timeout (SLO fell at the release, before the end)"
    (slo_fall < ended && not (lvl bn "slo"));
  (* (2): a bad CRC whose last bit is 1, then a read at once *)
  let rec pick p = if crc6 (msb_bits 13 p @ [ true; true ]) land 1 = 1 then p else pick (p + 1) in
  sim_for bn 1500 tick;
  each model (fun e ->
      e.p <- pick 0x200;
      e.bad_crc <- true);
  I.start c m "read_biss";
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) tick;
  check_eq "bad CRC: Crc_error" show_status (I.Failed 3) (I.status c m);
  each model (fun e -> e.bad_crc <- false);
  I.start c m "read_biss";
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) tick;
  check_eq "BUG (biss.ml): a read right after it: No_start" show_status (I.Failed 2) (I.status c m)

(* ---------------- I2S (Philips, June 1996) ---------------- *)

(* A codec as clock master, 64 bits a frame (32-bit slots, 24-bit samples
   MSB first, then 8 zeros), SCK 40 cycles (1.5 MHz): low 20 from each
   fall (at multiples of 40), high 20. On the cycle after each fall it
   puts out bit j of the frame on SD and WS for bit j + 1 (WS changes one
   bit before the MSB: low = left); it reads the chip's SD at each rise.
   It starts at bit 40 (right slot), so WS first falls at bit 63. *)
let i2s_codec bn ~left ~right =
  let sck = pin bn "sck" and ws = pin bn "ws" and sd = pin bn "sd_in" in
  let j = ref 40 and started = ref false and got = ref [] and cur = ref 0 in
  let frame = ref (-1) in
  let sample s f = let l = if s = 0 then left else right in if f >= 0 && f < List.length l then List.nth l f else 0 in
  ws := Some true;
  sd := Some false;
  sck := Some true;
  let tick () =
    let t = bn.now in
    sck := Some (t mod 40 >= 20);
    if t mod 40 = 1 then (
      j := (!j + 1) mod 64;
      if !j = 0 then incr frame;
      let s = !j / 32 and p = !j mod 32 in
      sd := Some (p < 24 && (sample s !frame lsr (23 - p)) land 1 = 1);
      ws := Some ((!j + 1) mod 64 >= 32);
      if !j = 63 then started := true);
    if t mod 40 = 20 && !started then (
      (* a rise: read the chip's bit j *)
      let p = !j mod 32 in
      if p < 24 then cur := (!cur lsl 1) lor if lvl bn "sd_out" then 1 else 0;
      if p = 23 then (got := (!j / 32, !cur) :: !got; cur := 0))
  in
  (tick, fun () -> List.rev !got)

let i2s_slave () =
  print_endline "i2s_slave_board: I2S, 24-bit samples in 32-bit slots, against a codec model";
  let bn =
    bench [ Proto.ir I2s.i2s_slave_board ]
      [ ("sck", [ (0, ui 0) ]); ("ws", [ (0, ui 1) ]); ("sd_in", [ (0, ui 2) ]); ("sd_out", [ (0, uo 0) ]) ]
  in
  let c = chip bn 0 in
  let left = [ 0x123456; 0xABCDEF; 0x800001 ] and right = [ 0x654321; 0x0F0F0F; 0x7FFFFE ] in
  let codec, got = i2s_codec bn ~left ~right in
  List.iter
    (fun inst ->
      I.write c inst "slots" (bits 4 2);
      I.write c inst "tdm" (bits 1 0);
      I.write c inst "padded" (bits 1 1))
    [ "audio_rx"; "audio_tx" ];
  let out = [ 0x111111; 0x222222; 0x333333; 0x444444; 0xA5A5A5; 0x5A5A5A ] in
  List.iter (fun v -> ignore (I.push c "audio_tx" "tx_samples" (bits 24 v))) out;
  I.start c "audio_rx" "receive_audio";
  I.start c "audio_tx" "send_audio";
  (* WS first falls at bit 63: cycle 23 x 40 + 1; then 3 frames of 2560 *)
  sim_for bn (24 * 40 + (3 * 2560) + 100) codec;
  let rx = drain c "audio_rx" "rx_samples" in
  check_eq "rx: slot @ sample, left first" show_hexes
    [ 0x0123456; 0x1654321; 0x0ABCDEF; 0x10F0F0F; 0x0800001; 0x17FFFFE ]
    rx;
  check_eq "codec heard tx's samples (slot, sample)" (fun l -> String.concat " " (List.map (fun (s, v) -> Printf.sprintf "%d:%x" s v) l))
    (List.mapi (fun i v -> (i mod 2, v)) out)
    (List.filteri (fun i _ -> i < 6) (got ()));
  check_eq "tx: nothing lost" show_hexes [] (drain c "audio_tx" "tx_lost");
  (* SD out changes t_hold (1) after the fall it sees, 2 late, and the
     drive 1 more: 4 cycles after SCK's fall (at 40k), 16 before the rise *)
  check_eq "sd_out edges: 4 cycles after an SCK fall" show_ints [ 4 ] (uniq (List.map (fun (e, _) -> e mod 40) (edges bn "sd_out")));
  sim_for bn 2560 codec;
  check_eq "underrun: silent samples" (fun l -> String.concat " " (List.map (fun (s, v) -> Printf.sprintf "%d:%x" s v) l)) [ (0, 0); (1, 0) ]
    (List.filteri (fun i _ -> i = 6 || i = 7) (got ()));
  check_eq "underrun flag" (fun (_, u) -> string_of_bool u) (false, true) (I.fifo_flags c "audio_tx" "tx_samples");
  (* the codec stops SCK: 20 us later both see the clock stopped *)
  drive bn "sck" (fun _ -> Some { I.value = false; enable = true });
  run bn 1300;
  ignore (drain c "audio_rx" "rx_samples");
  run bn 200;
  check_eq "SCK stopped: tx reports 15" show_hexes [ 15 ] (drain c "audio_tx" "tx_lost")

(* All three on one chip: audio_clocks drives SCK and WS on uio 0, 1 (half
   period 20), audio_rx and audio_tx read them back there; SD out is looped
   to SD in. SCK: 20 low, 20 high; WS changes t_hold (1) after the fall is
   issued: on the wire 1 cycle after SCK's fall. *)
let i2s_master () =
  print_endline "i2s_master_board: clocks, transmitter looped to receiver";
  let bn =
    bench [ Proto.ir I2s.i2s_master_board ]
      [ ("sck", [ (0, uio 0) ]); ("ws", [ (0, uio 1) ]); ("sd", [ (0, uo 0); (0, ui 2) ]) ]
  in
  let c = chip bn 0 in
  List.iter
    (fun inst ->
      I.write c inst "slots" (bits 4 2);
      I.write c inst "tdm" (bits 1 0);
      I.write c inst "padded" (bits 1 1))
    [ "audio_clocks"; "audio_rx"; "audio_tx" ];
  I.write c "audio_clocks" "half_period" (bits 8 20);
  let out = [ 0x0000FF; 0xFF0000; 0x123ABC; 0xC0FFEE ] in
  List.iter (fun v -> ignore (I.push c "audio_tx" "tx_samples" (bits 24 v))) out;
  I.start c "audio_clocks" "make_clocks";
  I.start c "audio_rx" "receive_audio";
  I.start c "audio_tx" "send_audio";
  run bn (3 * 2560);
  let rx = drain c "audio_rx" "rx_samples" in
  check_eq "rx: the samples sent (slot @ sample)" show_hexes (List.mapi (fun i v -> ((i mod 2) lsl 24) lor v) out)
    (List.filteri (fun i _ -> i < 4) rx);
  check_eq "tx: nothing lost" show_hexes [] (drain c "audio_tx" "tx_lost");
  let sck = edges bn "sck" and ws = edges bn "ws" in
  check_eq "SCK half periods: 20" show_ints [ 20 ] (uniq (diffs (List.map fst (List.tl sck))));
  let fl = falls sck in
  (* make_clocks drives WS high (for I2S) right before its first send: the
     drive lands at the send's S (wire 10), and the first bit, WS low for
     slot 0, is issued t_hold later (wire 11), before SCK's first rise (30):
     a 1-cycle pulse that only an edge watcher sees (reported) *)
  check_eq "WS: the 1-cycle start pulse" show_edges [ (10, true); (11, false) ] (List.filteri (fun i _ -> i < 2) ws);
  check_eq "SCK's first rise" show_int 30 (fst (List.hd sck));
  let ws = List.tl (List.tl ws) in
  check "WS edges 1 cycle after an SCK fall" (List.for_all (fun (e, _) -> List.mem (e - 1) fl) ws);
  (* WS: 32 bits low, 32 high *)
  check_eq "WS: 32 bits each (1280 cycles)" show_ints [ 1280 ] (uniq (diffs (List.map fst ws)))

let tests =
  [ ("mdio", mdio); ("mdio_absent", mdio_absent); ("jtag", jtag); ("jtag_stuck", jtag_stuck); ("hdlc", hdlc); ("ssi", ssi); ("biss", biss);
    ("biss_race", biss_race); ("i2s_slave", i2s_slave); ("i2s_master", i2s_master) ]

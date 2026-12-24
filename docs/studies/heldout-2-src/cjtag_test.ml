(* cjtag board vs a TAP.7 target model (OScan1 after the OAC): escapes
   counted as TMSC edges while TCKC is high; OScan1 packets nTDI, TMS,
   TDO, TS driving TDO from the fall that starts bit 3 to the next fall;
   a 1149.1 TAP with a 4-bit IR (captures 0001) and a 1-bit bypass DR. *)
open Protodsl
open Protointerp
open Harness
module I = Interp
module B = Hardcaml.Bits

type tap = Tlr | Idle | Sel_dr | Cap_dr | Sh_dr | Ex1_dr | Pa_dr | Ex2_dr | Up_dr | Sel_ir | Cap_ir | Sh_ir | Ex1_ir | Pa_ir | Ex2_ir | Up_ir

let next s tms =
  match (s, tms) with
  | Tlr, true -> Tlr | Tlr, false -> Idle
  | Idle, true -> Sel_dr | Idle, false -> Idle
  | Sel_dr, true -> Sel_ir | Sel_dr, false -> Cap_dr
  | Cap_dr, true -> Ex1_dr | Cap_dr, false -> Sh_dr
  | Sh_dr, true -> Ex1_dr | Sh_dr, false -> Sh_dr
  | Ex1_dr, true -> Up_dr | Ex1_dr, false -> Pa_dr
  | Pa_dr, true -> Ex2_dr | Pa_dr, false -> Pa_dr
  | Ex2_dr, true -> Up_dr | Ex2_dr, false -> Sh_dr
  | Up_dr, true -> Sel_dr | Up_dr, false -> Idle
  | Sel_ir, true -> Tlr | Sel_ir, false -> Cap_ir
  | Cap_ir, true -> Ex1_ir | Cap_ir, false -> Sh_ir
  | Sh_ir, true -> Ex1_ir | Sh_ir, false -> Sh_ir
  | Ex1_ir, true -> Up_ir | Ex1_ir, false -> Pa_ir
  | Pa_ir, true -> Ex2_ir | Pa_ir, false -> Pa_ir
  | Ex2_ir, true -> Up_ir | Ex2_ir, false -> Sh_ir
  | Up_ir, true -> Sel_dr | Up_ir, false -> Idle

type model = {
  mutable tck : bool;
  mutable tms_lv : bool; (* the bus (keeper) *)
  mutable edges : int; (* TMSC edges in this TCKC high phase *)
  mutable escapes : int list;
  mutable mode : [ `Off | `Oac of int * int | `Oscan of int ];
  mutable oac : int option;
  mutable ntdi : bool;
  mutable tmsb : bool;
  mutable tap : tap;
  mutable ir : int;
  mutable irsh : int;
  mutable dr : int; (* bypass *)
  mutable drive : bool option;
  mutable packets : int;
  mutable conflicts : int;
}

let tdo m = match m.tap with Sh_ir -> m.irsh land 1 = 1 | Sh_dr -> m.dr = 1 | _ -> false

let end_packet m =
  m.packets <- m.packets + 1;
  let tdi = not m.ntdi in
  (match m.tap with
  | Sh_ir -> m.irsh <- (m.irsh lsr 1) lor (if tdi then 8 else 0)
  | Sh_dr -> m.dr <- (if tdi then 1 else 0)
  | _ -> ());
  let s = next m.tap m.tmsb in
  (match s with Cap_ir -> m.irsh <- 0b0001 | Cap_dr -> m.dr <- 0 | Up_ir -> m.ir <- m.irsh | Tlr -> m.ir <- 0xF | _ -> ());
  m.tap <- s

let () =
  print_endline "cjtag: cjtag_board vs a TAP.7 OScan1 target model";
  let c = I.create (Proto.ir Cjtag.cjtag_board) in
  let d = "cjtag_dts" in
  let ck = I.index (Proto.uo 0) and io = I.index (Proto.uio 0) in
  I.write c d "half_period" (bits 8 4);
  let m =
    { tck = false; tms_lv = true; edges = 0; escapes = []; mode = `Off; oac = None; ntdi = true; tmsb = false; tap = Tlr; ir = 0xF; irsh = 0;
      dr = 0; drive = None; packets = 0; conflicts = 0 }
  in
  let lv = Array.make I.pins true in
  let step () =
    let o = I.outputs c in
    let tck = o.(ck).I.value in
    let chip_drv = if o.(io).I.enable then Some o.(io).I.value else None in
    (match (chip_drv, m.drive) with Some _, Some _ -> m.conflicts <- m.conflicts + 1 | _ -> ());
    let bus = match (chip_drv, m.drive) with Some v, _ -> v | None, Some v -> v | None, None -> m.tms_lv in
    if bus <> m.tms_lv && tck && m.tck then m.edges <- m.edges + 1;
    m.tms_lv <- bus;
    (* rise: sample *)
    if tck && not m.tck then (
      m.edges <- 0;
      match m.mode with
      | `Oac (n, v) ->
          let v = v lor (if bus then 1 lsl n else 0) in
          if n = 11 then (m.oac <- Some v; m.mode <- `Oscan 0) else m.mode <- `Oac (n + 1, v)
      | `Oscan 0 -> m.ntdi <- bus; m.mode <- `Oscan 1
      | `Oscan 1 -> m.tmsb <- bus; m.mode <- `Oscan 2
      | `Oscan _ -> end_packet m; m.mode <- `Oscan 0
      | `Off -> ());
    (* fall: the end of a high phase (escapes), and TDO's drive window *)
    if m.tck && not tck then (
      if m.edges >= 4 then (
        m.escapes <- m.edges :: m.escapes;
        if m.edges >= 8 then (m.mode <- `Off; m.tap <- Tlr) else if m.edges >= 6 then m.mode <- `Oac (0, 0) else m.mode <- `Off);
      m.edges <- 0;
      m.drive <- (match m.mode with `Oscan 2 -> Some (tdo m) | _ -> None));
    m.tck <- tck;
    lv.(io) <- bus;
    ignore (I.step c lv)
  in
  let run_tx name =
    I.start c d name;
    let n = ref 0 in
    while I.status c d = I.Busy && !n < 200_000 do step (); incr n done;
    for _ = 1 to 20 do step () done;
    check_eq (name ^ " done") show_status I.Done (I.status c d)
  in
  I.write c d "escape_edges" (bits 4 8);
  run_tx "escape_seq";
  let oac = 0b0100_1000_1100 (* OAC 1100, EC 1000, CP = xor 0100, sent LSB first *) in
  I.write c d "oac" (bits 12 oac);
  run_tx "select";
  check_eq "escapes seen (reset 8, select 6)" show_ints [ 8; 6 ] (List.rev m.escapes);
  check_eq "OAC/EC/CP received" show_hex oac (Option.value m.oac ~default:(-1));
  run_tx "oscan_reset";
  check "TAP in Run-Test/Idle after oscan_reset" (m.tap = Idle);
  I.write c d "length" (bits 16 4);
  ignore (I.push c d "tdi_bytes" (bits 8 0x0E));
  run_tx "scan_ir";
  check "TAP in Run-Test/Idle after scan_ir" (m.tap = Idle);
  check_eq "IR loaded" show_hex 0xE m.ir;
  check_eq "IR capture 0001 read back" show_hexes [ 0x1 ] (drain c d "tdo_bytes");
  I.write c d "length" (bits 16 12);
  ignore (I.push c d "tdi_bytes" (bits 8 0xA5));
  ignore (I.push c d "tdi_bytes" (bits 8 0x03));
  run_tx "scan_dr";
  check "TAP in Run-Test/Idle after scan_dr" (m.tap = Idle);
  check_eq "bypass: TDO = TDI one bit late (0x3A5 -> 0x74A)" show_hexes [ 0x4A; 0x07 ] (drain c d "tdo_bytes");
  check_eq "packets: 6 + (4+4+2) + (3+12+2)" show_int 33 m.packets;
  check_eq "no TMSC conflicts" show_int 0 m.conflicts;
  exit (if !failures = 0 then 0 else 1)

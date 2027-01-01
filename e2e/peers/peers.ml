(* The peers (W10a): behavioural models of the other side of a clock a
   chip drives, for which the library has no program (a PHY, a TAP, an
   encoder, a flash, a card, an SWD target, DALI gear), written against a
   [world]: the levels of the cycle before ([lvl]: a net's), its drivers
   ([pin]: None released, Some v driven; on its net from this cycle on),
   the chip's drive in this cycle ([outs]) and the world's cycle ([time]).
   A model's [make] gives its state and its tick; the e2e makes a copy per
   world (Chip.peer: the RTL's and the closed-loop reference's), the
   interpreter benches one (dsl/interp/test/harness.ml [peer]). Moved here
   from the board tests (dsl/interp/test), which use them from here. *)
type out = Jscore.Core_interp.out = { value : bool; enable : bool }
type world = { lvl : string -> bool; pin : string -> bool option ref; outs : unit -> out array; time : unit -> int }

(* (level, rose, fell) of the cycle before, once a cycle *)
let watch (w : world) name =
  let prev = ref (w.lvl name) in
  fun () ->
    let v = w.lvl name in
    let r = (v, v && not !prev, (not v) && !prev) in
    prev := v;
    r

let of_lsb_bits l = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl i) else acc), i + 1)) (0, 0) l |> fst
let of_msb_bits l = List.fold_left (fun acc b -> (acc lsl 1) lor if b then 1 else 0) 0 l
let bits_msb w v = List.init w (fun i -> (v lsr (w - 1 - i)) land 1 = 1)

let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let diffs l = match l with [] -> [] | x :: r -> fst (List.fold_left (fun (acc, p) y -> (acc @ [ y - p ], y)) ([], x) r)
let uniq l = List.sort_uniq compare l
let between lo hi l = List.filter (fun c -> c >= lo && c < hi) l
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let lsb_bits n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let of_msb l = List.fold_left (fun a b -> (a lsl 1) lor if b then 1 else 0) 0 l
let of_lsb l = List.fold_right (fun b a -> (a lsl 1) lor if b then 1 else 0) l 0

let crc_bits ~width ~poly ~init bits =
  let mask = (1 lsl width) - 1 in
  List.fold_left
    (fun r b ->
      let f = b <> ((r lsr (width - 1)) land 1 = 1) in
      ((r lsl 1) lxor if f then poly else 0) land mask)
    init bits

let crc7 bits = crc_bits ~width:7 ~poly:0x09 ~init:0 bits
let crc16 bits = crc_bits ~width:16 ~poly:0x1021 ~init:0 bits
let bytes_bits l = List.concat_map (msb_bits 8) l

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

(* ---------------- QSPI: a W25Q128JV-style flash ---------------- *)

(* The flash (W25Q128JV 8.2.8 Fast Read Quad Output 6Bh, 8.2.4 Read
   Status Register-1 05h): CS# low starts a command; it samples IO0 on
   each SCK rise (instruction, then 24 address bits MSB first); for 6Bh,
   after 8 dummy clocks it drives IO3..IO0 from the fall after the 40th
   rise, a nibble a fall, high nibble first; for 05h it drives Status
   Register-1 on IO1 from the fall after the 8th rise, MSB first, the
   register repeating while CS# stays low ([status k] for byte k). It lets
   go when CS# goes high. [conflicts] counts cycles where it drives a pin
   the controller drives too (the chip's output enable). *)
type flash = { mutable cmds : (int * int) list; (* instruction, address *) mutable conflicts : int; mutable reads : int; mutable polls : int (* status bytes begun *) }

let qspi_flash ~mem ~status (w : world) =
  let ios = Array.init 4 (fun k -> w.pin (Printf.sprintf "io%d" k)) in
  let sck = watch w "sck" in
  let f = { cmds = []; conflicts = 0; reads = 0; polls = 0 } in
  let n = ref 0 and sh = ref 0 and cmd = ref 0 and addr = ref 0 in
  let release () = Array.iter (fun r -> r := None) ios in
  let tick () =
    let _, rose, fell = sck () in
    if w.lvl "cs_n" then (
      if !n > 0 then f.cmds <- (!cmd, !addr) :: f.cmds;
      n := 0;
      sh := 0;
      release ())
    else (
      if rose then (
        sh := (!sh lsl 1) lor if w.lvl "io0" then 1 else 0;
        incr n;
        if !n = 8 then cmd := !sh land 0xFF;
        if !n = 32 && !cmd = 0x6B then addr := !sh land 0xFFFFFF);
      if fell then
        if !cmd = 0x6B && !n >= 40 then (
          let j = !n - 40 in
          let byte = mem (!addr + (j / 2)) in
          let nib = if j land 1 = 0 then byte lsr 4 else byte land 0xF in
          if j land 1 = 0 then f.reads <- f.reads + 1;
          Array.iteri (fun k r -> r := Some ((nib lsr k) land 1 = 1)) ios)
        else if !cmd = 0x05 && !n >= 8 then (
          let j = !n - 8 in
          f.polls <- max f.polls ((j / 8) + 1);
          ios.(1) := Some ((status (j / 8) lsr (7 - (j mod 8))) land 1 = 1)));
    let o = w.outs () in
    Array.iteri (fun k r -> if !r <> None && o.(16 + k).enable then f.conflicts <- f.conflicts + 1) ios
  in
  (f, tick)

(* ---------------- SD: a card ---------------- *)

(* The card (SD Physical Layer Simplified Spec. v9.10): it samples CMD on
   each CLK rise; a command is 48 bits from a 0 start bit (4.7.2); it
   answers [ncr] clocks later (N_CR, 2..64: the response's start bit is
   read at the [ncr]-th rise after the command's end bit), driving each bit
   after a fall (6.6), and lets go after the end bit. DAT0 likewise: R1b
   busy (low from the fall after the end bit), a read block N_AC clocks
   after CMD17's end bit (4.12.4): 0, 512 bytes, CRC16, 1 (3.6, 4.5).
   A v2 SDHC card (OCR CCS 1), RCA 1234h; ACMD41 busy [acmd41_busy]
   times. *)
type card = {
  mutable cmds : (int * int * bool) list; (* index, argument, CRC7 good; last first *)
  mutable frames : int list; (* the 48-bit frames *)
  mutable conflicts : int;
  mutable end_rises : (int * int) list; (* index, the cycle of its end bit's rise (wire) *)
  mutable start_falls : int list; (* the falls the card drives a response's start bit after (wire) *)
  mutable present : bool;
}

let card_rca = 0x1234
(* CID[127:8] (5.2): MID 03, OID "SD", PNM "SD32G", PRV 80, PSN, MDT *)
let card_cid_bits = bytes_bits [ 0x03; 0x53; 0x44; 0x53; 0x44; 0x33; 0x32; 0x47; 0x80; 0x12; 0x34; 0x56; 0x78; 0x01; 0x6A ]

let sd_card ?(ncr = 2) ?(nac = 8) ?(busy_clocks = 20) ?(acmd41_busy = 1) ?(corrupt = false) ?(sdhc = true) ?(no_data = false) block (w : world) =
  let cmd = w.pin "cmd" and dat = w.pin "dat0" in
  let clk = watch w "clk" in
  let k =
    { cmds = []; frames = []; conflicts = 0; end_rises = []; start_falls = []; present = true }
  in
  let col = ref [] and cmd_q = ref [] and cmd_delay = ref 0 and dat_q = ref [] and dat_delay = ref 0 in
  let app = ref false and acmd41 = ref 0 and after_cmd = ref (fun () -> ()) in
  let r1 idx status = let b = [ false; false ] @ msb_bits 6 idx @ msb_bits 32 status in b @ msb_bits 7 (crc7 b) @ [ true ] in
  let respond bits = cmd_q := List.map Option.some bits @ [ None ]; cmd_delay := ncr - 1 in
  let handle idx arg =
    let was_app = !app in
    app := false;
    match idx with
    | 0 -> ()
    | 8 -> respond (r1 8 arg)
    | 55 -> app := true; respond (r1 55 0x120)
    | 41 when was_app ->
        incr acmd41;
        let ocr = if !acmd41 > acmd41_busy then if sdhc then 0xC0FF8000 else 0x80FF8000 else 0x00FF8000 in
        respond ([ false; false ] @ msb_bits 6 0x3F @ msb_bits 32 ocr @ msb_bits 8 0xFF)
    | 2 -> respond ([ false; false ] @ msb_bits 6 0x3F @ card_cid_bits @ msb_bits 7 (crc7 card_cid_bits) @ [ true ])
    | 3 -> let b = [ false; false ] @ msb_bits 6 3 @ msb_bits 16 card_rca @ msb_bits 16 0x0520 in respond (b @ msb_bits 7 (crc7 b) @ [ true ])
    | 7 ->
        respond (r1 7 0x0700);
        (* R1b: DAT0 low from the fall after the end bit *)
        after_cmd := fun () -> dat_q := List.init busy_clocks (fun _ -> Some false) @ [ None ]; dat_delay := 0
    | 17 ->
        respond (r1 17 0x0900);
        if not no_data then
        let d = bytes_bits block in
        let crc = crc16 d lxor if corrupt then 1 else 0 in
        dat_q := List.map Option.some ((false :: d) @ msb_bits 16 crc @ [ true ]) @ [ None ];
        dat_delay := nac - 1
    | _ -> respond (r1 idx 0x0900)
  in
  let tick () =
    let _, rose, fell = clk () in
    if k.present then (
      if rose && !cmd_q = [] && !cmd = None then (
        let b = w.lvl "cmd" in
        if !col <> [] || not b then col := b :: !col;
        if List.length !col = 48 then (
          let bits = List.rev !col in
          col := [];
          let v = of_msb bits in
          let idx = (v lsr 40) land 0x3F and arg = (v lsr 8) land 0xFFFFFFFF in
          let ok = of_msb (List.filteri (fun i _ -> i >= 40 && i < 47) bits) = crc7 (List.filteri (fun i _ -> i < 40) bits) in
          k.cmds <- (idx, arg, ok) :: k.cmds;
          k.frames <- v :: k.frames;
          k.end_rises <- (idx, w.time () - 1) :: k.end_rises;
          if ok then handle idx arg));
      if fell then (
        (if !cmd_delay > 0 then decr cmd_delay
         else
           match !cmd_q with
           | x :: r ->
               if !cmd = None && x = Some false then k.start_falls <- (w.time () - 1) :: k.start_falls;
               cmd := x;
               cmd_q := r;
               if r = [] then (!after_cmd (); after_cmd := fun () -> ())
           | [] -> ());
        if !dat_delay > 0 then decr dat_delay
        else match !dat_q with x :: r -> dat := x; dat_q := r | [] -> ()));
    let o = w.outs () in
    if !cmd <> None && o.(16).enable then k.conflicts <- k.conflicts + 1
  in
  (k, tick)

(* An SWD target model (ADIv5.2 B4), on SWCLK rises (the wire level in the
   rise's cycle). A request starts with a 1 at a rise: Start APnDP RnW A2
   A3 Par Stop Park (rises 1..8), turnaround (9), ACK (10..12, ours, LSB
   first: OK = 1,0,0). A read with OK: RDATA (13..44) and its even parity
   (45), ours, then turnaround (46). A write with OK: turnaround (13),
   WDATA (14..45), parity (46), the host's 8 idle bits (47..54). WAIT and
   FAULT: turnaround (13), the end. Our bits change the cycle after the
   rise before theirs, as a target that changes on the rising edge. *)
type swd_resp = Ok_read of int | Ok_write | Wait | Bad_parity of int

type swd_model = {
  mutable n : int; (* rise in the frame; 0: between frames *)
  mutable req : bool list;
  mutable resp : swd_resp list;
  mutable cur : swd_resp;
  mutable out : bool option; (* what we drive *)
  mutable sent : bool list; (* our bits still to drive after the next rise *)
  mutable wbits : bool list;
  mutable requests : (int * int * int * bool) list; (* apndp, rnw, a[3:2], parity good *)
  mutable writes : (int * bool) list; (* wdata, parity good *)
  mutable len : int;
  mutable prev_clk : bool;
  mutable clash : bool;
}

let swd_model resp =
  { n = 0; req = []; resp; cur = Wait; out = None; sent = []; wbits = []; requests = []; writes = []; len = 0; prev_clk = false; clash = false }

let parity l = List.fold_left ( <> ) false l

let swd_step m (o : out array) =
  let clk = o.(8).value in
  let host = o.(16) in
  if host.enable && m.out <> None then m.clash <- true;
  if clk && not m.prev_clk then (
    let b = if host.enable then host.value else true in
    if m.n = 0 then (if b then (m.n <- 1; m.req <- [ true ]))
    else (
      m.n <- m.n + 1;
      if m.n <= 8 then m.req <- m.req @ [ b ];
      if m.n >= 14 && m.n <= 46 && m.cur = Ok_write then m.wbits <- m.wbits @ [ b ]);
    (match m.n with
    | 8 -> (
        match m.req with
        | [ _; ap; rnw; a2; a3; par; _; _ ] ->
            let bit x = if x then 1 else 0 in
            m.requests <- m.requests @ [ (bit ap, bit rnw, bit a2 + (2 * bit a3), par = parity [ ap; rnw; a2; a3 ]) ];
            (match m.resp with r :: rest -> m.cur <- r; m.resp <- rest | [] -> m.cur <- Wait);
            let ack = match m.cur with Wait -> [ false; true; false ] | _ -> [ true; false; false ] in
            let data =
              match m.cur with
              | Ok_read d -> lsb_bits 32 d @ [ parity (lsb_bits 32 d) ]
              | Bad_parity d -> lsb_bits 32 d @ [ not (parity (lsb_bits 32 d)) ]
              | _ -> []
            in
            m.sent <- ack @ data;
            m.len <- (match m.cur with Ok_read _ | Bad_parity _ -> 46 | Ok_write -> 54 | Wait -> 13)
        | _ -> ())
    | _ -> ());
    (* after rise 9 .. : our next bit, or release *)
    if m.n >= 9 then (
      match m.sent with
      | b :: rest when m.n >= 9 ->
          m.out <- Some b;
          m.sent <- rest
      | _ -> m.out <- None);
    if m.n = 46 && m.cur = Ok_write then m.writes <- m.writes @ [ (of_lsb_bits (List.filteri (fun i _ -> i < 32) m.wbits), List.nth m.wbits 32 = parity (List.filteri (fun i _ -> i < 32) m.wbits)) ];
    if m.n >= 8 && m.n = m.len then (m.n <- 0; m.wbits <- []; m.out <- None));
  m.prev_clk <- clk

(* The model drives from the cycle after the rise: it decides in cycle c
   (from the chip's drive in c) what it drives in c + 1. A peer
   (Harness.peer: a copy per side in the e2e). *)
let swd_target resp (w : world) =
  let m = swd_model resp in
  let swdio = w.pin "swdio" and pending = ref None in
  ( m,
    fun () ->
      swdio := !pending;
      swd_step m (w.outs ());
      pending := m.out )

type gear = {
  mutable answers : int list;
  mutable last_edge : int;
  mutable first_edge : int;
  mutable prev : bool;
  mutable sending : (int * bool list) option;
  mutable active : bool;
}

let dali_gear ~answers ~collide (w : world) =
let te = 25000 in
  let g = { answers; last_edge = 0; first_edge = 0; prev = true; sending = None; active = false } in
  let p = w.pin "bus" in
  let tick () =
    let now = w.time () in
    (* the bus as of the last cycle *)
    let lv = w.lvl "bus" in
    if lv <> g.prev then (
      if not g.active then g.first_edge <- now;
      g.last_edge <- now;
      g.active <- true);
    g.prev <- lv;
    let coll = match collide with Some c -> now >= c && now < c + te | None -> false in
    let low =
      match g.sending with
      | Some (t0, halves) ->
          let k = (now - t0) / te in
          if k >= List.length halves then (g.sending <- None; g.last_edge <- now; coll) else coll || not (List.nth halves k)
      | None ->
          (if g.active && now - g.last_edge >= 420000 then (
             g.active <- false;
             (* only a whole forward frame (16 bits and more) is answered *)
             match g.answers with
             | x :: rest when g.last_edge - g.first_edge >= 16 * 2 * te ->
                 g.answers <- rest;
                 g.sending <- Some (now + 1, List.concat_map (fun b -> [ not b; b ]) (true :: bits_msb 8 x))
             | _ -> ()));
          coll
    in
    p := if low then Some false else None
  in
  (g, tick)

(* ---------------- CAN FD transceiver (r5 W3d: TDC) ----------------

   A transceiver and a receiver on the other side of one chip's CAN pins
   (dsl/interp/test can_fd_tdc): rx is tx [d] cycles late (the loop
   delay), wired-AND with the receiver's drive, which ACKs each frame in
   its ACK slot: [len] cycles from SOF to the CRC delimiter's end (its ACK
   slot then, one nominal bit); [corrupt (off, w)]: rx low from SOF + off
   for w cycles, in the first frame; [frames]: the SOFs it saw *)
let can_fd_xcvr ~d ~len ?corrupt (w : world) =
  let rx = w.pin "rx" in
  let ring = Array.make d true and k = ref 0 in
  let high = ref 0 and sof = ref None and frames = ref 0 in
  let tick () =
    let t = w.time () in
    let tx_late = ring.(!k) in
    ring.(!k) <- w.lvl "tx";
    k := (!k + 1) mod d;
    (* a SOF: a fall of the delayed tx after 1000 cycles high *)
    if (not tx_late) && !high >= 1000 then begin sof := Some t; incr frames end;
    high := if tx_late then !high + 1 else 0;
    let ack = match !sof with Some s -> t >= s + len && t < s + len + 120 | None -> false in
    let bad = match (!sof, corrupt) with Some s, Some (off, wd) when !frames = 1 -> t >= s + off && t < s + off + wd | _ -> false in
    rx := if tx_late && (not ack) && not bad then None else Some false
  in
  (frames, tick)

(* ---------------- Bidirectional DShot: an ESC ---------------- *)

(* The ESC's answer (Betaflight's bidirectional DShot; the board test
   t_fanout_bus.ml dshot_bidir's model): 1830 cycles (about 30 us) after
   the 16th rise of the first frame (its last low pulse's end), 21 bits at
   750 kbit/s (80 cycles) from idle high: the first a fall, then each GCR
   bit a transition (1) or none (0); the quintets e e e m..m c c c c,
   the 4 nibbles XOR to F. It answers the first frame only (the driver's
   next ones time out). [quintets] gives the answer's 4 quintets. *)
let gcr5 = [| 0x19; 0x1B; 0x12; 0x13; 0x1D; 0x15; 0x16; 0x17; 0x1A; 0x09; 0x0A; 0x0B; 0x1E; 0x0D; 0x0E; 0x0F |]

let erpm_quintets ?(crc_flip = 0) v12 =
  let c = (0xF lxor (v12 lsr 8) lxor ((v12 lsr 4) land 0xF) lxor (v12 land 0xF)) land 0xF in
  let v16 = (v12 lsl 4) lor (c lxor crc_flip) in
  List.map (fun k -> gcr5.((v16 lsr (4 * k)) land 0xF)) [ 3; 2; 1; 0 ]

let esc_bidir quintets (w : world) =
  let g = List.concat_map (msb_bits 5) quintets in
  let levels = Array.of_list (List.rev (snd (List.fold_left (fun (lv, acc) b -> let lv = if b then not lv else lv in (lv, lv :: acc)) (false, [ false ]) g))) in
  let out = w.pin "esc" and esc = watch w "esc" and rises = ref 0 and start = ref None in
  fun () ->
    let _, rose, _ = esc () in
    let t = w.time () in
    if rose && !start = None then begin incr rises; if !rises = 16 then start := Some (t + 1830) end;
    out := match !start with Some s when t >= s && t < s + (80 * Array.length levels) -> Some levels.((t - s) / 80) | _ -> None

(* ---- the kept scenarios' models (e2e/scenarios, Play) ----
   Per test, the models its chips' closed nets have, in the order the
   test made them (a model's tick only: the e2e copies do not report) *)
let sd_block = List.init 512 (fun i -> ((i * 7) + (i lsr 8) + 3) land 0xFF)
let qspi_mem a = ((a * 37) + 0x5A) land 0xFF
let tick f w = snd (f w)

let scenarios : (string * (world -> unit -> unit) list) list =
  [ ("mdio", [ (fun w -> let p = { regs = Array.make 32 0; bmsr_reads = 0; ready_on = 3 } in p.regs.(1) <- 0x7809; mdio_phy ~addr:3 p w) ]);
    ("jtag", [ tick (tap_model ~idcode:0x4BA00477 ~stuck:false) ]);
    ("jtag_stuck", [ tick (tap_model ~idcode:0 ~stuck:true) ]);
    ("ssi", [ tick (encoder ~biss:false ~nbits:13 { enc0 with p = 0x1ABC }) ]);
    ("biss", [ tick (encoder ~biss:true ~nbits:13 { enc0 with p = 0x0123; ack = 3; nw = false }) ]);
    ("biss_race", [ tick (encoder ~biss:true ~nbits:13 { enc0 with p = 0x0123; ack = 3 }) ]);
    ("qspi", [ tick (qspi_flash ~mem:qspi_mem ~status:(fun k -> if k < 3 then 0x03 else 0x02)) ]);
    ("qspi_errors", [ tick (qspi_flash ~mem:(fun _ -> 0) ~status:(fun _ -> 0x01)) ]);
    ("sd", [ tick (sd_card sd_block) ]);
    ( "sd_errors",
      [ tick (sd_card ~acmd41_busy:0 ~corrupt:true sd_block); tick (sd_card ~acmd41_busy:0 ~sdhc:false ~no_data:true sd_block);
        (fun w -> let k, t = sd_card sd_block w in k.present <- false; t) ] );
    ("probe_and_can", [ tick (swd_target [ Wait; Ok_read 0x2BA01477; Ok_write; Bad_parity 0x12345678 ]) ]);
    ("dali", [ tick (dali_gear ~answers:[ 0xA5 ] ~collide:None) ]);
    ("dali_collision", [ tick (dali_gear ~answers:[ 0x3C ] ~collide:(Some 871002)) ]);
    (* r5 W3d: the 10-cycle loop; SOF to the CRC delimiter 2760 cycles (BE EF at 4M), the corrupted bit at SOF + 2119 *)
    ("can_fd_tdc", [ tick (can_fd_xcvr ~d:10 ~len:2760) ]);
    ("can_fd_tdc_error", [ tick (can_fd_xcvr ~d:10 ~len:2760 ~corrupt:(2119, 15)) ]);
    (* W10c: good (0x4FA), the CRC nibble flipped, a quintet 1F (no GCR code) *)
    ("dshot_bidir", [ esc_bidir (erpm_quintets 0x4FA); esc_bidir (erpm_quintets ~crc_flip:1 0x4FA); esc_bidir (0x1F :: List.tl (erpm_quintets 0x4FA)) ]) ]

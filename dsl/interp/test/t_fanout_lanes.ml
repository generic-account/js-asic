(* Board tests: qspi (Quad-SPI NOR flash reader, 1-1-4) and sd (SD host,
   native 1-bit mode), each against a behavioural model of the other side
   written here: a W25Q-style flash, an SD card. A model runs before each
   cycle and sees every net's level of the cycle before; what it drives is
   on its net from this cycle on (so it answers an edge on the wire 1 cycle
   later). Expected values come from the standards the protocols cite. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and uio = Proto.uio and ui = Proto.ui

(* ---------------- Model helpers (as in t_fanout_sync) ---------------- *)

let lvl bn name = match bn.last.(net bn name) with Some v -> v | None -> true

(* A driver a model sets: None released, Some v driven. *)
let pin bn name =
  let r = ref None in
  drive bn name (fun _ -> Option.map (fun v -> { I.value = v; enable = true }) !r);
  r

let sim ?(limit = 20_000_000) bn ~until tick =
  let n = ref 0 in
  while not (until ()) do
    if !n >= limit then failwith (Printf.sprintf "sim: not after %d cycles (at %d)" limit bn.now);
    tick ();
    step bn;
    incr n
  done

(* (level, rose, fell) of the cycle before, once a cycle. *)
let watch bn name =
  let prev = ref (lvl bn name) in
  fun () ->
    let v = lvl bn name in
    let r = (v, v && not !prev, (not v) && !prev) in
    prev := v;
    r

let busy c inst = I.status c inst = I.Busy
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let uniq l = List.sort_uniq compare l
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let of_msb l = List.fold_left (fun a b -> (a lsl 1) lor if b then 1 else 0) 0 l

(* The widths of a clock's high and low phases, from its edges. *)
let phases l =
  let rec go acc = function
    | (a, va) :: ((b, _) :: _ as rest) -> go ((va, b - a) :: acc) rest
    | _ -> List.rev acc
  in
  let p = go [] l in
  (List.filter_map (fun (v, w) -> if v then Some w else None) p, List.filter_map (fun (v, w) -> if v then None else Some w) p)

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
type flash = { mutable cmds : (int * int) list; (* instruction, address *) mutable conflicts : int; mutable reads : int }

let qspi_flash bn c ~mem ~status =
  let ios = Array.init 4 (fun k -> pin bn (Printf.sprintf "io%d" k)) in
  let sck = watch bn "sck" in
  let f = { cmds = []; conflicts = 0; reads = 0 } in
  let n = ref 0 and sh = ref 0 and cmd = ref 0 and addr = ref 0 in
  let release () = Array.iter (fun r -> r := None) ios in
  let tick () =
    let _, rose, fell = sck () in
    if lvl bn "cs_n" then (
      if !n > 0 then f.cmds <- (!cmd, !addr) :: f.cmds;
      n := 0;
      sh := 0;
      release ())
    else (
      if rose then (
        sh := (!sh lsl 1) lor if lvl bn "io0" then 1 else 0;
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
          ios.(1) := Some ((status (j / 8) lsr (7 - (j mod 8))) land 1 = 1)));
    let o = I.outputs c in
    Array.iteri (fun k r -> if !r <> None && o.(I.index (uio (k + 1))).I.enable then f.conflicts <- f.conflicts + 1) ios
  in
  (f, tick)

let qspi_nets = [ ("sck", [ (0, uo 0) ]); ("cs_n", [ (0, uio 0) ]); ("io0", [ (0, uio 1) ]); ("io1", [ (0, uio 2) ]); ("io2", [ (0, uio 3) ]); ("io3", [ (0, uio 4) ]) ]

(* SCK: 4 cycles low, 4 high (7.5 MHz; fR for 6Bh is 104 MHz). A fresh
   clocked transfer starts its low phase as it starts, so the first rise
   is 4 cycles after the send's S; the controller changes IO0 t_hold (1
   cycle) after it issues the fall: on the wire 1 cycle after the fall,
   3 cycles (50 ns) before the rise (tDVCH >= 2 ns, tCHDX >= 3 ns).
   Rises in 6Bh: 8 instruction + 24 address + 8 dummy + 2 a byte.
   Between bytes the controller pauses SCK (low) while it tests and waits
   for room: every byte's receive is fresh. CS#: tSLCH, tCHSH >= 5 ns (1
   cycle), tSHSL >= 50 ns (3 cycles) between commands (9.6). *)
let qspi () =
  print_endline "qspi: Fast Read Quad Output (6Bh) of 5 bytes, then a status poll (flash model)";
  let bn = bench [ Proto.ir Qspi.qspi_board ] qspi_nets in
  let c = chip bn 0 and m = "flash_reader" in
  let mem a = ((a * 37) + 0x5A) land 0xFF in
  let polls = ref 0 in
  let f, model = qspi_flash bn c ~mem ~status:(fun k -> polls := max !polls (k + 1); if k < 3 then 0x03 else 0x02) in
  (* IO2 / IO3 driven high by the controller (WP#, HOLD#) through the instruction *)
  let io23_high = ref true and io23_seen = ref false in
  let tick () =
    model ();
    let o = I.outputs c in
    if (not (lvl bn "cs_n")) && f.reads = 0 && List.length (rises (edges bn "sck")) < 8 then (
      io23_seen := true;
      List.iter (fun k -> let x = o.(I.index (uio k)) in if not (x.I.enable && x.I.value) then io23_high := false) [ 3; 4 ])
  in
  let transact name params =
    List.iter (fun (n, w, v) -> I.write c m n (bits w v)) params;
    I.start c m name;
    let from = bn.now in
    tick ();
    step bn;
    sim bn ~until:(fun () -> not (busy c m)) tick;
    from
  in
  let t0 = transact "fast_read_quad" [ ("dummy", 8, 8); ("address", 24, 0x012345); ("length", 16, 5); ("max_polls", 16, 10) ] in
  let t1 = bn.now in
  (* By hand (the transaction starts in 0): the run is branch 2 (1 + the
     compare), left := 1, three drives: 0..5; the hold's S = 6 commits CS#
     low: wire 7. The send's S = 7 (fresh: the clock is low already), tx
     t_hold later (8: IO0 = 0, 6Bh's MSB, wire 9), the rise at 7 + 4 (wire
     12); bit k rises at 12 + 8k, falls at 16 + 8k, IO0 changes at 17 + 8k
     (6Bh = 0110 1011: 9v 17^ 33v 41^ 49v 57^). The 40th rise (the last
     dummy clock) at 324, its fall (the skip's release of our clock) 328;
     the flash drives the first nibble from 329 (0x53: IO3 0); the first
     data receive is fresh: S = 329 (the wait for room in between), its rise
     at 334: IO3..IO0 set up 5 cycles (83 ns; tCLQV 7 ns). *)
  check_eq "CS# low at 7, first SCK rise at 12 (tSLCH 83 ns)" show_ints [ 7; 12 ] [ List.hd (falls (edges bn "cs_n")); List.hd (rises (edges bn "sck")) ];
  check_eq "IO0: 6Bh's first edges" show_edges [ (9, false); (17, true); (33, false); (41, true); (49, false); (57, true) ]
    (List.filteri (fun i _ -> i < 6) (edges bn "io0"));
  check_eq "40th rise 324, its fall 328, the next rise 334" show_ints [ 324; 328; 334 ]
    [ List.nth (rises (edges bn "sck")) 39; List.nth (falls (edges bn "sck")) 39; List.nth (rises (edges bn "sck")) 40 ];
  check_eq "IO3's first data edge (the flash, the cycle after the fall)" show_int 329 (fst (List.hd (edges bn "io3")));
  check_eq "read: done" show_status I.Done (I.status c m);
  check_eq "bytes delivered (IO3..IO0 = bits 7..4, then 3..0)" show_hexes (List.init 5 (fun i -> mem (0x012345 + i))) (drain c m "data");
  check_eq "the flash saw 6Bh at 012345h" (fun l -> String.concat " " (List.map (fun (a, b) -> Printf.sprintf "%02x/%06x" a b) l)) [ (0x6B, 0x012345) ] (List.rev f.cmds);
  check_eq "no pin driven by both" show_int 0 f.conflicts;
  check "IO2, IO3 driven high through the instruction (WP#, HOLD#)" (!io23_seen && !io23_high);
  let sck = edges_from bn "sck" t0 and cs = edges_from bn "cs_n" t0 in
  let rs = List.filter (fun r -> r < t1) (rises sck) in
  check_eq "SCK rises: 8 + 24 + 8 dummy + 2 x 5" show_int 50 (List.length rs);
  let hi, lo = phases (List.filter (fun (t, _) -> t < t1) sck) in
  check_eq "SCK high phases (4 cycles)" show_ints [ 4 ] (uniq hi);
  check "SCK low phases >= 4 cycles" (List.for_all (fun w -> w >= 4) lo);
  let cs_fall = List.hd (falls cs) and cs_rise = List.hd (rises cs) in
  check "tSLCH: CS# low >= 5 ns (1 cycle) before the first rise" (List.hd rs - cs_fall >= 1);
  check "tCHSH: CS# high >= 5 ns after the last rise" (cs_rise - List.nth rs 49 >= 1);
  let sck_falls = falls sck in
  let io0 = List.filter (fun (t, _) -> t > cs_fall && t < List.nth rs 31) (edges_from bn "io0" t0) in
  check "IO0 changes 1 cycle after an SCK fall (or before the first rise), 3 before the rise"
    (io0 <> [] && List.for_all (fun (t, _) -> t < List.hd rs || List.mem (t - 1) sck_falls) io0);
  (* the instruction and address on IO0, read at each rise as the flash does *)
  let io0_at t = List.fold_left (fun v (e, l) -> if e <= t then l else v) true (edges_from bn "io0" 0) in
  check_eq "IO0 at the first 32 rises: 6Bh, 012345h" show_hex 0x6B012345 (of_msb (List.map (fun r -> io0_at r) (List.filteri (fun i _ -> i < 32) rs)));
  (* status: WIP (bit 0) 1 in bytes 0..2, 0 in byte 3 *)
  let t2 = transact "wait_ready" [] in
  check_eq "poll: done" show_status I.Done (I.status c m);
  check_eq "poll: the controller's last status (WIP 0)" show_hex 0x02 (int (I.read c m "status"));
  (* the flash drives the next byte's MSB on the fall after a byte's last rise *)
  check_eq "poll: 4 status bytes clocked (the flash began a 5th)" show_int 5 !polls;
  let cs2 = edges_from bn "cs_n" t1 in
  check "tSHSL: CS# high >= 50 ns (3 cycles) between the commands" (List.hd (falls cs2) - cs_rise >= 3);
  check_eq "poll: SCK rises 8 + 4 x 8" show_int 40 (List.length (rises (edges_from bn "sck" t2)));
  check_eq "the flash saw 05h" show_hex 0x05 (fst (List.hd f.cmds));
  check_eq "poll: no pin driven by both" show_int 0 f.conflicts

(* Busy forever: Busy_timeout (error 1) after max_polls + 1 bytes; length 0: Bad_length (0). *)
let qspi_errors () =
  print_endline "qspi: a flash that stays busy, and a zero length";
  let bn = bench [ Proto.ir Qspi.qspi_board ] qspi_nets in
  let c = chip bn 0 and m = "flash_reader" in
  let polls = ref 0 in
  let _, model = qspi_flash bn c ~mem:(fun _ -> 0) ~status:(fun k -> polls := max !polls (k + 1); 0x01) in
  I.write c m "max_polls" (bits 16 2);
  I.start c m "wait_ready";
  model ();
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) model;
  check_eq "busy flash: Busy_timeout" show_status (I.Failed 1) (I.status c m);
  check_eq "status bytes read: max_polls + 1 (the flash began a 4th)" show_int 4 !polls;
  check_eq "SCK rises: 8 + 3 x 8" show_int 32 (List.length (rises (edges bn "sck")));
  check "CS# high again" (lvl bn "cs_n");
  I.write c m "length" (bits 16 0);
  I.start c m "fast_read_quad";
  sim bn ~until:(fun () -> not (busy c m)) model;
  check_eq "length 0: Bad_length" show_status (I.Failed 0) (I.status c m)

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

let sd_card bn c ?(ncr = 2) ?(nac = 8) ?(busy_clocks = 20) ?(acmd41_busy = 1) ?(corrupt = false) ?(sdhc = true) ?(no_data = false) block =
  let cmd = pin bn "cmd" and dat = pin bn "dat0" in
  let clk = watch bn "clk" in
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
        let b = lvl bn "cmd" in
        if !col <> [] || not b then col := b :: !col;
        if List.length !col = 48 then (
          let bits = List.rev !col in
          col := [];
          let v = of_msb bits in
          let idx = (v lsr 40) land 0x3F and arg = (v lsr 8) land 0xFFFFFFFF in
          let ok = of_msb (List.filteri (fun i _ -> i >= 40 && i < 47) bits) = crc7 (List.filteri (fun i _ -> i < 40) bits) in
          k.cmds <- (idx, arg, ok) :: k.cmds;
          k.frames <- v :: k.frames;
          k.end_rises <- (idx, bn.now - 1) :: k.end_rises;
          if ok then handle idx arg));
      if fell then (
        (if !cmd_delay > 0 then decr cmd_delay
         else
           match !cmd_q with
           | x :: r ->
               if !cmd = None && x = Some false then k.start_falls <- (bn.now - 1) :: k.start_falls;
               cmd := x;
               cmd_q := r;
               if r = [] then (!after_cmd (); after_cmd := fun () -> ())
           | [] -> ());
        if !dat_delay > 0 then decr dat_delay
        else match !dat_q with x :: r -> dat := x; dat_q := r | [] -> ()));
    let o = I.outputs c in
    if !cmd <> None && o.(I.index (uio 0)).I.enable then k.conflicts <- k.conflicts + 1
  in
  (k, tick)

let sd_nets = [ ("clk", [ (0, uo 0) ]); ("cmd", [ (0, uio 0) ]); ("dat0", [ (0, ui 0) ]) ]

let sd_run bn c m tick name =
  I.start c m name;
  let from = bn.now in
  tick ();
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) tick;
  from

let sd_block = List.init 512 (fun i -> ((i * 7) + (i lsr 8) + 3) land 0xFF)

(* Init at 400 kHz (clk_half 75: 75 cycles low, 75 high, 2.5 us; f_OD
   100..400 kHz, t_WL / t_WH >= 1 us, 6.7.1), then one block at 3.75 MHz
   (clk_half 8). Known frames (4.7.2; the CRC7 of the well-known
   commands): CMD0 40 00 00 00 00 95, CMD8 48 00 00 01 AA 87. *)
let sd () =
  print_endline "sd: init (v2 SDHC card model, ACMD41 busy once), CMD17 block read, CMD13";
  let bn = bench [ Proto.ir Sd.sd_board ] sd_nets in
  let c = chip bn 0 and m = "sd_host" in
  let k, tick = sd_card bn c sd_block in
  I.write c m "clk_half" (bits 9 75);
  I.write c m "nac_limit" (bits 24 10_000);
  let t0 = sd_run bn c m tick "init" in
  let t1 = bn.now in
  check_eq "init: done" show_status I.Done (I.status c m);
  let cmds = List.rev k.cmds in
  check_eq "commands: 0 8 55 41 55 41 2 3 7 (SDHC: no CMD16)" show_ints [ 0; 8; 55; 41; 55; 41; 2; 3; 7 ] (List.map (fun (i, _, _) -> i) cmds);
  check "every command's CRC7 good (4.5)" (List.for_all (fun (_, _, ok) -> ok) cmds);
  let frames = List.rev k.frames in
  check_eq "CMD0 frame" (Printf.sprintf "%012x") 0x400000000095 (List.nth frames 0);
  check_eq "CMD8 frame" (Printf.sprintf "%012x") 0x48000001AA87 (List.nth frames 1);
  check_eq "ACMD41 argument: HCS, 2.7-3.6 V" show_hex 0x40FF8000 (let _, a, _ = List.nth cmds 3 in a);
  check_eq "CMD7 argument: the RCA" show_hex (card_rca lsl 16) (let _, a, _ = List.nth cmds 8 in a);
  check_eq "rca" show_hex card_rca (int (I.read c m "rca"));
  check_eq "ocr (ready, CCS)" show_hex 0xC0FF8000 (int (I.read c m "ocr"));
  check "cid" (Hardcaml.Bits.to_bstr (I.read c m "cid") = String.concat "" (List.map (fun b -> if b then "1" else "0") card_cid_bits));
  check_eq "no CMD driven by both" show_int 0 k.conflicts;
  let clk = List.filter (fun (t, _) -> t < t1) (edges_from bn "clk" t0) in
  let hi, lo = phases clk in
  check_eq "init CLK high phases: 75 cycles (400 kHz)" show_ints [ 75 ] (uniq hi);
  check "init CLK low phases >= 75 cycles" (List.for_all (fun w -> w >= 75) lo);
  let first_start = List.fold_left (fun a (t, v) -> if (not v) && a < 0 then t else a) (-1) (edges_from bn "cmd" t0) in
  check "6.4.1: >= 74 clocks with CMD high before CMD0" (List.length (List.filter (fun r -> r < first_start) (rises clk)) >= 74);
  let clk_rises = rises (edges bn "clk") in
  let n_cr =
    List.map2
      (* s: the fall the card drives the start bit after; it is read at the rise after s *)
      (fun (_, e) s -> List.length (List.filter (fun r -> r > e && r <= s) clk_rises) + 1)
      (List.filter (fun (i, _) -> i <> 0) (List.rev k.end_rises))
      (List.rev k.start_falls)
  in
  check_eq "N_CR: the response start bit read at the 2nd rise after the end bit (2..64)" show_ints [ 2 ] (uniq n_cr);
  let cmd_e = List.filter (fun (t, _) -> t < t1) (edges_from bn "cmd" t0) in
  let clk_falls = falls clk in
  let all_falls = falls (edges bn "clk") in
  check "every CMD edge 1 cycle after a CLK fall (6.6: host and card change after the fall)"
    (cmd_e <> [] && List.for_all (fun (t, _) -> List.mem (t - 1) all_falls) cmd_e);
  (* the transaction starts in 0: the 80-clock send's S = 0, its low phase
     1..75 on the wire, the first rise issued at 75: wire 76; CMD0's start
     bit (after skip 8) 1 cycle after the fall of 13203 *)
  check_eq "init: first CLK rise" show_int 76 (List.hd (rises clk));
  check_eq "CMD0's start bit (fall 13203 + 1)" show_int 13204 first_start;
  check "CLK fall at 13203" (List.mem 13203 clk_falls);
  (* R1b (4.9.2): init ends only after the card lets DAT0 go *)
  let d0 = List.filter (fun (t, _) -> t < t1) (edges_from bn "dat0" t0) in
  check_eq "CMD7's busy: DAT0 low 20 clocks, then released" show_int 2 (List.length d0);
  check "init ends after DAT0 is high again" (match d0 with [ _; (r, true) ] -> r < t1 | _ -> false);
  (* read one block at 3.75 MHz *)
  I.write c m "clk_half" (bits 9 8);
  I.write c m "block" (bits 32 0x100);
  let t2 = sd_run bn c m tick "read_block" in
  check_eq "read_block: done" show_status I.Done (I.status c m);
  check_eq "CMD17 then CMD13" show_ints [ 17; 13 ] (List.map (fun (i, _, _) -> i) (List.filteri (fun i _ -> i < 2) k.cmds) |> List.rev);
  check_eq "CMD17 argument: block address (SDHC)" show_hex 0x100 (let _, a, _ = List.nth k.cmds 1 in a);
  let got = drain c m "block_data" in
  check_eq "512 bytes" show_int 512 (List.length got);
  check "the block's bytes" (got = sd_block);
  check_eq "status (CMD13's R1: tran, ready)" show_hex 0x900 (int (I.read c m "status"));
  check_eq "no CMD driven by both" show_int 0 k.conflicts;
  let clk2 = edges_from bn "clk" t2 in
  let hi2, lo2 = phases clk2 in
  check_eq "read CLK high phases: 8 cycles (3.75 MHz)" show_ints [ 8 ] (uniq hi2);
  check "read CLK low phases >= 8" (List.for_all (fun w -> w >= 8) lo2);
  (* read_block starts at t2: hold 1 (S = t2 + 1), the send's S = t2 + 1,
     first rise issued 8 later: wire t2 + 10; CMD17's start bit is bit 8
     (after skip 8): its fall issued at t2 + 1 + 16 x 8, CMD 1 + 1 later *)
  check_eq "read: first CLK rise t2 + 10" show_int (t2 + 10) (List.hd (rises clk2));
  check_eq "CMD17's start bit t2 + 131" show_int (t2 + 131) (fst (List.hd (edges_from bn "cmd" t2)));
  (* N_AC (4.12.4): the data start bit read at the 8th rise after CMD17's end bit *)
  let e17 = List.assoc 17 k.end_rises in
  let dstart = List.hd (falls (edges_from bn "dat0" t2)) in
  check_eq "N_AC: data start bit read at the 8th rise after the end bit" show_int 8
    (List.length (List.filter (fun r -> r > e17 && r < dstart) (rises clk2)) + 1);
  check "every DAT0 edge 1 cycle after a CLK fall" (List.for_all (fun (t, _) -> List.mem (t - 1) (falls clk2)) (edges_from bn "dat0" t2))

(* Errors: a bad data CRC16 (Data_crc, 8), no card (No_response, 0). *)
let sd_errors () =
  print_endline "sd: a block with a bad CRC16; no card";
  let bn = bench [ Proto.ir Sd.sd_board ] sd_nets in
  let c = chip bn 0 and m = "sd_host" in
  let _, tick = sd_card bn c ~acmd41_busy:0 ~corrupt:true sd_block in
  I.write c m "clk_half" (bits 9 8);
  I.write c m "nac_limit" (bits 24 10_000);
  ignore (sd_run bn c m tick "init");
  check_eq "init (fast)" show_status I.Done (I.status c m);
  ignore (sd_run bn c m tick "read_block");
  check_eq "bad CRC16: Data_crc" show_status (I.Failed 8) (I.status c m);
  (* an SDSC card (OCR CCS 0): SET_BLOCKLEN 512, a byte address; then no data: Read_timeout (7) *)
  let bn = bench [ Proto.ir Sd.sd_board ] sd_nets in
  let c = chip bn 0 in
  let k, tick = sd_card bn c ~acmd41_busy:0 ~sdhc:false ~no_data:true sd_block in
  I.write c m "clk_half" (bits 9 8);
  I.write c m "nac_limit" (bits 24 500);
  ignore (sd_run bn c m tick "init");
  check_eq "SDSC init" show_status I.Done (I.status c m);
  check_eq "SDSC: commands end 7 16" show_ints [ 7; 16 ] (List.rev (List.map (fun (i, _, _) -> i) (List.filteri (fun i _ -> i < 2) k.cmds)));
  check_eq "CMD16 argument 512" show_int 512 (let _, a, _ = List.hd k.cmds in a);
  I.write c m "block" (bits 32 3);
  ignore (sd_run bn c m tick "read_block");
  check_eq "CMD17 argument: block 3 as a byte address (3 x 512)" show_hex (3 * 512) (let _, a, _ = List.nth k.cmds 1 in a);
  check_eq "CMD13 after the timeout" show_int 13 (let i, _, _ = List.hd k.cmds in i);
  check_eq "no data start bit within nac_limit: Read_timeout" show_status (I.Failed 7) (I.status c m);
  let bn = bench [ Proto.ir Sd.sd_board ] sd_nets in
  let c = chip bn 0 in
  let k, tick = sd_card bn c sd_block in
  k.present <- false;
  I.write c m "clk_half" (bits 9 8);
  ignore (sd_run bn c m tick "init");
  check_eq "no card: No_response (CMD8 unanswered is v1; CMD55 unanswered)" show_status (I.Failed 0) (I.status c m)

let tests = [ ("qspi", qspi); ("qspi_errors", qspi_errors); ("sd", sd); ("sd_errors", sd_errors) ]

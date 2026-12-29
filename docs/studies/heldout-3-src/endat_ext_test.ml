(* lang-ext variant's bench (endat_ext.ml), as endat_test.ml; with
   ENDAT_READ set, the delay sweep shows the fixed compensation.

   EnDat 2.2 master against a behavioural encoder written from the spec
   (see endat.ml): it sees CLOCK and the master's DATA [delay/2] cycles
   late and its DATA reaches the master the rest of [delay] later (the
   cable and both transceivers: [delay] is the round trip), latches the position at the first fall,
   reads the 2T and the mode command (and a command's 24 bits) on falls,
   drives DATA low for t_cal after the mode command, then puts out S, F1,
   F2, the position LSB first and the CRC5 on the following rises (as it
   sees them), holds DATA low for t_m once the clock stops and then
   releases it (the bus's fail-safe bias reads high). DATA on the wire is
   the master's D while its DE is high, else the encoder's driver. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo

let crc5 bits =
  let r = List.fold_left (fun r b -> let f = (if b then 1 else 0) lxor ((r lsr 4) land 1) in ((r lsl 1) land 0x1F) lxor if f = 1 then 0x0B else 0) 0x1F bits in
  let r = r lxor 0x1F in
  List.init 5 (fun i -> (r lsr (4 - i)) land 1 = 1)

let lsb n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let msb n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let diffs l = match l with [] -> [] | x :: r -> fst (List.fold_left (fun (acc, p) y -> (acc @ [ y - p ], y)) ([], x) r)
let of_msb l = List.fold_left (fun a b -> (a lsl 1) lor if b then 1 else 0) 0 l

type phase = Idle | Cmd | Cal of int (* cycle S may start *) | Out | Recover of int | Silent

type enc = {
  mutable delay : int;
  mutable pos : int;
  mutable pbits : int;
  mutable f1 : bool;
  mutable f2 : bool; (* the F2 level sent: true = no error *)
  mutable with_f2 : bool;
  mutable bad_crc : bool;
  mutable t_cal : int;
  mutable t_m : int;
  mutable silent : bool;
  mutable busy : bool; (* holds DATA low *)
  mutable ph : phase;
  mutable falls : int;
  mutable rx : bool list; (* bits read on falls (reversed) *)
  mutable latched : int;
  mutable out : bool list; (* bits to put out at the next rises *)
  mutable drv : bool option;
  mutable conflicts : int;
  mutable mode_seen : int;
  mutable cmd_seen : int * int;
  hist : bool array; (* CLOCK levels at our end, by cycle mod 64 *)
  dhist : bool array; (* the master's DATA (when DE) at our end *)
  back : bool option array; (* the encoder's driver, by cycle mod 64 *)
  mutable prev : bool;
}

let mk () =
  { delay = 4; pos = 0x2D_4F13; pbits = 25; f1 = false; f2 = true; with_f2 = true; bad_crc = false; t_cal = 180; t_m = 120;
    silent = false; busy = false; ph = Idle; falls = 0; rx = []; latched = 0; out = []; drv = None; conflicts = 0; mode_seen = -1;
    cmd_seen = (-1, -1); hist = Array.make 64 true; dhist = Array.make 64 true; back = Array.make 64 None; prev = true }

let param_of addr = (addr * 0x0101) lxor 0x8001

let answer e mode =
  match mode with
  | 0b000111 ->
      let d = [ e.f1 ] @ (if e.with_f2 then [ e.f2 ] else []) @ lsb e.pbits e.latched in
      let c = crc5 d in
      let c = if e.bad_crc then (not (List.hd c)) :: List.tl c else c in
      (true :: d) @ c
  | _ ->
      let a, _ = e.cmd_seen in
      let d = msb 8 a @ msb 16 (param_of a) in
      (true :: d) @ crc5 d

(* the cable: CLOCK and the master's DATA reach the encoder [fwd e] late,
   the encoder's DATA comes back the rest of [delay] later *)
let fwd e = e.delay / 2

let tick e now ~clk_wire ~data_wire ~de =
  e.hist.(now land 63) <- clk_wire;
  e.dhist.(now land 63) <- data_wire;
  let clk = e.hist.((now - fwd e) land 63) and data = e.dhist.((now - fwd e) land 63) in
  let rose = clk && not e.prev and fell = (not clk) && e.prev in
  e.prev <- clk;
  (match e.ph with
  | Silent -> ()
  | Idle ->
      e.drv <- (if e.busy then Some false else None);
      if fell && not e.busy && not e.silent then (e.latched <- e.pos; e.ph <- Cmd; e.falls <- 1; e.rx <- [])
  | Cmd ->
      if fell then (
        e.falls <- e.falls + 1;
        e.rx <- data :: e.rx;
        let bits = List.rev e.rx in
        let n = List.length bits in
        (* bits: 2T bit 2 (fall 2), then the mode (falls 3..8) *)
        if n = 7 then e.mode_seen <- of_msb (List.tl bits);
        let total = if n >= 7 && e.mode_seen <> 0b000111 then 31 else 7 in
        if n = total then (
          if total = 31 then e.cmd_seen <- (of_msb (List.filteri (fun i _ -> i >= 7 && i < 15) bits), of_msb (List.filteri (fun i _ -> i >= 15) bits));
          e.out <- answer e e.mode_seen;
          e.ph <- Cal (now + e.t_cal)))
  | Cal t ->
      if rose then e.drv <- Some false (* the turnaround: from the next rise *);
      if rose && now >= t then (match e.out with b :: r -> e.drv <- Some b; e.out <- r; e.ph <- Out | [] -> ())
  | Out ->
      if rose then (match e.out with b :: r -> e.drv <- Some b; e.out <- r | [] -> ());
      if fell && e.out = [] then e.ph <- Recover (now + e.t_m)
  | Recover t ->
      (* DATA low from a few cycles after the last fall (the output's hold
         time), for t_m *)
      if now >= t - e.t_m + 4 then e.drv <- Some false;
      if now >= t then (e.drv <- None; e.ph <- Idle));
  if de && e.drv <> None && e.ph <> Idle then e.conflicts <- e.conflicts + 1

let run () =
  let p = Proto.ir Endat_ext.endat_board in
  let bn = bench [ p ] [ ("clk", [ (0, uo 0) ]); ("dout", [ (0, uo 1) ]); ("de", [ (0, uo 2) ]); ("data", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let m = "endat_master" in
  let e = mk () in
  let lv n = match bn.last.(net bn n) with Some v -> v | None -> true in
  (* the bus as the master's receiver sees it: its own D while DE, else
     the encoder's driver as it comes back, else high *)
  drive bn "data" (fun now ->
      let de = lv "de" and dout = lv "dout" in
      tick e now ~clk_wire:(lv "clk") ~data_wire:(de && dout || not de) ~de;
      e.back.(now land 63) <- e.drv;
      let enc = e.back.((now - (e.delay - fwd e)) land 63) in
      let v = if de then dout else match enc with Some v -> v | None -> true in
      Some { I.value = v; enable = true });
  let w n wd v = I.write c m n (bits wd v) in
  (* 2 MHz, or the probe's ENDAT_MIN_HALF if slower (an e2e run that fits) *)
  let h0 = max 15 Endat_ext.min_half in
  w "half" 9 h0; w "mode" 3 0b000; w "pos_bits" 6 25; w "endat22" 1 1; w "max_cal" 9 40;
  let go tr =
    let t0 = bn.now in
    I.start c m tr;
    step bn;
    run_until bn (fun () -> I.status c m <> I.Busy) ~limit:200_000;
    t0
  in
  let r n = int (I.read c m n) in
  Printf.printf "endat: master -> EnDat 2.2 encoder model, CLOCK %.2f MHz\n" (30. /. float h0);
  let t0 = go "read_position" in
  check_eq "position status" show_status I.Done (I.status c m);
  check_eq "position (25 bits)" show_hex 0x2D_4F13 (r "position");
  check_eq "mode command seen: 000111" show_int 0b000111 e.mode_seen;
  let ck = edges_from bn "clk" t0 in
  let halves = List.sort_uniq compare (diffs (List.map fst ck)) in
  check_eq "CLOCK half periods (2 MHz: 250 ns = 15 cycles)" show_ints [ h0 ] halves;
  let n_falls = List.length (List.filter (fun (_, v) -> not v) ck) in
  Printf.printf "  %d clock periods; t_cal %d cycles; transaction %d cycles\n" n_falls e.t_cal (bn.now - t0);
  check "2T + 6 + S + F1 F2 + 25 + CRC5 periods, plus t_cal" (n_falls >= 2 + 6 + 1 + 2 + 25 + 5);
  check_eq "no bus conflict" show_int 0 e.conflicts;
  (* EnDat 2.1 command set: no F2 *)
  e.with_f2 <- false; w "endat22" 1 0; e.pos <- 0x1234; e.pbits <- 13; w "pos_bits" 6 13;
  ignore (go "read_position");
  check_eq "EnDat 2.1 (F1 only), 13 bits" show_hex 0x1234 (r "position");
  e.with_f2 <- true; w "endat22" 1 1; e.pos <- 0x2D_4F13; e.pbits <- 25; w "pos_bits" 6 25;
  (* errors *)
  e.f1 <- true;
  ignore (go "read_position");
  check_eq "F1 set: Encoder_error" show_status (I.Failed 2) (I.status c m);
  e.f1 <- false; e.f2 <- false;
  ignore (go "read_position");
  check_eq "F2 low: Encoder_error" show_status (I.Failed 2) (I.status c m);
  e.f2 <- true; e.bad_crc <- true;
  ignore (go "read_position");
  check_eq "bad CRC: Crc_error" show_status (I.Failed 1) (I.status c m);
  e.bad_crc <- false;
  e.silent <- true; e.ph <- Silent; e.drv <- None;
  ignore (go "read_position");
  check_eq "no encoder: No_start" show_status (I.Failed 0) (I.status c m);
  e.silent <- false; e.ph <- Idle; e.busy <- true;
  run bn 10;
  ignore (go "read_position");
  check_eq "DATA held low: Busy" show_status (I.Failed 3) (I.status c m);
  e.busy <- false;
  (* a parameter read: mode 100011, address 0xA1 *)
  w "mode" 3 0b100; w "address" 8 0xA1; w "value" 16 0;
  ignore (go "command");
  check_eq "send parameter status" show_status I.Done (I.status c m);
  check_eq "mode 100011 and address seen" show_ints [ 0b100011; 0xA1 ] [ e.mode_seen; fst e.cmd_seen ];
  check_eq "address back, parameter" show_hexes [ 0xA1; param_of 0xA1 ] [ r "rx_address"; r "rx_value" ];
  (* faster clocks and longer cables: no delay compensation *)
  let try_at half delay =
    w "half" 9 half; w "mode" 3 0; w "max_cal" 9 (min 511 (40 * 15 / half));
    e.delay <- delay; e.ph <- Idle; e.drv <- None;
    run bn 200;
    ignore (go "read_position");
    if Sys.getenv_opt "ENDAT_DBG" <> None then Printf.printf "    half %d delay %d (mode seen %x, conflicts so far %d): %s %x\n" half delay e.mode_seen e.conflicts (show_status (I.status c m)) (r "position");
    I.status c m = I.Done && r "position" = 0x2D_4F13
  in
  List.iter
    (fun half ->
      let best = ref (-1) in
      (try for d = 0 to 40 do if try_at half d then best := d else raise Exit done with Exit -> ());
      Printf.printf "  CLOCK %.2f MHz (half %d): reads right up to a round-trip delay of %d cycles (%d ns)\n" (60. /. float (2 * half)) half !best
        (!best * 50 / 3))
    (List.filter (fun h -> h >= Endat_ext.min_half) [ 15; 10; 8; 6 ]);
  check "the base clock works with 10 cycles (167 ns) of cable delay" (try_at h0 10);
  (* [~de] falls as tx releases, at the next rise, where the encoder takes
     the line: a 1-cycle overlap at round-trip delays 0 and 1 (2 per
     clock rate of the sweep) *)
  check_eq "bus conflict cycles: 2 per rate (delays 0, 1)" show_int (2 * List.length (List.filter (fun h -> h >= Endat_ext.min_half) [ 15; 10; 8; 6 ])) e.conflicts

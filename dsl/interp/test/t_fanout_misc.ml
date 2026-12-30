(* Board tests: fanout boards onewire, sent, usb_ls, wiegand, ws2812. Each
   board's own program runs against a behavioural model written here (or
   nothing: an output-only board is decoded from its pins), and the data
   and the key edges are checked against the standard the protocol cites.
   Cycles are 60 MHz; what an engine issues in n is on the wire in n + 1. *)
open Protodsl
open Dut
open Harness
module I = Interp
module B = Hardcaml.Bits

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio

(* The high pulses of an edge list: (rise, fall); and the low ones. *)
let pulses_of ~high l =
  let rec go = function
    | (a, x) :: ((b, y) :: _ as rest) when x = high && y <> high -> (a, b) :: go rest
    | _ :: rest -> go rest
    | [] -> []
  in
  go l

let show_pairs l = String.concat " " (List.map (fun (a, b) -> Printf.sprintf "%d-%d" a b) l)
(* Harness.step with fewer allocations (no VCD), for runs of millions of
   cycles: the same nets, outside drivers and edge log. *)
let fast_stepper b =
  let wires = Array.map (fun _ -> Array.make I.pins true) b.chips in
  fun () ->
    let outs = Array.map I.outputs b.chips in
    Array.iteri
      (fun c o ->
        let w = wires.(c) in
        for p = 0 to I.pins - 1 do
          let x = o.(p) in
          w.(p) <- (not x.I.enable) || x.I.value
        done)
      outs;
    Array.iteri
      (fun i (_, ends) ->
        let low = ref false in
        List.iter (fun (c, p) -> let x = outs.(c).(p) in if x.I.enable && not x.I.value then low := true) ends;
        (match b.ext.(i) b.now with Some x when x.I.enable && not x.I.value -> low := true | _ -> ());
        let v = not !low in
        List.iter (fun (c, p) -> wires.(c).(p) <- v) ends;
        (match b.last.(i) with Some l when l <> v -> b.edges.(i) <- (b.now, v) :: b.edges.(i) | _ -> ());
        b.last.(i) <- Some v)
      b.nets;
    Array.iteri (fun i c -> ignore (I.step c wires.(i))) b.chips;
    b.now <- b.now + 1

let show_bool = string_of_bool
let show_bools l = String.concat "" (List.map (fun b -> if b then "1" else "0") l)
let bits_msb w v = List.init w (fun i -> (v lsr (w - 1 - i)) land 1 = 1)
let bits_lsb w v = List.init w (fun i -> (v lsr i) land 1 = 1)
let diffs l = match l with [] -> [] | x :: rest -> fst (List.fold_left (fun (acc, p) y -> (acc @ [ y - p ], y)) ([], x) rest)

(* ---------------- WS2812 ---------------- *)

(* Data sheet: T0H 0.40 us, T1H 0.80 us, T0L 0.85 us, T1L 0.45 us (+-150
   ns), so 24 / 48 cycles high and 51 / 27 low, a bit every 75 cycles
   (1.25 us), 24 bits a LED, G R B, MSB first. The symbols run on one grid
   across the sends (one per LED): every rise is 75 cycles after the one
   before. After the last bit the line is low (RES): the strip's last
   symbol ends at r47 + 75 - 1 (issue time) = the release, where the
   300 us hold starts (S); its E is S + 17999, the end E + 1: the status
   is Done from cycle r47 + 74 + 18001 on.
   strip#2 has one pixel for a count of 2: its second stream finds none:
   Failed Underrun (0), after the first LED's 24 bits. *)
let ws2812 () =
  print_endline "ws2812: ws2812_board, strip#1 two LEDs, strip#2 an underrun";
  let bn = bench [ Proto.ir Ws2812.ws2812_board ] [ ("d1", [ (0, uo 0) ]); ("d2", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  let s1 = "strip#1" and s2 = "strip#2" in
  I.write c s1 "count" (bits 10 2);
  I.write c s2 "count" (bits 10 2);
  let px = [ 0xFF0080; 0x01A55A ] in
  List.iter (fun v -> ignore (I.push c s1 "pixels" (bits 24 v))) px;
  ignore (I.push c s2 "pixels" (bits 24 0x123456));
  I.start c s1 "show";
  I.start c s2 "show";
  let done_at = ref (-1) in
  run_until ~limit:100_000 bn (fun () ->
      if !done_at < 0 && I.status c s1 <> I.Busy then done_at := bn.now;
      I.status c s1 <> I.Busy && I.status c s2 <> I.Busy);
  check_eq "strip#1" show_status I.Done (I.status c s1);
  check_eq "strip#2: underrun" show_status (I.Failed 0) (I.status c s2);
  let p = pulses_of ~high:true (edges bn "d1") in
  check_eq "strip#1: 48 bits" show_int 48 (List.length p);
  let decoded = List.map (fun (r, f) -> f - r > 36) p in
  check_eq "strip#1: G R B, MSB first" show_bools (List.concat_map (bits_msb 24) px) decoded;
  check_eq "high widths: T0H 24, T1H 48" show_ints (List.map (fun b -> if b then 48 else 24) decoded) (List.map (fun (r, f) -> f - r) p);
  let rises = List.map fst p in
  check_eq "a bit every 75 cycles (one grid over both sends)" show_ints (List.init 47 (fun _ -> 75)) (diffs rises);
  let lows = List.map2 (fun (_, f) r -> r - f) (List.filteri (fun i _ -> i < 47) p) (List.tl rises) in
  check_eq "low widths: T0L 51, T1L 27" show_ints (List.map (fun b -> if b then 27 else 51) (List.filteri (fun i _ -> i < 47) decoded)) lows;
  let r47 = List.nth rises 47 in
  check_eq "latch: done after 300 us of low" show_int (r47 + 74 + 18001) !done_at;
  let p2 = pulses_of ~high:true (edges bn "d2") in
  check_eq "strip#2: the one LED's bits" show_bools (bits_msb 24 0x123456) (List.map (fun (r, f) -> f - r > 36) p2);
  check_eq "strip#2 rests low" show_bool false (match List.rev (edges bn "d2") with (_, v) :: _ -> v | [] -> true)

(* ---------------- SENT ---------------- *)

(* J2716 CRC4: x^4 + x^3 + x^2 + 1, seed 5, over the data nibbles, then a
   0 nibble (2010): crc' = (crc x^4 + d) mod P. Worked out here by
   polynomial division, not the protocol's table. *)
let pmod4 v =
  let r = ref v in
  for k = 7 downto 4 do
    if (!r lsr k) land 1 = 1 then r := !r lxor (0x1D lsl (k - 4))
  done;
  !r

let sent_crc ?(legacy = false) data =
  let c = List.fold_left (fun c d -> pmod4 ((c lsl 4) lor d)) 5 data in
  if legacy then c else pmod4 (c lsl 4)

(* A tick is tick_cycles = 180 cycles (3 us). Every pulse starts with a
   fall and is 5 ticks low (J2716 5.4.1: at least 4), then high; fall to
   fall: sync 56 ticks, each nibble 12 + v, the pause pad ticks. *)
let sent_board ~nibbles ~pause ~frames () =
  let bn = bench [ Proto.ir Sent.sent_board ] [ ("sent", [ (0, uo 0) ]) ] in
  let c = chip bn 0 and s = "sent_transmitter" in
  I.write c s "tick_cycles" (bits 16 180);
  I.write c s "num_nibbles" (bits 3 nibbles);
  I.write c s "pause_en" (bits 1 (if pause > 0 then 1 else 0));
  I.write c s "frame_ticks" (bits 10 pause);
  I.write c s "legacy_crc" (bits 1 0);
  List.iter (fun w -> ignore (I.push c s "tx_frames" (bits 28 w))) frames;
  I.start c s "transmit";
  run bn (List.length frames * 1100 * 180);
  let falls = List.filter_map (fun (t, v) -> if v then None else Some t) (edges bn "sent") in
  let lows = pulses_of ~high:false (edges bn "sent") in
  (bn, c, falls, lows)

let nibbles_of ~n w = List.init 7 (fun i -> (w lsr (24 - (4 * i))) land 0xF) |> fun l -> (List.hd l, List.filteri (fun i _ -> i < n) (List.tl l))

let sent_plain () =
  print_endline "sent: sent_board, 6 data nibbles, no pause";
  let w = 0x3123ABF in
  let _, c, falls, lows = sent_board ~nibbles:6 ~pause:0 ~frames:[ w ] () in
  let status, data = nibbles_of ~n:6 w in
  let crc = sent_crc data in
  let want = [ 56; 12 + status ] @ List.map (fun d -> 12 + d) data @ [ 12 + crc ] in
  let d = diffs falls in
  check "fall to fall: whole ticks" (List.for_all (fun x -> x mod 180 = 0) d);
  check_eq "pulses in ticks: sync, status, data, CRC" show_ints want (List.map (fun x -> x / 180) d);
  check_eq "CRC4 (J2716 5.4.2.4, worked by hand)" show_int 0x2 crc;
  check_eq "every low: 5 ticks" show_ints (List.map (fun _ -> 900) lows) (List.map (fun (f, r) -> r - f) lows);
  check_eq "still serving" show_status I.Busy (I.status c "sent_transmitter")

(* Pause (J2716 5.4.2.5): frame_ticks 280 from one sync fall to the next,
   the pause pulse 280 - used ticks; 3 data nibbles (the upper ones). After
   the last frame a 5-tick low closes the pause. *)
let sent_pause () =
  print_endline "sent: sent_board, 3 data nibbles, pause to 280 ticks, two frames";
  let ws = [ 0x5A1C000; 0x0F00777 ] in
  let _, _, falls, _ = sent_board ~nibbles:3 ~pause:280 ~frames:ws () in
  let frame w =
    let status, data = nibbles_of ~n:3 w in
    let body = [ 56; 12 + status ] @ List.map (fun d -> 12 + d) data @ [ 12 + sent_crc data ] in
    body @ [ 280 - List.fold_left ( + ) 0 body ]
  in
  let want = List.concat_map frame ws in
  check_eq "pulses in ticks, pause included" show_ints want (List.map (fun x -> x / 180) (diffs falls));
  let syncs = List.filteri (fun i _ -> i = 0 || i = 7) falls in
  check_eq "sync to sync: 280 ticks" show_ints [ 280 * 180 ] (diffs syncs)

(* ---------------- Wiegand ---------------- *)

(* A reader model (SIA AC-01): a bit is a 50 us (3000-cycle) low pulse on
   DATA0 (0) or DATA1 (1), one every 200 us (T_pi's minimum, 12000 cycles
   fall to fall), H10301 26 bits MSB first: P_even (even over bits 0..12),
   facility(8), card(16), P_odd (odd over bits 13..25). The board's machine
   starts in Resync: 25 ms quiet from reset (stable from cycle 1.5M), so
   frames start at 1.51M. A frame ends after 25 ms with both lines high:
   the report comes 25 ms (1.5M cycles) after the last pulse ends, plus
   the steps (a few tens of cycles). Report: status(3) count(5)
   facility(8) card(16). *)
type wpulse = { at : int; line : int; width : int }

let h10301 ?(bad_parity = false) fac card =
  let mid = bits_msb 8 fac @ bits_msb 16 card in
  let x l = List.fold_left ( <> ) false l in
  let pe = x (List.filteri (fun i _ -> i < 12) mid) and po = not (x (List.filteri (fun i _ -> i >= 12) mid)) in
  ((if bad_parity then not pe else pe) :: mid) @ [ po ]

let wiegand_bench pulses =
  let bn = bench [ Proto.ir Wiegand.wiegand_board ] [ ("d0", [ (0, ui 0) ]); ("d1", [ (0, ui 1) ]) ] in
  let on line c = List.exists (fun p -> p.line = line && c >= p.at && c < p.at + p.width) pulses in
  drive bn "d0" (fun c -> if on 0 c then Some { I.value = false; enable = true } else None);
  drive bn "d1" (fun c -> if on 1 c then Some { I.value = false; enable = true } else None);
  let c = chip bn 0 in
  I.start c "wiegand_reader" "read_cards";
  (bn, c)

let frame_pulses ~at bs = List.mapi (fun k b -> { at = at + (12000 * k); line = (if b then 1 else 0); width = 3000 }) bs

(* Run to [until], logging (cycle, word) of each report as it is pushed. *)
let reports bn c until =
  let log = ref [] and step = fast_stepper bn in
  while bn.now < until do
    step ();
    match I.pop c "wiegand_reader" "rx_cards" with Some w -> log := (bn.now - 1, int w) :: !log | None -> ()
  done;
  List.rev !log

let report_word st count fac card = (st lsl 29) lor (count lsl 24) lor (fac lsl 16) lor card
let show_reports l = String.concat " " (List.map (Printf.sprintf "0x%08x") l)

(* A good card, then both lines low at once (a line fault: the ~on, at
   once, from Idle). *)
let wiegand_good () =
  print_endline "wiegand: wiegand_board, card 90:4660 then a line fault (reader model)";
  let at = 1_510_000 in
  let bs = h10301 90 0x1234 in
  let last_end = at + (12000 * 25) + 3000 in
  let fault = last_end + 1_600_000 in
  let ps = frame_pulses ~at bs @ [ { at = fault; line = 0; width = 3000 }; { at = fault; line = 1; width = 3000 } ] in
  let bn, c = wiegand_bench ps in
  let r = reports bn c (fault + 1000) in
  check_eq "reports: good card, line fault" show_reports
    [ report_word 0 26 90 0x1234; report_word 5 0 0 0 ]
    (List.map snd r);
  match r with
  | [ (t1, _); (t2, _) ] ->
      check "end of frame: reported 25 ms (+ under 64 cycles) after the last pulse" (t1 >= last_end + 1_500_000 && t1 < last_end + 1_500_064);
      check "line fault: reported within 64 cycles of both lows" (t2 > fault && t2 < fault + 64)
  | _ -> ()

(* A card with P_even flipped, then a 10 us pulse (under the 15 us the
   reader accepts): Bad_pulse at once, with count 0. *)
let wiegand_errors () =
  print_endline "wiegand: a parity error, then a pulse too short (reader model)";
  let at = 1_510_000 in
  let bs = h10301 ~bad_parity:true 7 0xBEEF in
  let last_end = at + (12000 * 25) + 3000 in
  let short = last_end + 1_600_000 in
  let ps = frame_pulses ~at bs @ [ { at = short; line = 1; width = 600 } ] in
  let bn, c = wiegand_bench ps in
  let r = reports bn c (short + 2000) in
  (* the frame's bits are kept: frame[24:1] is facility and card *)
  check_eq "reports: bad parity, bad pulse" show_reports
    [ report_word 1 26 7 0xBEEF; report_word 4 0 0 0 ]
    (List.map snd r);
  match r with
  | [ _; (t2, _) ] -> check "bad pulse: reported as the short pulse ends" (t2 > short + 600 && t2 < short + 600 + 64)
  | _ -> ()

(* Timing the bench: 400k idle cycles. *)
let idle_speed () =
  let bn = bench [ Proto.ir Sent.sent_board ] [ ("sent", [ (0, uo 0) ]) ] in
  let t0 = Sys.time () in
  run bn 400_000;
  let t1 = Sys.time () in
  let c = chip bn 0 in
  let lv = Array.make 24 true in
  for _ = 1 to 400_000 do
    ignore (I.step c lv)
  done;
  Printf.printf "  bench %.2f s, bare step %.2f s\n" (t1 -. t0) (Sys.time () -. t1)

(* ---------------- 1-Wire ---------------- *)

(* AN27 CRC-8 (x^8 + x^5 + x^4 + 1), the usual reflected byte loop. *)
let crc8 bytes =
  List.fold_left
    (fun c b ->
      let c = ref (c lxor b) in
      for _ = 1 to 8 do
        c := if !c land 1 = 1 then (!c lsr 1) lxor 0x8C else !c lsr 1
      done;
      !c)
    0 bytes

let rom_of bytes7 = let b = bytes7 @ [ crc8 bytes7 ] in Array.init 64 (fun i -> (List.nth b (i / 8) lsr (i mod 8)) land 1 = 1)
let rom_bits64 rom = B.concat_msb (List.init 64 (fun i -> B.of_bool rom.(63 - i)))

(* A device at standard speed (AN126), on the net level of the cycle
   before. Reset: the bus low for 400 us or more (the master holds 480);
   30 us after the release it pulls low for 120 us (presence; the master
   reads at 70 us). A slot starts at the master's fall: the device reads
   the bus 30 us (1800 cycles) after it (a master's 0 is low 60 us, a 1
   6 us), or sends a 0 by holding the bus low until then (the master reads
   at 14.9 us). ROM commands CC (skip), 55 (match), F0 (search, AN187);
   function BE sends [scratch] (bytes, LSB first). *)
type ow = {
  rom : bool array;
  mutable scratch : int list;
  mutable mode : [ `Off | `Read of int * bool list * (bool list -> unit) | `Write of bool list * (unit -> unit) ];
  mutable prev : bool;
  mutable line_fell : int;
  mutable hold : int; (* drive low before this cycle *)
  mutable presence : int * int;
  mutable sample : int;
  mutable log : string list;
}

let ow_device rom scratch =
  { rom; scratch; mode = `Off; prev = true; line_fell = 0; hold = 0; presence = (-1, -1); sample = -1; log = [] }

let byte_of bs = List.fold_left (fun (a, i) b -> ((if b then a lor (1 lsl i) else a), i + 1)) (0, 0) bs |> fst

let rec ow_rom d =
  d.mode <-
    `Read
      ( 8,
        [],
        fun bs ->
          let cmd = byte_of bs in
          d.log <- Printf.sprintf "rom %02X" cmd :: d.log;
          match cmd with
          | 0xCC -> ow_func d
          | 0x55 ->
              d.mode <-
                `Read
                  ( 64,
                    [],
                    fun bs ->
                      if Array.to_list d.rom = bs then (d.log <- "matched" :: d.log; ow_func d)
                      else (d.log <- "not me" :: d.log; d.mode <- `Off) )
          | 0xF0 -> ow_search d 0
          | _ -> d.mode <- `Off )

and ow_func d =
  d.mode <-
    `Read
      ( 8,
        [],
        fun bs ->
          let f = byte_of bs in
          d.log <- Printf.sprintf "func %02X" f :: d.log;
          if f = 0xBE then d.mode <- `Write (List.concat_map (bits_lsb 8) d.scratch, fun () -> d.mode <- `Off) else d.mode <- `Off )

and ow_search d i =
  if i = 64 then (d.log <- "searched" :: d.log; d.mode <- `Off)
  else
    d.mode <-
      `Write
        ( [ d.rom.(i); not d.rom.(i) ],
          fun () ->
            d.mode <-
              `Read (1, [], fun bs -> if List.hd bs = d.rom.(i) then ow_search d (i + 1) else (d.log <- Printf.sprintf "out at %d" i :: d.log; d.mode <- `Off))
        )

(* One cycle [c]: [l] the bus in c - 1. True: drive low in c. *)
let ow_tick d c l =
  let t = c - 1 in
  let p0, p1 = d.presence in
  let in_presence = t >= p0 && t < p1 + 2 in
  if d.prev && not l then (
    d.line_fell <- t;
    if (not in_presence) && t >= d.hold then
      match d.mode with
      | `Read _ -> d.sample <- t + 1800
      | `Write (b :: rest, k) ->
          if not b then d.hold <- t + 1800;
          if rest = [] then k () else d.mode <- `Write (rest, k)
      | `Write ([], k) -> k ()
      | `Off -> ());
  if l && (not d.prev) && t - d.line_fell >= 24_000 then (
    (* a reset: presence, then a ROM command *)
    d.presence <- (t + 1800, t + 1800 + 7200);
    d.hold <- 0;
    d.sample <- -1;
    ow_rom d);
  if t = d.sample then (
    d.sample <- -1;
    match d.mode with
    | `Read (n, acc, k) ->
        let acc = acc @ [ l ] in
        if List.length acc = n then k acc else d.mode <- `Read (n, acc, k)
    | _ -> ());
  d.prev <- l;
  let p0, p1 = d.presence in
  c < d.hold || (c >= p0 && c < p1)

let ow_bench devs =
  let bn = bench [ Proto.ir Onewire.onewire_board ] [ ("dq", [ (0, uio 0) ]); ("spu", [ (0, uo 0) ]) ] in
  let dq = net bn "dq" in
  drive bn "dq" (fun c ->
      let l = match bn.last.(dq) with Some v -> v | None -> true in
      let low = List.fold_left (fun acc d -> ow_tick d c l || acc) false devs in
      if low then Some { I.value = false; enable = true } else None);
  (bn, chip bn 0)

let ow_run bn c tr =
  I.start c "onewire_master" tr;
  let step = fast_stepper bn in
  step ();
  let n = ref 0 in
  while I.status c "onewire_master" = I.Busy do
    if !n > 3_000_000 then failwith "1-wire: master still busy";
    step ();
    incr n
  done;
  (* the end's rest reaches the pins a cycle later *)
  step ();
  step ()

let m = "onewire_master"
let ow_rom_a = rom_of [ 0x28; 0x11; 0x22; 0x33; 0x44; 0x55; 0x66 ]
let ow_rom_b = rom_of [ 0x28; 0x13; 0x22; 0x33; 0x44; 0x55; 0x66 ] (* differs from A first at bit 9 *)

(* Match ROM (55) of A, then BE and 9 bytes read with crc_last: the 8
   scratchpad bytes are pushed, the 9th is their AN27 CRC (worked out
   here), crc_ok 1. B, also on the bus, drops out at the match. Then the
   same with a corrupted CRC byte: crc_ok 0. AN126 standard timings on
   the wire: reset low 480 us (28800 cycles); a write-1 slot low 6 us
   (360), a write-0 low 60 us (3600); a slot every 70 us (4200). *)
let onewire_match () =
  print_endline "1-wire: onewire_board, Match ROM + scratchpad with CRC-8; two device models";
  let scratch = [ 0x50; 0x05; 0x4B; 0x46; 0x7F; 0xFF; 0x0C; 0x10 ] in
  let a = ow_device ow_rom_a (scratch @ [ crc8 scratch ]) and b = ow_device ow_rom_b [ 1; 2; 3 ] in
  let bn, c = ow_bench [ a; b ] in
  I.write c m "rom_command" (bits 2 1);
  I.write c m "rom" (rom_bits64 ow_rom_a);
  I.write c m "writes" (bits 8 1);
  I.write c m "reads" (bits 8 9);
  I.write c m "crc_last" (bits 1 1);
  I.write c m "pullup" (bits 26 0);
  ignore (I.push c m "tx_bytes" (bits 8 0xBE));
  ow_run bn c "command";
  check_eq "master" show_status I.Done (I.status c m);
  check_eq "scratchpad" show_hexes scratch (drain c m "rx_bytes");
  check_eq "crc_ok" show_int 1 (int (I.read c m "crc_ok"));
  check_eq "A's log" (String.concat ", ") [ "rom 55"; "matched"; "func BE" ] (List.rev a.log);
  check_eq "B's log" (String.concat ", ") [ "rom 55"; "not me" ] (List.rev b.log);
  let lows = pulses_of ~high:false (edges bn "dq") in
  (* the core: the reset's low segments, 480 us exactly; the old model:
     drive low; hold 480 us; drive released: the release lands at the
     next hold's S, a cycle after the hold's E: 480 us + 1 cycle *)
  check_either "reset: low 480 us" show_int ~core:28800 ~old:28801 (let f, r = List.hd lows in r - f);
  (* the master's slots after the presence pulse: 55 LSB first = 1 0 1 0 1 0 1 0 *)
  let slots = List.filteri (fun i _ -> i >= 2 && i < 10) lows in
  check_eq "ROM command slots: low 6 / 60 us" show_ints [ 360; 3600; 360; 3600; 360; 3600; 360; 3600 ] (List.map (fun (f, r) -> r - f) slots);
  check_eq "a slot every 70 us" show_ints (List.init 7 (fun _ -> 4200)) (diffs (List.map fst slots));
  (* a bad CRC byte, 2 bytes and the CRC *)
  a.scratch <- [ 0x12; 0x34; crc8 [ 0x12; 0x34 ] lxor 0x01 ];
  a.log <- [];
  I.write c m "reads" (bits 8 3);
  ignore (I.push c m "tx_bytes" (bits 8 0xBE));
  ow_run bn c "command";
  check_eq "bad CRC: master" show_status I.Done (I.status c m);
  check_eq "bad CRC: bytes" show_hexes [ 0x12; 0x34 ] (drain c m "rx_bytes");
  check_eq "bad CRC: crc_ok" show_int 0 (int (I.read c m "crc_ok"))

(* Skip ROM, Convert T (44) with the strong pullup for 100 us (6000
   cycles): DS18B20 "Powering": on within 10 us of the last slot's end
   (once the bus is high). No device: No_presence (1). *)
let onewire_pullup () =
  print_endline "1-wire: Skip ROM, Convert T with the strong pullup; then no device";
  let a = ow_device ow_rom_a [] in
  let bn, c = ow_bench [ a ] in
  I.write c m "rom_command" (bits 2 0);
  I.write c m "writes" (bits 8 1);
  I.write c m "reads" (bits 8 0);
  I.write c m "pullup" (bits 26 6000);
  ignore (I.push c m "tx_bytes" (bits 8 0x44));
  ow_run bn c "command";
  check_eq "master" show_status I.Done (I.status c m);
  check_eq "device's log" (String.concat ", ") [ "rom CC"; "func 44" ] (List.rev a.log);
  (* 44's last bit is a 0 slot: low 60 us, then 10 us of recovery, which
     is still the slot: issued at c (on the wire at c + 1), the send
     releases at c + 4200; the wait (is dq high) starts there and acts at
     once, drive spu high (c + 4201), hold: S = c + 4202; spu on the wire
     at c + 4203 = the fall on the wire + 4202. High for the hold
     (6000), the drive low (1) and the branch on reads (2): the end's rest
     lands with the drive: 6003 cycles. *)
  let last_fall = match List.rev (edges bn "dq") with (_, true) :: (t, false) :: _ -> t | _ -> -1 in
  (match edges bn "spu" with
  | [ (on, true); (off, false) ] ->
      (* the core: spu put at the last slot's end as the port drains
         (once dq reads high), 3 cycles after it *)
      check_either "spu on 2..3 cycles after the last slot's end (DS18B20: within 10 us)" show_int ~core:(last_fall + 4203) ~old:(last_fall + 4202) on;
      check_eq "spu for 6000 cycles and 3 of steps" show_int 6003 (off - on)
  | l -> check_eq "spu edges" show_edges [] l);
  let bn, c = ow_bench [] in
  ow_run bn c "reset";
  check_eq "no device: No_presence" show_status (I.Failed 1) (I.status c m)

(* AN187 search over A and B: they first differ at ROM bit 9 (A 0, B 1:
   0x11 and 0x13 in byte 1), and again in the CRC byte, where B has
   dropped out. Pass 1 takes 0 at the discrepancy: A, last 0; pass 2 takes
   1 there: B, last 1 (no discrepancy left); pass 3: Search_done (4). Each
   id's CRC-8 checks on chip. *)
let onewire_search () =
  print_endline "1-wire: ROM search over two device models (AN187)";
  let a = ow_device ow_rom_a [] and b = ow_device ow_rom_b [] in
  let bn, c = ow_bench [ a; b ] in
  I.write c m "alarm" (bits 1 0);
  let found () = let v = I.read c m "found" in Array.init 64 (fun i -> B.to_bool (B.bit v i)) in
  ow_run bn c "search_first";
  check_eq "pass 1" show_status I.Done (I.status c m);
  check "pass 1 found A" (found () = ow_rom_a);
  check_eq "pass 1: last" show_int 0 (int (I.read c m "last"));
  check_eq "B dropped out at bit 9" (String.concat ", ") [ "rom F0"; "out at 9" ] (List.rev b.log);
  check_eq "A went through" (String.concat ", ") [ "rom F0"; "searched" ] (List.rev a.log);
  ow_run bn c "search_next";
  check_eq "pass 2" show_status I.Done (I.status c m);
  check "pass 2 found B" (found () = ow_rom_b);
  check_eq "pass 2: last" show_int 1 (int (I.read c m "last"));
  ow_run bn c "search_next";
  check_eq "pass 3: Search_done" show_status (I.Failed 4) (I.status c m)

(* ---------------- USB low speed ---------------- *)

(* The bus (USB 2.0 7.1.1, 7.1.5): D- pulled up by the device's 1.5k, D+
   pulled down by the host's 15k; push-pull drivers. J = D- high, D+ low;
   K = D+ high, D- low; SE0 both low. 40 cycles a bit (1.5 Mbit/s).
   On the wire (7.1.8, 7.1.9): NRZI from J (0 = a change), a 0 stuffed
   after six 1s (also before EOP), fields LSB first, CRCs x^n-1 first,
   EOP = SE0 2 bits then J 1 bit. *)
type ustage = Tx of (bool * bool) list | Gap of int | Rx of int * (upkt -> unit)

and upkt = { sop : int; se0 : int; j_at : int; bits : bool list; stuff_ok : bool; on_grid : bool }

let usb_j = (false, true) and usb_k = (true, false) and usb_se0 = (false, false)

let usb_crc5 bits =
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr 4) land 1 = 1) in ((r lsl 1) lxor if f then 0x05 else 0) land 0x1F) 0x1F bits in
  bits_msb 5 (r lxor 0x1F)

let usb_crc16 bits =
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr 15) land 1 = 1) in ((r lsl 1) lxor if f then 0x8005 else 0) land 0xFFFF) 0xFFFF bits in
  bits_msb 16 (r lxor 0xFFFF)

let pid_bits p = bits_lsb 8 ((lnot p land 0xF) lsl 4 lor p)
let sync_bits = bits_lsb 8 0x80
let token pid ~addr ~endp = let f = bits_lsb 7 addr @ bits_lsb 4 endp in sync_bits @ pid_bits pid @ f @ usb_crc5 f
let data_pkt pid bytes = let d = List.concat_map (bits_lsb 8) bytes in sync_bits @ pid_bits pid @ d @ usb_crc16 d
let handshake_pkt pid = sync_bits @ pid_bits pid

let rec bytes_of = function
  | [] -> []
  | l -> byte_of (List.filteri (fun i _ -> i < 8) l) :: bytes_of (List.filteri (fun i _ -> i >= 8) l)

(* Stuff, NRZI from J, then EOP. *)
let usb_states bits =
  let rec stuff run = function
    | [] -> if run = 6 then [ false ] else []
    | b :: rest -> if run = 6 then false :: stuff 0 (b :: rest) else b :: stuff (if b then run + 1 else 0) rest
  in
  let _, l = List.fold_left (fun (lv, acc) b -> let lv = if b then lv else if lv = usb_j then usb_k else usb_j in (lv, lv :: acc)) (usb_j, []) (stuff 0 bits) in
  List.rev l @ [ usb_se0; usb_se0; usb_j ]

let unstuff bits =
  let rec go run ok = function
    | [] -> ([], ok)
    | b :: rest ->
        if run = 6 then go 0 (ok && not b) rest
        else let l, ok = go (if b then run + 1 else 0) ok rest in (b :: l, ok)
  in
  go 0 true bits

(* The host: its stages, driving or reading the bus a cycle at a time. *)
type uhost = {
  mutable stages : ustage list;
  mutable since : int;
  mutable sop : int;
  mutable states : (bool * bool) list;
  mutable se0_at : int;
  mutable trans : int list;
  mutable prev : bool * bool;
}

let usb_drive h now =
  match h.stages with
  | Tx l :: _ -> let k = (now - h.since) / 40 in if k < List.length l then Some (List.nth l k) else None
  | _ -> None

let next_stage h now = h.stages <- List.tl h.stages; h.since <- now + 1; h.sop <- -1; h.states <- []; h.se0_at <- -1; h.trans <- []

let usb_observe h now lv =
  (match h.stages with
  | Tx l :: _ -> if now - h.since + 1 >= 40 * List.length l then next_stage h now
  | Gap n :: _ -> if now - h.since + 1 >= n then next_stage h now
  | Rx (timeout, k) :: _ ->
      if lv <> h.prev then h.trans <- now :: h.trans;
      if h.sop < 0 then (
        if lv = usb_k then (h.sop <- now; h.trans <- [ now ])
        else if now - h.since > timeout then (k { sop = -1; se0 = -1; j_at = -1; bits = []; stuff_ok = false; on_grid = false }; next_stage h now))
      else if h.se0_at < 0 then (
        if (now - h.sop) mod 40 = 20 then h.states <- h.states @ [ lv ];
        if lv = usb_se0 then h.se0_at <- now)
      else if lv = usb_j then (
        let levels = List.filter (fun s -> s <> usb_se0) h.states in
        let _, raw = List.fold_left (fun (p, acc) s -> (s, (s = p) :: acc)) (usb_j, []) levels in
        let bits, stuff_ok = unstuff (List.rev raw) in
        (* the J after SE0 is timed by the EOP's hold and drives, not the grid *)
        let on_grid = List.for_all (fun t -> t > h.se0_at || (t - h.sop) mod 40 = 0) h.trans in
        k { sop = h.sop; se0 = h.se0_at; j_at = now; bits; stuff_ok; on_grid };
        next_stage h now)
  | [] -> ());
  h.prev <- lv

(* One chip and the host: D+ on uio 0, D- on uio 1. *)
let usb_run c h ~cycles =
  let conflicts = ref 0 in
  let lv = Array.make I.pins true in
  for _ = 1 to cycles do
    let now = I.cycle c in
    let o = I.outputs c in
    let dp, dm =
      match usb_drive h now with
      | Some (p, m) ->
          if o.(16).I.enable || o.(17).I.enable then incr conflicts;
          (p, m)
      | None ->
          ((if o.(16).I.enable then o.(16).I.value else false), if o.(17).I.enable then o.(17).I.value else true)
    in
    lv.(16) <- dp;
    lv.(17) <- dm;
    ignore (I.step c lv);
    usb_observe h now (dp, dm)
  done;
  !conflicts

(* A bus reset (SE0 for 10 us: the device sees reset after 2.5 us,
   7.1.7.5; a host holds it 10 ms, shortened here), then a control
   transfer's SETUP stage to address 0 (GET_DESCRIPTOR, wLength 64: the
   well-known capture C3 80 06 00 01 00 00 40 00 DD 94) and ACK; an IN on
   EP0 with a 4-byte packet queued (DATA1, the toggle after SETUP, 8.5.3)
   and the host's ACK; an IN on EP1 with nothing queued: NAK. *)
let usb_ls () =
  print_endline "usb_ls: usb_ls_board vs a low-speed host model";
  let setup = [ 0x80; 0x06; 0x00; 0x01; 0x00; 0x00; 0x40; 0x00 ] in
  check_eq "host model: SETUP token addr 0 ep 0 (2D 00 10)" show_hexes [ 0x2D; 0x00; 0x10 ] (bytes_of (List.filteri (fun i _ -> i >= 8) (token 0xD ~addr:0 ~endp:0)));
  check_eq "host model: DATA0 with its CRC16" show_hexes (0xC3 :: setup @ [ 0xDD; 0x94 ]) (bytes_of (List.filteri (fun i _ -> i >= 8) (data_pkt 0x3 setup)));
  let c = I.create (Proto.ir Usb_ls.usb_ls_board) in
  let d = "usb_device" in
  ignore (I.push c d "ep0_in" (B.concat_msb [ bits 4 4; B.of_int64 ~width:64 0x01100112L ]));
  I.start c d "serve";
  let got = ref [] in
  let rx name = Rx (400, fun p -> got := (name, p) :: !got) in
  let reset = List.init 15 (fun _ -> usb_se0) in
  let h =
    {
      stages =
        [ Gap 100; Tx reset; Gap 400; Tx (usb_states (token 0xD ~addr:0 ~endp:0)); Gap 160; Tx (usb_states (data_pkt 0x3 setup)); rx "ack";
          Gap 400; Tx (usb_states (token 0x9 ~addr:0 ~endp:0)); rx "data1"; Gap 120; Tx (usb_states (handshake_pkt 0x2)); Gap 400;
          Tx (usb_states (token 0x9 ~addr:0 ~endp:1)); rx "nak"; Gap 1000 ];
      since = 0;
      sop = -1;
      states = [];
      se0_at = -1;
      trans = [];
      prev = usb_j;
    }
  in
  let host_eops = ref [] in
  let conflicts = usb_run c h ~cycles:20_000 in
  ignore host_eops;
  check_eq "no bus conflicts" show_int 0 conflicts;
  check_eq "device" show_status I.Busy (I.status c d);
  check_eq "events: reset, SETUP (good, 10 bytes), IN EP0 ACKed" show_hexes [ 0x100; 0x58A; 0x400 ] (drain c d "events");
  check_eq "out_bytes: the SETUP data and its CRC" show_hexes (setup @ [ 0xDD; 0x94 ]) (drain c d "out_bytes");
  let pkt n = List.assoc n !got in
  List.iter
    (fun (n, want) ->
      let p = pkt n in
      check_eq (n ^ ": bytes (SYNC first)") show_hexes want (bytes_of p.bits);
      check (n ^ ": stuffing right, every edge on the 40-cycle grid") (p.stuff_ok && p.on_grid);
      (* SE0 = the 2-bit hold + the two drives' cycles before the next
         hold's S, where they land: 82 cycles, 1.367 us; USB 2.0 Table
         7-15, a low-speed source's EOP SE0 (T_LEOPT): 1.25 to 1.50 us *)
      check_eq (n ^ ": EOP SE0 82 cycles (2 bit times + 2 drives)") show_int 82 (p.j_at - p.se0);
      check (n ^ ": EOP SE0 within T_LEOPT 1.25 .. 1.50 us (75 .. 90 cycles)") (p.j_at - p.se0 >= 75 && p.j_at - p.se0 <= 90))
    [ ("ack", [ 0x80; 0xD2 ]);
      ("data1", [ 0x80; 0x4B; 0x12; 0x01; 0x10; 0x01 ] @ bytes_of (usb_crc16 (List.concat_map (bits_lsb 8) [ 0x12; 0x01; 0x10; 0x01 ])));
      ("nak", [ 0x80; 0x5A ]) ];
  (* 7.1.18.1: the device answers 2 to 6.5 bit times after the EOP's end
     (the host's SE0 to J); [respond] holds 2 bit times *)
  let tx_end k = (* the host's packet before rx stage k ends with its J bit: its SE0->J *) k in
  ignore tx_end;
  List.iter
    (fun n ->
      let p = pkt n in
      Printf.printf "  (%s: SOP at %d)\n" n p.sop)
    [ "ack"; "data1"; "nak" ]

let tests =
  [ ("usb_ls", usb_ls); ("idle_speed", idle_speed); ("ws2812", ws2812); ("sent_plain", sent_plain); ("sent_pause", sent_pause); ("wiegand_good", wiegand_good);
    ("wiegand_errors", wiegand_errors); ("onewire_match", onewire_match); ("onewire_pullup", onewire_pullup);
    ("onewire_search", onewire_search) ]

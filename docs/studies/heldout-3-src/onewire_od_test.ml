(* 1-Wire overdrive: the master against a behavioural device model with
   both speeds (DS2431 data sheet AC characteristics):
   - standard: a write is sampled 30 us after the fall (tW1L <= 15,
     tW0L >= 60), a 0 read slot held low 30 us, presence 30 us after the
     reset's release for 120 us (tPDH 15..60, tPDL 60..240), a low of
     >= 400 us (tRSTL 480 min, devices detect from ~ 400) resets to standard.
   - overdrive: a write sampled 3.5 us after the fall (tW1L od 1..2,
     tW0L od 6..16), a 0 read slot held low 3 us (master samples at 2),
     presence 2.5 us after the release for 10 us (tPDH od 2..6, tPDL od
     8..24), a low of >= 48 us is an overdrive reset (tRSTL od 48..80).
   Cycles are 60 MHz (1 us = 60). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio
let m = "onewire_od_master"
let bits_lsb w v = List.init w (fun i -> (v lsr i) land 1 = 1)
let byte_of bs = List.fold_left (fun (a, i) b -> ((if b then a lor (1 lsl i) else a), i + 1)) (0, 0) bs |> fst

type dev = {
  data : int list;
  mutable od : bool;
  mutable mode : [ `Off | `Read of int * bool list * (bool list -> unit) | `Write of bool list ];
  mutable prev : bool;
  mutable fell : int;
  mutable fell_od : bool; (* the speed when the bus fell: a slot that switches speed is not a reset *)
  mutable hold : int;
  mutable presence : int * int;
  mutable sample : int;
  mutable log : string list;
}

let device data = { data; od = false; mode = `Off; prev = true; fell = 0; fell_od = false; hold = 0; presence = (-1, -1); sample = -1; log = [] }
let say d s = d.log <- s :: d.log

let rec rom d =
  d.mode <-
    `Read
      ( 8,
        [],
        fun bs ->
          let c = byte_of bs in
          say d (Printf.sprintf "rom %02X%s" c (if d.od then " od" else ""));
          match c with
          | 0x3C -> d.od <- true; func d
          | 0xCC -> func d
          | _ -> d.mode <- `Off )

and func d =
  d.mode <-
    `Read
      ( 8,
        [],
        fun bs ->
          let f = byte_of bs in
          say d (Printf.sprintf "func %02X%s" f (if d.od then " od" else ""));
          if f = 0xBE then d.mode <- `Write (List.concat_map (bits_lsb 8) d.data) else d.mode <- `Off )

(* cycle [c], [l] the bus in c - 1; true: pull low in c *)
let tick d c l =
  let t = c - 1 in
  let us x = x * 60 in
  let p0, p1 = d.presence in
  let in_presence = t >= p0 && t < p1 + 2 in
  if d.prev && not l then (
    d.fell <- t;
    d.fell_od <- d.od;
    if (not in_presence) && t >= d.hold then
      match d.mode with
      | `Read _ -> d.sample <- t + if d.od then 210 else us 30
      | `Write (b :: rest) ->
          if not b then d.hold <- t + (if d.od then us 3 else us 30);
          d.mode <- `Write rest
      | `Write [] | `Off -> ());
  if l && not d.prev then begin
    let low = t - d.fell in
    if low >= us 400 then (d.od <- false; say d "reset");
    if low >= us 400 || (d.od && d.fell_od && low >= us 48) then (
      if low < us 400 then say d "od reset";
      let p = if d.od then 150 else us 30 and w = if d.od then us 10 else us 120 in
      d.presence <- (t + p, t + p + w);
      d.hold <- 0;
      d.sample <- -1;
      rom d)
  end;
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

let mk devs =
  let bn = bench [ Proto.ir Onewire_od.onewire_od_board ] [ ("dq", [ (0, uio 0) ]) ] in
  let dq = net bn "dq" in
  drive bn "dq" (fun c ->
      let l = match bn.last.(dq) with Some v -> v | None -> true in
      let low = List.fold_left (fun acc d -> tick d c l || acc) false devs in
      if low then Some { I.value = false; enable = true } else None);
  (bn, chip bn 0)

let go bn c tr =
  let t0 = bn.now in
  I.start c m tr;
  run bn 1;
  run_until ~limit:2_000_000 bn (fun () -> I.status c m <> I.Busy);
  run bn 2;
  t0

let lows_from bn t0 =
  let rec go = function (a, false) :: ((b, true) :: _ as r) -> (a, b - a) :: go r | _ :: r -> go r | [] -> [] in
  go (edges_from bn "dq" t0)

let diffs l = match l with [] -> [] | x :: r -> fst (List.fold_left (fun (acc, p) y -> (acc @ [ y - p ], y)) ([], x) r)

let run () =
  print_endline "onewire_od: Overdrive Skip ROM at standard speed, then overdrive slots; overdrive reset; standard reset";
  let data = [ 0x12; 0xA5; 0x00; 0xFF ] in
  let d = device data in
  let bn, c = mk [ d ] in
  I.write c m "writes" (bits 8 1);
  I.write c m "reads" (bits 8 4);
  ignore (I.push c m "tx_bytes" (bits 8 0xBE));
  let t0 = go bn c "enter_overdrive" in
  check_eq "enter_overdrive" show_status I.Done (I.status c m);
  check_eq "read bytes" show_hexes data (drain c m "rx_bytes");
  check_eq "device log" (String.concat ", ") [ "reset"; "rom 3C"; "func BE od" ] (List.rev d.log);
  let lows = lows_from bn t0 in
  (* reset low H 480 us (+1: the release lands a cycle after the hold) *)
  check_eq "standard reset low 480 us" show_int 28801 (snd (List.hd lows));
  (* 3C LSB first = 0 0 1 1 1 1 0 0: standard C 60 / A 6 us *)
  let rom = List.filteri (fun i _ -> i >= 2 && i < 10) lows in
  check_eq "3C at standard: low 60/6 us" show_ints [ 3600; 3600; 360; 360; 360; 360; 3600; 3600 ] (List.map snd rom);
  check_eq "standard slot 70 us" show_ints (List.init 7 (fun _ -> 4200)) (diffs (List.map fst rom));
  (* BE LSB first = 0 1 1 1 1 1 0 1 at overdrive: C 7.5 us (450) / A 1 us (60) *)
  let fb = List.filteri (fun i _ -> i >= 10 && i < 18) lows in
  check_eq "BE at overdrive: low 7.5/1 us" show_ints [ 450; 60; 60; 60; 60; 60; 450; 60 ] (List.map snd fb);
  check_eq "overdrive slots: 10 us after a 0, 8.5 us after a 1" show_ints [ 600; 510; 510; 510; 510; 510; 600 ] (diffs (List.map fst fb));
  (* read slots: the master's 1 us low; a device 0 holds it to 3 us *)
  let rd = List.filteri (fun i _ -> i >= 18) lows in
  check_eq "32 read slots" show_int 32 (List.length rd);
  let rbits = List.concat_map (bits_lsb 8) data in
  Printf.printf "  read-slot lows: %s\n" (show_ints (List.sort_uniq compare (List.map snd rd)));
  check "read-1 slots low 1 us (60), read-0 held by the device to 3 us"
    (List.for_all2 (fun (_, w) b -> if b then w = 60 else w >= 178 && w <= 182) rd rbits);
  (* the language reads a slot as the symbol the bit is: a 1 slot 8.5 us, a 0 slot 10 us (tSLOT od 6..16) *)
  check_eq "read slot spacing: 8.5 us after a 1, 10 us after a 0" show_ints
    (List.map (fun b -> if b then 510 else 600) (List.filteri (fun i _ -> i < 31) rbits)) (diffs (List.map fst rd));
  (* the overdrive command: reset H 70 us, presence at I 8.5 us *)
  d.log <- [];
  ignore (I.push c m "tx_bytes" (bits 8 0xBE));
  let t1 = go bn c "od_command" in
  check_eq "od_command" show_status I.Done (I.status c m);
  check_eq "read bytes (od)" show_hexes data (drain c m "rx_bytes");
  check_eq "device log (od)" (String.concat ", ") [ "od reset"; "rom CC od"; "func BE od" ] (List.rev d.log);
  let lows = lows_from bn t1 in
  check_eq "overdrive reset low 70 us" show_int 4201 (snd (List.hd lows));
  (* G 2.5 us from the start: the fall at t1 + 1 (start) + 150 + 1 *)
  check "overdrive reset after G 2.5 us" (let f = fst (List.hd lows) - t1 in f >= 150 && f <= 154);
  let pres = List.nth lows 1 in
  check_eq "presence starts 2.5 us after the release " show_int 150 (fst pres - (fst (List.hd lows) + 4201));
  (* CC LSB first = 0 0 1 1 0 0 1 1 *)
  let rom = List.filteri (fun i _ -> i >= 2 && i < 10) lows in
  check_eq "CC at overdrive" show_ints [ 450; 450; 60; 60; 450; 450; 60; 60 ] (List.map snd rom);
  check "reset + presence + J: first slot 70 + 8.5 + 40 us after the fall (+ costs)"
    (let g = fst (List.nth lows 2) - fst (List.hd lows) in Printf.printf "  first slot %d cycles after the reset's fall\n" g; g >= 7110 && g <= 7120);
  (* back to standard *)
  d.log <- [];
  ignore (go bn c "to_standard");
  check_eq "to_standard" show_status I.Done (I.status c m);
  check_eq "device back at standard" (String.concat ", ") [ "reset" ] (List.rev d.log);
  check "device not in overdrive" (not d.od);
  (* no device: overdrive reset finds no presence *)
  let bn, c = mk [] in
  ignore (go bn c "od_command");
  check_eq "no device: No_presence" show_status (I.Failed 1) (I.status c m)

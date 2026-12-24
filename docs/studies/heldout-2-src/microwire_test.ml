(* Microwire controller against a behavioural 93C46 (x16), written from the
   data sheet: DI sampled on SK rise once CS is high and a start bit (1)
   has been seen; DO drives the dummy 0 and data tPD = 6 cycles (100 ns)
   after SK rises; WRITE/ERASE/ERAL/WRAL need EWEN; programming starts at
   CS fall and lasts tWC; with CS high, DO shows READY/BUSY. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

type ee = {
  mem : int array;
  mutable ewen : bool;
  mutable cs : bool;
  mutable sk : bool;
  mutable started : bool;
  mutable nbits : int;
  mutable sr : int; (* bits after the start bit *)
  mutable reading : bool;
  mutable raddr : int;
  mutable obits : bool list; (* bits still to output *)
  mutable do_ : bool option; (* driven level *)
  mutable pending : (int * bool option) list; (* (cycle, level) DO changes *)
  mutable busy_until : int;
  mutable write_op : (unit -> unit) option; (* to start at CS fall *)
  mutable sk_rises_while_cs : int;
}

let t_pd = 6
let t_wc = 30_000 (* 0.5 ms, shortened from the data sheets' <= 10 ms *)

let mk () =
  { mem = Array.init 64 (fun i -> (0xA500 + i) land 0xFFFF); ewen = false; cs = false; sk = false; started = false; nbits = 0; sr = 0;
    reading = false; raddr = 0; obits = []; do_ = None; pending = []; busy_until = 0; write_op = None; sk_rises_while_cs = 0 }

let word_bits w = List.init 16 (fun i -> (w lsr (15 - i)) land 1 = 1)

(* one cycle: [cs], [sk], [di] the levels the device sees now *)
let tick e now ~cs ~sk ~di =
  let busy = now < e.busy_until in
  if cs && not e.cs then (
    (* CS rises: status output if programming *)
    e.started <- false; e.nbits <- 0; e.sr <- 0; e.reading <- false; e.obits <- [];
    e.pending <- [ (now + 10, Some (not busy)) (* tSV <= 250 ns *) ]);
  if (not cs) && e.cs then (
    (match e.write_op with Some f -> f (); e.busy_until <- now + t_wc; e.write_op <- None | None -> ());
    e.started <- false; e.reading <- false; e.obits <- []; e.pending <- [ (now + 2, None) ]);
  (* busy status follows while CS high and not started *)
  if cs && (not e.started) && not e.reading && e.pending = [] && e.do_ <> None then e.do_ <- Some (not busy);
  if cs && sk && not e.sk then (
    e.sk_rises_while_cs <- e.sk_rises_while_cs + 1;
    if not e.started then (if di then (e.started <- true; e.nbits <- 0; e.sr <- 0; e.pending <- [ (now + 2, None) ]))
    else if e.reading then (
      match e.obits with
      | b :: r -> e.obits <- r; e.pending <- [ (now + t_pd, Some b) ];
          if r = [] then (e.raddr <- (e.raddr + 1) land 63; e.obits <- word_bits e.mem.(e.raddr))
      | [] -> ())
    else (
      e.sr <- (e.sr lsl 1) lor (if di then 1 else 0);
      e.nbits <- e.nbits + 1;
      let op = (e.sr lsr (e.nbits - 2)) land 3 in
      if e.nbits = 8 then (
        let a = e.sr land 63 in
        match op with
        | 2 -> e.reading <- true; e.raddr <- a; e.obits <- word_bits e.mem.(a); e.pending <- [ (now + t_pd, Some false) ]
        | 3 -> if e.ewen then e.write_op <- Some (fun () -> e.mem.(a) <- 0xFFFF)
        | 0 -> (
            match a lsr 4 with
            | 3 -> e.ewen <- true
            | 0 -> e.ewen <- false
            | 2 -> if e.ewen then e.write_op <- Some (fun () -> Array.fill e.mem 0 64 0xFFFF)
            | _ -> ())
        | _ -> ())
      else if e.nbits = 24 then (
        let d = e.sr land 0xFFFF and a = (e.sr lsr 16) land 63 in
        match (e.sr lsr 22) land 3 with
        | 1 -> if e.ewen then e.write_op <- Some (fun () -> e.mem.(a) <- d)
        | 0 when a lsr 4 = 1 -> if e.ewen then e.write_op <- Some (fun () -> Array.fill e.mem 0 64 d)
        | _ -> ())));
  e.cs <- cs;
  e.sk <- sk;
  (match e.pending with (t, v) :: r when t <= now -> e.do_ <- v; e.pending <- r | _ -> ())

let () =
  let p = Proto.ir Microwire.microwire_board in
  let bn = bench [ p ] [ ("do", [ (0, ui 0) ]); ("cs", [ (0, uo 0) ]); ("sk", [ (0, uo 1) ]); ("di", [ (0, uo 2) ]) ] in
  let c = chip bn 0 in
  let e = mk () in
  let lv n = match bn.last.(net bn n) with Some v -> v | None -> false in
  let min_half = ref max_int and last_sk = ref (0, false) in
  drive bn "do" (fun now ->
      let cs = lv "cs" and sk = lv "sk" and di = lv "di" in
      (let t0, v0 = !last_sk in if sk <> v0 then (if t0 > 0 && cs then min_half := min !min_half (now - t0); last_sk := (now, sk)));
      tick e now ~cs ~sk ~di;
      Option.map (fun v -> { I.value = v; enable = true }) e.do_);
  let w n v = I.write c "microwire_controller" n (bits (match n with "addr" -> 6 | "count" -> 7 | "op" -> 8 | "data" -> 16 | "timeout" -> 20 | _ -> 1) v) in
  let wait_done what =
    run_until bn (fun () -> match I.status c "microwire_controller" with I.Busy -> false | _ -> true) ~limit:3_000_000;
    Printf.printf "  %s: %s\n" what (show_status (I.status c "microwire_controller"))
  in
  let go tr what = I.start c "microwire_controller" tr; run bn 2; wait_done what in
  let instr ?(data = 0) ?(with_data = 0) ?(poll = 0) op what =
    w "op" op; w "data" data; w "with_data" with_data; w "poll" poll; w "timeout" 600_000; go "instr" what in
  let read a n =
    w "addr" a; w "count" n; go "read" (Printf.sprintf "read %d words at %d" n a);
    drain c "microwire_controller" "words"
  in
  print_endline "microwire: controller -> 93C46 model";
  check_eq "read 3 at 5" show_hexes [ 0xA505; 0xA506; 0xA507 ] (read 5 3);
  let t0 = bn.now in
  instr ~data:0x1234 ~with_data:1 ~poll:1 0b01_000111 "WRITE without EWEN";
  check_eq "write ignored without EWEN" show_hexes [ 0xA507 ] (read 7 1);
  ignore t0;
  instr 0b00_110000 "EWEN";
  let t1 = bn.now in
  instr ~data:0x1234 ~with_data:1 ~poll:1 0b01_000111 "WRITE 7 = 1234 + poll";
  let polled = bn.now - t1 in
  Printf.printf "  write + ready poll took %d cycles (tWC %d)\n" polled t_wc;
  check "poll waited for READY" (polled >= t_wc && polled < t_wc + 2000);
  check_eq "read back" show_hexes [ 0x1234; 0xA508 ] (read 7 2);
  instr ~poll:1 0b11_000111 "ERASE 7 + poll";
  check_eq "erased" show_hexes [ 0xFFFF ] (read 7 1);
  instr ~data:0xBEEF ~with_data:1 ~poll:1 0b00_010000 "WRAL BEEF + poll";
  check_eq "wral" show_hexes [ 0xBEEF; 0xBEEF ] (read 62 2);
  instr 0b00_000000 "EWDS";
  instr ~poll:1 0b00_100000 "ERAL after EWDS";
  check_eq "eral ignored" show_hexes [ 0xBEEF ] (read 0 1);
  check_eq "sequential read wraps 63 -> 0" show_hexes [ 0xBEEF; 0xBEEF ] (read 63 2);
  (* timeout: hold DO low (stuck busy) *)
  Printf.printf "  shortest SK phase seen with CS high: %d cycles\n" !min_half;
  check "SK phases >= 250 ns" (!min_half >= 15);
  (* no device: DO pulled up -> dummy is 1 *)
  drive bn "do" (fun _ -> None);
  w "addr" 0; w "count" 1; go "read" "read, no device";
  check "no device -> No_dummy_zero" (I.status c "microwire_controller" = I.Failed 0);
  w "op" 0b11_000001; w "poll" 1; w "with_data" 0; w "timeout" 6000;
  drive bn "do" (fun _ -> Some { I.value = false; enable = true });
  go "instr" "erase with DO stuck low";
  check "stuck busy -> Busy_timeout" (I.status c "microwire_controller" = I.Failed 1);
  exit (if !failures = 0 then 0 else 1)

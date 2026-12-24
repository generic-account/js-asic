(* HD44780: the controller against a behavioural LCD model written here from
   the datasheet (4-bit / 8-bit-at-reset nibble pairing, busy times from
   Table 6, BF/AC read, DDRAM write/read), which also checks the bus timing
   the datasheet requires (tAS, PWEH, tcycE, tDSW, tH) and that nothing is
   written while BF = 1. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and uio = Proto.uio

(* 60 MHz cycles *)
let c_ns ns = (ns * 60 + 999) / 1000

type lcd = {
  mutable mode8 : bool;
  mutable hi : int option; (* first nibble of a 4-bit write/read *)
  mutable busy_until : int;
  mutable ac : int;
  ddram : int array;
  mutable rs_l : bool;
  mutable rw_l : bool;
  mutable rise : int;
  mutable last_rise : int;
  mutable drive : (int * int * int) option; (* from, until, nibble *)
  mutable rd_phase : int;
  mutable rd_byte : int;
  mutable writes : (int * bool * int) list; (* cycle, rs, byte (8-bit mode: nibble << 4) *)
  mutable violations : string list;
  mutable busy_reads : int;
  mutable last_fall : int;
}

let m =
  {
    mode8 = true; hi = None; busy_until = 0; ac = 0; ddram = Array.make 128 0x20; rs_l = false; rw_l = false; rise = -1;
    last_rise = -1000; drive = None; rd_phase = 0; rd_byte = 0; writes = []; violations = []; busy_reads = 0; last_fall = -1000;
  }

let viol t s = m.violations <- Printf.sprintf "%d: %s" t s :: m.violations

let execute t rs v =
  m.writes <- (t, rs, v) :: m.writes;
  if t < m.busy_until then viol t (Printf.sprintf "write 0x%02x while busy (until %d)" v m.busy_until);
  let busy c = m.busy_until <- t + c in
  if rs then (
    m.ddram.(m.ac land 0x7F) <- v;
    m.ac <- (m.ac + 1) land 0x7F;
    busy (c_ns 41_000))
  else if v land 0x80 <> 0 then (m.ac <- v land 0x7F; busy (c_ns 37_000))
  else if v land 0x20 <> 0 then (if v land 0x10 = 0 then m.mode8 <- false; busy (c_ns 37_000))
  else if v = 0x01 then (Array.fill m.ddram 0 128 0x20; m.ac <- 0; busy (c_ns 1_520_000))
  else if v land 0xFE = 0x02 then (m.ac <- 0; busy (c_ns 1_520_000))
  else busy (c_ns 37_000)

(* previous-cycle levels and the cycle each net last changed *)
let names = [| "rs"; "rw"; "e"; "d4"; "d5"; "d6"; "d7" |]
let lastchg = Array.make 7 0
let prev = Array.make 7 false

let update b =
  let t = b.now in
  let lv i = match b.last.(net b names.(i)) with Some v -> v | None -> false in
  let cur = Array.init 7 lv in
  let nib () = (if cur.(6) then 8 else 0) lor (if cur.(5) then 4 else 0) lor (if cur.(4) then 2 else 0) lor if cur.(3) then 1 else 0 in
  (* data hold after a write fall: tH 10 ns, 1 cycle *)
  for i = 3 to 6 do
    if cur.(i) <> prev.(i) && (not m.rw_l) && t - m.last_fall < c_ns 10 then viol t "tH: data changed right after E fell"
  done;
  if cur.(2) && not prev.(2) then (
    (* E rise (seen at t - 1) *)
    if t - lastchg.(0) < c_ns 40 || t - lastchg.(1) < c_ns 40 then viol t "tAS";
    if t - m.last_rise < c_ns 500 then viol t "tcycE";
    m.last_rise <- t;
    m.rise <- t;
    m.rs_l <- cur.(0);
    m.rw_l <- cur.(1);
    if m.rw_l then (
      if m.rd_phase = 0 then (
        m.rd_byte <- (if m.rs_l then m.ddram.(m.ac) else (if t < m.busy_until then 0x80 else 0) lor m.ac);
        if (not m.rs_l) && t < m.busy_until then m.busy_reads <- m.busy_reads + 1);
      let n = if m.rd_phase = 0 then m.rd_byte lsr 4 else m.rd_byte land 15 in
      m.drive <- Some (t + c_ns 120, max_int, n)));
  if prev.(2) && not cur.(2) then (
    (* E fall *)
    if t - m.rise < c_ns 230 then viol t "PWEH";
    m.last_fall <- t;
    if m.rw_l then (
      (match m.drive with Some (f, _, n) -> m.drive <- Some (f, t + 1, n) | None -> ());
      if m.rd_phase = 0 then m.rd_phase <- 1
      else (
        m.rd_phase <- 0;
        if m.rs_l then m.ac <- (m.ac + 1) land 0x7F))
    else (
      for i = 3 to 6 do
        if t - lastchg.(i) < c_ns 80 then viol t "tDSW"
      done;
      let n = nib () in
      if m.mode8 then execute t m.rs_l (n lsl 4)
      else
        match m.hi with
        | None -> m.hi <- Some n
        | Some h ->
            m.hi <- None;
            execute t m.rs_l ((h lsl 4) lor n)));
  for i = 0 to 6 do
    if cur.(i) <> prev.(i) then lastchg.(i) <- t;
    prev.(i) <- cur.(i)
  done

let lcd_out k b t =
  if k = 0 then update b;
  match m.drive with
  | Some (f, u, n) when t >= f && t <= u -> Some { I.value = (n lsr k) land 1 = 1; enable = true }
  | _ -> None

let () =
  let bn =
    bench [ Proto.ir Hd44780.hd44780_board ]
      [ ("rs", [ (0, uo 0) ]); ("rw", [ (0, uo 1) ]); ("e", [ (0, uo 2) ]); ("d4", [ (0, uio 0) ]); ("d5", [ (0, uio 1) ]); ("d6", [ (0, uio 2) ]); ("d7", [ (0, uio 3) ]) ]
  in
  for k = 0 to 3 do
    drive bn names.(3 + k) (fun t -> lcd_out k bn t)
  done;
  let c = chip bn 0 in
  let inst = "lcd_controller" in
  let wait_done what =
    run_until ~limit:3_000_000 bn (fun () -> match I.status c inst with I.Busy -> false | _ -> true);
    Printf.printf "  %s: %s at cycle %d\n" what (show_status (I.status c inst)) bn.now
  in
  I.write c inst "power_wait" (bits 24 900_000);
  I.write c inst "max_polls" (bits 16 60_000);
  I.start c inst "init";
  run bn 1;
  wait_done "init";
  check "init ok" (I.status c inst = I.Done);
  let w = List.rev m.writes in
  let first3 = List.filteri (fun i _ -> i < 3) w in
  (match first3 with
  | [ (t1, _, 0x30); (t2, _, 0x30); (t3, _, 0x30) ] ->
      check "15 ms after power-on" (t1 >= 900_000);
      check "> 4.1 ms" (t2 - t1 > c_ns 4_100_000);
      check "> 100 us" (t3 - t2 > c_ns 100_000)
  | _ -> check "three 0x3 nibbles first" false);
  check_eq "init sequence" show_hexes [ 0x30; 0x30; 0x30; 0x20; 0x28; 0x08; 0x01; 0x06; 0x0C ] (List.map (fun (_, _, v) -> v) w);
  check "4-bit mode" (not m.mode8);
  let toks = [ 0x080; 0x148; 0x149; 0x0C0; 0x14A ] in
  List.iter (fun v -> ignore (I.push c inst "tokens" (bits 9 v))) toks;
  I.start c inst "write";
  run bn 1;
  wait_done "write";
  check_eq "DDRAM 0..1" show_hexes [ 0x48; 0x49 ] [ m.ddram.(0); m.ddram.(1) ];
  check_eq "DDRAM 0x40" show_hex 0x4A m.ddram.(0x40);
  ignore (I.push c inst "tokens" (bits 9 0x080));
  I.start c inst "write";
  run bn 1;
  wait_done "set address 0";
  I.write c inst "count" (bits 8 2);
  I.start c inst "read_data";
  run bn 1;
  wait_done "read_data";
  check_eq "read back" show_hexes [ 0x48; 0x49 ] (drain c inst "data_out");
  run bn (c_ns 50_000);
  I.start c inst "read_status";
  run bn 1;
  wait_done "read_status";
  check_eq "BF=0, AC=2" show_hex 0x02 (int (I.read c inst "status"));
  Printf.printf "  BF reads that found it busy: %d\n" m.busy_reads;
  check "BF was polled while busy" (m.busy_reads > 0);
  List.iter print_endline (List.rev m.violations);
  check "no timing or busy violations" (m.violations = []);
  exit (if !failures = 0 then 0 else 1)

(* TM1637: the chip (MCU side) against a behavioural TM1637 written here
   from the datasheet: start/stop on DIO while CLK is high, LSB-first
   bytes read on CLK's rise, ACK low from the 8th fall to the 9th fall,
   commands 40/44/42, C0+addr, 80|08|b; key byte driven on CLK's falls. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio

let level b name = match b.last.(net b name) with Some v -> v | None -> true
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let level_at edges t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true edges
let uniq l = List.sort_uniq compare l

type model = {
  disp : int array;
  mutable ctrl : int;
  mutable frames : int list list; (* bytes of each start..stop, newest first *)
  mutable cur : int list;
  mutable n : int; (* rises in this byte (1..9) *)
  mutable sh : int;
  mutable keys_mode : bool;
  mutable drive_low : bool;
  mutable addr : int;
  mutable auto : bool;
  mutable acks : int;
}

let key_code = 0xF5 (* the model's key byte (a key pressed: not 0xFF) *)

let make_model bn ~ack =
  let m = { disp = Array.make 6 0; ctrl = 0; frames = []; cur = []; n = 0; sh = 0; keys_mode = false; drive_low = false; addr = 0; auto = true; acks = 0 } in
  let pc = ref true and pd = ref true in
  let handle_byte b =
    (match m.cur with
    | [] ->
        if b land 0xC0 = 0x40 then (m.auto <- b land 0x04 = 0; if b land 0x03 = 0x02 then m.keys_mode <- true)
        else if b land 0xC0 = 0xC0 then m.addr <- b land 0x07
        else if b land 0xC0 = 0x80 then m.ctrl <- b
    | first :: _ when (List.rev m.cur |> List.hd) land 0xC0 = 0xC0 && not m.keys_mode ->
        ignore first;
        if m.addr < 6 then m.disp.(m.addr) <- b;
        if m.auto then m.addr <- m.addr + 1
    | _ -> ());
    m.cur <- b :: m.cur
  in
  drive bn "dio" (fun _ ->
      let c = level bn "clk" and d = level bn "dio" in
      if c && !pc && !pd && not d then (* start *) (m.cur <- []; m.n <- 0; m.sh <- 0; m.keys_mode <- false)
      else if c && !pc && (not !pd) && d then (* stop *) (m.frames <- List.rev m.cur :: m.frames; m.cur <- []; m.n <- 0)
      else if c && not !pc then begin
        (* rise: read a bit (not ours) *)
        m.n <- m.n + 1;
        if m.n <= 8 && not (m.keys_mode && m.cur <> []) then m.sh <- m.sh lor ((if d then 1 else 0) lsl (m.n - 1))
      end
      else if (not c) && !pc then begin
        (* fall *)
        let sending_keys = m.keys_mode && m.cur <> [] in
        if m.n = 8 then (if ack then (m.drive_low <- true; m.acks <- m.acks + 1))
        else if m.n = 9 then begin
          m.drive_low <- false;
          if sending_keys then (m.cur <- key_code :: m.cur; m.keys_mode <- false) else handle_byte m.sh;
          m.n <- 0;
          m.sh <- 0;
          if m.keys_mode && m.cur <> [] then m.drive_low <- key_code land 1 = 0
        end
        else if sending_keys && m.n >= 1 && m.n <= 7 then m.drive_low <- (key_code lsr m.n) land 1 = 0
      end;
      pc := c;
      pd := d;
      if m.drive_low then Some { I.value = false; enable = true } else None);
  m

let new_bench () = bench [ Proto.ir Tm1637.tm1637_board ] [ ("clk", [ (0, uio 0) ]); ("dio", [ (0, uio 1) ]) ]

let run_until_done bn c t =
  run bn 20;
  let n = ref 0 in
  while I.status c "tm1637_mcu" = I.Busy && !n < 200_000 do step bn; incr n done;
  ignore t

let bus_checks bn =
  let ce = edges bn "clk" and de = edges bn "dio" in
  let cf = falls ce and cr = rises ce in
  (* every DIO edge while CLK is low, except starts (fall, CLK high) and stops (rise, CLK high) *)
  let bad = List.filter (fun (t, v) -> level_at ce t && not (level_at ce (t - 1) && level_at ce (t + 1) && ((not v) || true))) de in
  check "DIO changes only while CLK is low, or as a start/stop with CLK steady high" (bad = []);
  let lows = List.filter_map (fun f -> List.find_opt (fun r -> r > f) cr |> Option.map (fun r -> r - f)) cf in
  let highs = List.filter_map (fun r -> List.find_opt (fun f -> f > r) cf |> Option.map (fun f -> f - r)) cr in
  Printf.printf "  (CLK low phases %s, high phases %s cycles)\n" (show_ints (uniq lows)) (show_ints (uniq highs));
  check "CLK low and high >= 400 ns (24 cycles) PWCLK; nominal 2 us (120)" (List.for_all (fun x -> x >= 120) (lows @ highs));
  (* DIO setup to CLK's rise >= 100 ns (6 cycles), hold after the fall >= 100 ns *)
  let setup_bad = List.filter (fun (t, _) -> List.exists (fun r -> r > t && r - t < 6) cr) de in
  (* the model's own changes (ACK, key bits) come at the fall itself, as the
     datasheet draws them; ours must come >= 6 cycles after it *)
  let hold_bad = List.filter (fun (t, _) -> (not (level_at ce t)) && List.exists (fun f -> f < t && t - f < 6) cf) de in
  if setup_bad <> [] || hold_bad <> [] then
    Printf.printf "  (setup misses %s; hold misses %s; clk %s)\n" (show_edges setup_bad) (show_edges hold_bad)
      (show_edges (List.filteri (fun i _ -> i < 30) ce));
  let setup_ok = setup_bad = [] and hold_ok = hold_bad = [] in
  check "DIO setup >= 100 ns before CLK rises, hold >= 100 ns after it falls" (setup_ok && hold_ok)

let write_display () =
  print_endline "tm1637 (1): show: [40] [C0 d0..d5] [8C]";
  let bn = new_bench () in
  let m = make_model bn ~ack:true in
  let c = chip bn 0 in
  let ds = [ 0x3F; 0x06; 0x5B; 0x4F; 0x66; 0xED ] (* 0 1 2 3 4 5. *) in
  List.iter (fun d -> ignore (I.push c "tm1637_mcu" "digits" (bits 8 d))) ds;
  I.write c "tm1637_mcu" "brightness" (bits 3 4);
  I.write c "tm1637_mcu" "display_on" (bits 1 1);
  I.write c "tm1637_mcu" "n_digits" (bits 3 6);
  I.start c "tm1637_mcu" "show";
  run_until_done bn c ();
  check_eq "status" show_status I.Done (I.status c "tm1637_mcu");
  check_eq "frames (bytes between start and stop)" (fun l -> String.concat " | " (List.map show_hexes l))
    [ [ 0x40 ]; 0xC0 :: ds; [ 0x8C ] ] (List.rev m.frames);
  check_eq "display RAM" show_hexes ds (Array.to_list m.disp);
  check_eq "display control (on, 11/16)" show_hex 0x8C m.ctrl;
  check_eq "ACKs" show_int 9 m.acks;
  (* LSB first on the wire: the first byte's bits at the first 8 rises *)
  let cr = rises (edges bn "clk") and de = edges bn "dio" in
  let first8 = List.filteri (fun i _ -> i < 8) cr |> List.map (fun t -> if level_at de t then 1 else 0) in
  check_eq "0x40 on the wire at CLK's rises, LSB first" show_ints [ 0; 0; 0; 0; 0; 0; 1; 0 ] first8;
  bus_checks bn

let read_keys () =
  print_endline "tm1637 (2): read_keys: [42] key byte";
  let bn = new_bench () in
  let m = make_model bn ~ack:true in
  let c = chip bn 0 in
  I.start c "tm1637_mcu" "read_keys";
  run_until_done bn c ();
  check_eq "status" show_status I.Done (I.status c "tm1637_mcu");
  check_eq "keys" show_hex key_code (int (I.read c "tm1637_mcu" "keys"));
  check_eq "frames" (fun l -> String.concat " | " (List.map show_hexes l)) [ [ 0x42; key_code ] ] (List.rev m.frames);
  bus_checks bn

let no_ack () =
  print_endline "tm1637 (3): no TM1637 (no ACK) -> Nack, bus left idle";
  let bn = new_bench () in
  let _m = make_model bn ~ack:false in
  let c = chip bn 0 in
  I.write c "tm1637_mcu" "n_digits" (bits 3 1);
  ignore (I.push c "tm1637_mcu" "digits" (bits 8 0xFF));
  I.start c "tm1637_mcu" "show";
  run_until_done bn c ();
  check_eq "status" show_status (I.Failed 0) (I.status c "tm1637_mcu");
  run bn 200;
  check "CLK and DIO released (high)" (level bn "clk" && level bn "dio")

let run () =
  write_display ();
  read_keys ();
  no_ack ()

(* PSX host against a behavioural pad (psx-spx timing): on /SEL low it
   puts each reply bit on DAT (open collector) at CLK's fall, takes CMD at
   the rise, and after each byte but the last pulls /ACK low 8 us later
   for 3 us (psx-spx: >= 2 us; the 8 us delay is a model value, inside the
   kernel's 100 us). Replies: digital (5A41h, 2 data bytes), analog
   (5A73h, 6), DualShock2 all inputs (5A79h, 18), and no pad. *)
open Protodsl
open Dut
open Harness
module I = Interp

let us n = 60 * n

type pad = {
  reply : int array;
  mutable sel : bool;
  mutable k : int;
  mutable j : int;
  mutable inb : int;
  mutable cmds : int list; (* reversed *)
  mutable out_bit : bool;
  mutable ack_at : int;
  mutable pclk : bool;
  mutable patt : bool;
}

let lvl bn n = match bn.last.(net bn n) with Some v -> v | None -> true

let attach bn (p : pad option) =
  match p with
  | None -> ()
  | Some p ->
      drive bn "dat" (fun now ->
          let a = lvl bn "att" and c = lvl bn "clk" and m = lvl bn "cmd" in
          if p.patt && not a then (p.sel <- true; p.k <- 0; p.j <- 0; p.inb <- 0; p.out_bit <- true);
          if a then (p.sel <- false; p.out_bit <- true);
          if p.sel && p.pclk && not c then
            p.out_bit <- (if p.k < Array.length p.reply then (p.reply.(p.k) lsr p.j) land 1 = 1 else true);
          if p.sel && c && not p.pclk then begin
            if m then p.inb <- p.inb lor (1 lsl p.j);
            p.j <- p.j + 1;
            if p.j = 8 then begin
              p.cmds <- p.inb :: p.cmds;
              if p.k < Array.length p.reply - 1 then p.ack_at <- now + us 8;
              p.k <- p.k + 1;
              p.j <- 0;
              p.inb <- 0
            end
          end;
          p.pclk <- c;
          p.patt <- a;
          if p.sel && not p.out_bit then Some { I.value = false; enable = true } else None);
      drive bn "ack" (fun now -> if now >= p.ack_at && now < p.ack_at + 180 then Some { I.value = false; enable = true } else None)

let mkpad id data = { reply = Array.of_list (0xFF :: id :: 0x5A :: data); sel = false; k = 0; j = 0; inb = 0; cmds = []; out_bit = true; ack_at = -1000; pclk = true; patt = true }

let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l

let poll name id data =
  Printf.printf "psx: poll, %s\n" name;
  let bn = bench [ Proto.ir Psx.psx_board ] [ ("dat", [ (0, Proto.ui 0) ]); ("ack", [ (0, Proto.ui 1) ]); ("att", [ (0, Proto.uo 0) ]); ("clk", [ (0, Proto.uo 1) ]); ("cmd", [ (0, Proto.uo 2) ]) ] in
  let p = match id with Some i -> Some (mkpad i data) | None -> None in
  attach bn p;
  let c = chip bn 0 in
  I.write c "psx_host" "motor_s" (bits 8 0x01);
  I.write c "psx_host" "motor_l" (bits 8 0xC0);
  run bn 50;
  let t0 = bn.now in
  I.start c "psx_host" "poll";
  run_until ~limit:200_000 bn (fun () -> match I.status c "psx_host" with I.Busy -> false | _ -> true);
  run bn 500;
  let ae = edges_from bn "att" t0 and ce = edges_from bn "clk" t0 in
  let afall = List.hd (falls ae) in
  check "/SEL high (deselected) after the poll" (lvl bn "att");
  (match id with
  | None ->
      check_eq "no pad: No_controller" show_status (I.Failed 0) (I.status c "psx_host");
      let cf = falls ce in
      check_eq "no pad: one byte clocked (8 falls)" show_int 8 (List.length cf);
      let last_rise = List.fold_left max 0 (rises ce) in
      let arise = List.hd (rises ae) in
      Printf.printf "  (/SEL rises %d cycles after the last CLK rise; the timeout is 100 us = 6000)\n" (arise - last_rise);
      check "no pad: gives up 100 us (6000 +- 10 cycles) after the last CLK rise" (abs (arise - last_rise - 6000) <= 10)
  | Some i ->
      let n = List.length data in
      check_eq "status" show_status I.Done (I.status c "psx_host");
      check_eq "pad FIFO: ID then the data bytes" show_hexes (i :: data) (drain c "psx_host" "pad");
      check_eq "nbytes = 2 x the ID's low nibble" show_int n (int (I.read c "psx_host" "nbytes"));
      let p = Option.get p in
      check_eq "CMD bytes: 01 42 00 motor_s motor_l 00 .."
        show_hexes ([ 0x01; 0x42; 0x00 ] @ List.init n (fun k -> if k = 0 then 0x01 else if k = 1 then 0xC0 else 0))
        (List.rev p.cmds);
      let cf = falls ce and cr = rises ce in
      check_eq "8 CLK falls a byte" show_int (8 * (3 + n)) (List.length cf);
      check_eq "first CLK fall 20 us (1200) after /SEL falls" show_int 1200 (List.hd cf - afall);
      let lows = List.sort_uniq compare (List.map2 (fun f r -> r - f) cf cr) in
      check_eq "CLK low 2 us (120) every bit" show_ints [ 120 ] lows;
      (* within a byte the falls are 4 us apart (250 kHz) *)
      let rec bytes l = match l with [] -> [] | _ -> List.filteri (fun k _ -> k < 8) l :: bytes (List.filteri (fun k _ -> k >= 8) l) in
      let per = List.sort_uniq compare (List.concat_map (fun b -> match b with [] -> [] | x :: r -> snd (List.fold_left (fun (q, a) y -> (y, (y - q) :: a)) (x, []) r)) (bytes cf)) in
      check_eq "CLK period 4 us (240) inside each byte (250 kHz)" show_ints [ 240 ] per;
      (* each byte after the first: its first fall after the /ACK fall *)
      let af = falls (edges_from bn "ack" t0) in
      let starts = List.map List.hd (List.tl (bytes cf)) in
      let lat = List.map2 (fun a s -> s - a) af starts in
      Printf.printf "  (next byte's first CLK fall after the /ACK fall: %s cycles)\n" (show_ints (List.sort_uniq compare lat));
      check "every byte but the first starts within 2 us of /ACK's fall" (List.for_all (fun l -> l > 0 && l < 120) lat);
      check_eq "/ACK pulses = bytes - 1" show_int (2 + n) (List.length af);
      let arise = List.hd (rises ae) in
      check "/SEL stays low until after the last CLK rise" (arise > List.fold_left max 0 cr));
  ignore afall

let run () =
  poll "digital pad 5A41h" (Some 0x41) [ 0xFB; 0x7F ];
  poll "no pad" None [];
  if Sys.getenv_opt "E2E_OUT" = None then begin
    poll "analog pad 5A73h" (Some 0x73) [ 0xFF; 0xFF; 0x80; 0x7F; 0x10; 0xEF ];
    poll "DualShock2 all inputs 5A79h" (Some 0x79) (List.init 18 (fun k -> (k * 37 + 5) land 0xFF))
  end

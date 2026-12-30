(* Commodore IEC: chip 0 = the controller, chip 1 = device 8, chip 2 =
   device 9, on one bus (wired AND; heldout-5: was controller + device 8
   on chip 0's pins, which the core refuses: one driver a chip pin). LISTEN 8 / SECOND 15 / "IN" +
   EOI "X" / UNLISTEN, then TALK 8 / SECOND 15 / turnaround / read "OK" +
   EOI "!" / UNTALK. Device 9 must acknowledge ATN and stay out. Then a
   controller alone: Not_present. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio
let us n = n * 60
let level_at edges t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true edges

let run () =
  let bn =
    bench [ Proto.ir Cbm_iec.iec_controller_board; Proto.ir Cbm_iec.iec_device_board; Proto.ir Cbm_iec.iec_device_board ]
      [ ("atn", [ (0, uio 0); (1, uio 0); (2, uio 0) ]); ("clk", [ (0, uio 1); (1, uio 1); (2, uio 1) ]); ("data", [ (0, uio 2); (1, uio 2); (2, uio 2) ]) ]
  in
  let c = chip bn 0 and d8 = chip bn 1 and d9 = chip bn 2 in
  I.write d8 "device" "dev" (bits 5 8);
  I.write d9 "device" "dev" (bits 5 9);
  I.start d8 "device" "serve";
  I.start d9 "device" "serve";
  List.iter (fun v -> ignore (I.push d8 "device" "to_send" (bits 9 v))) [ 0x4F; 0x4B; 0x121 ];
  let atn b = b and data b = 0x100 lor b and eoi b = 0x200 lor b in
  let toks = [ atn 0x28; atn 0x6F; data 0x49; data 0x4E; eoi 0x58; atn 0x3F; atn 0x48; atn 0x6F; 0x300; atn 0x5F; 0x301 ] in
  List.iter (fun v -> ignore (I.push c "controller" "tokens" (bits 10 v))) toks;
  run bn 100;
  I.start c "controller" "session";
  run bn 1;
  run_until ~limit:4_000_000 bn (fun () -> I.status c "controller" <> I.Busy);
  Printf.printf "  session: %s at cycle %d (%.1f ms)\n" (show_status (I.status c "controller")) bn.now (float bn.now /. 60000.);
  check "session done" (I.status c "controller" = I.Done);
  check_eq "device 8 data (EOI @ byte)" show_hexes [ 0x49; 0x4E; 0x158 ] (drain d8 "device" "data_in");
  check_eq "device 8 commands" show_hexes [ 0x28; 0x6F; 0x48; 0x6F ] (drain d8 "device" "commands");
  check_eq "controller received" show_hexes [ 0x4F; 0x4B; 0x121 ] (drain c "controller" "received");
  check_eq "device 9 commands" show_hexes [] (drain d9 "device" "commands");
  check_eq "device 9 data" show_hexes [] (drain d9 "device" "data_in");
  (* wire timing *)
  let ce = edges bn "clk" and de = edges bn "data" in
  let rec pairs = function (t1, false) :: ((t2, true) :: _ as r) -> (t1, t2) :: pairs r | _ :: r -> pairs r | [] -> [] in
  let clk_low = List.map (fun (a, b) -> b - a) (pairs ce) in
  (* CLK false intervals: a bit's data-valid phase has no DATA edge in it;
     ready-to-send intervals contain the listener's DATA release (Tne has
     no minimum) *)
  let high_iv = pairs (List.map (fun (t, v) -> (t, not v)) ce) in
  let ae = edges bn "atn" in
  (* and not the turnaround: CLK released with ATN, the device's Tdc (no minimum) *)
  let bit_iv =
    List.filter (fun (a, b) -> not (List.exists (fun (t, _) -> t > a && t < b) de || List.exists (fun (t, _) -> abs (t - a) <= 2) ae)) high_iv
  in
  let clk_high = List.map (fun (a, b) -> b - a) bit_iv in
  check "bit Ts (CLK true) >= 20 us everywhere" (List.for_all (fun w -> w >= us 20) clk_low);
  check "Tv (CLK false, data valid) >= 20 us everywhere" (List.for_all (fun w -> w >= us 20 - 1) clk_high);
  Printf.printf "  data-valid CLK false widths (cycles): %s; ready-to-send widths (cycles, min): %d\n"
    (show_ints (List.sort_uniq compare clk_high))
    (List.fold_left min max_int (List.filter_map (fun (a, b) -> if List.mem (a, b) bit_iv then None else Some (b - a)) high_iv));
  (* EOI: DATA true pulses while CLK is false, >= 60 us, starting >= 200 us after the DATA release before *)
  let data_low = pairs de in
  let eois = List.filter (fun (a, b) -> level_at ce a && level_at ce b && b - a >= us 60) data_low in
  Printf.printf "  EOI acknowledges (DATA pulses with CLK false): %s\n" (show_ints (List.map (fun (a, b) -> (b - a) / 60) eois));
  check "two EOI acknowledges of >= 60 us" (List.length eois = 2);
  List.iter
    (fun (a, _) ->
      let rel = List.fold_left (fun acc (t, v) -> if v && t < a then t else acc) 0 de in
      check "EOI ack >= 200 us after ready for data" (a - rel >= us 200))
    eois;
  Printf.printf "  CLK low widths (us): %s\n" (show_ints (List.sort_uniq compare (List.map (fun w -> w / 60) clk_low)));
  (* no device: a controller alone *)
  let bn2 = bench [ Proto.ir Cbm_iec.iec_controller_board ] [ ("atn", [ (0, uio 0) ]); ("clk", [ (0, uio 1) ]); ("data", [ (0, uio 2) ]) ] in
  let c2 = chip bn2 0 in
  ignore (I.push c2 "controller" "tokens" (bits 10 0x28));
  I.start c2 "controller" "session";
  run bn2 1;
  run_until ~limit:200_000 bn2 (fun () -> I.status c2 "controller" <> I.Busy);
  check "no device: Not_present" (I.status c2 "controller" = I.Failed 0);
  ()

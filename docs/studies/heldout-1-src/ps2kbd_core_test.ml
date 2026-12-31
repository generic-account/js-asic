(* PS/2 (ps2kbd_core.ml): our keyboard device and our host, uio 0 / 1 tied to uio 2 / 3. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio

let run () =
  print_endline "ps2: host and keyboard on uio 0 (CLK), uio 1 (DATA)";
  let bn = bench [ Proto.ir Ps2kbd_core.ps2kbd_board ] [ ("clk", [ (0, uio 0); (0, uio 2) ]); ("data", [ (0, uio 1); (0, uio 3) ]) ] in
  let c = chip bn 0 in
  (* the host first: its DATA rests low until it runs (see to_dev) *)
  I.start c "ps2_host" "host";
  run bn 10;
  I.start c "keyboard_device" "keyboard";
  run bn 1000;
  (* host -> device: Set LEDs (ED) and its argument (02), then Echo (EE) *)
  List.iter (fun v -> ignore (I.push c "ps2_host" "host_cmds" (bits 8 v))) [ 0xED; 0x02; 0xEE ];
  run bn 600_000;
  (* device -> host: a key press and release: 1C, F0 1C *)
  List.iter (fun v -> ignore (I.push c "keyboard_device" "keys" (bits 8 v))) [ 0x1C; 0xF0; 0x1C ];
  run bn 600_000;
  check_eq "host status" show_status I.Busy (I.status c "ps2_host");
  check_eq "device got" show_hexes [ 0xED; 0x02; 0xEE ] (drain c "keyboard_device" "commands");
  check_eq "host got (ok, stop, byte)" show_hexes (List.map (fun v -> 0x300 lor v) [ 0xFA; 0xFA; 0xEE; 0x1C; 0xF0; 0x1C ]) (drain c "ps2_host" "scan_codes");
  (* clock: device-made, 30 us halves *)
  let e = edges bn "clk" in
  let rec lows = function (t1, false) :: (t2, true) :: r -> (t2 - t1) :: lows r | _ :: r -> lows r | [] -> [] in
  print_endline ("  CLK low phases (cycles): " ^ show_ints (List.sort_uniq compare (lows e)));
  ()

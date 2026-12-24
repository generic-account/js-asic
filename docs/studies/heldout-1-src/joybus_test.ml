(* joybus: the console polls the controller on one shared open-drain pin. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uio = Proto.uio

let poll bn c ~cmd ~nc ~nr =
  I.write c "console" "command" (bits 24 cmd);
  I.write c "console" "command_bytes" (bits 2 nc);
  I.write c "console" "reply_bytes" (bits 4 nr);
  let from = bn.now in
  I.start c "console" "poll";
  step bn;
  run_until ~limit:200_000 bn (fun () -> I.status c "console" <> I.Busy);
  let st = I.status c "console" in
  (st, drain c "console" "reply", from)

let session gc =
  Printf.printf "joybus (%s): console and controller on uio 0\n" (if gc then "GameCube" else "N64");
  let bn = bench [ Proto.ir Joybus.joybus_board ] [ ("data", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.write c "pad_device" "gamecube" (bits 1 (if gc then 1 else 0));
  ignore (I.push c "pad_device" "pad_state" (Hardcaml.Bits.of_int64 ~width:64 0x1234_5678_9ABC_DEF0L));
  I.start c "pad_device" "controller";
  run bn 100;
  let st, r, from = poll bn c ~cmd:0 ~nc:1 ~nr:3 in
  check_eq "info status" show_status I.Done st;
  check_eq "info" show_hexes (if gc then [ 0x09; 0x00; 0x00 ] else [ 0x05; 0x00; 0x00 ]) r;
  (* the controller's answer starts 2..4 us (120..240 cycles) after the console stop bit's cell *)
  let e = edges_from bn "data" from in
  let falls = List.filter_map (fun (t, v) -> if v then None else Some t) e in
  let stop_start = List.nth falls 8 and reply_start = List.nth falls 9 in
  Printf.printf "  console stop bit at %d, reply at %d: %d cycles after the stop cell\n" stop_start reply_start (reply_start - stop_start - 240);
  check "turnaround 2..4 us" (let d = reply_start - stop_start - 240 in d >= 120 && d <= 240);
  run bn 2000;
  if gc then (
    let st, r, _ = poll bn c ~cmd:0x400300 ~nc:3 ~nr:8 in
    check_eq "poll status" show_status I.Done st;
    check_eq "poll" show_hexes [ 0x12; 0x34; 0x56; 0x78; 0x9A; 0xBC; 0xDE; 0xF0 ] r)
  else (
    let st, r, _ = poll bn c ~cmd:0x010000 ~nc:1 ~nr:4 in
    check_eq "buttons status" show_status I.Done st;
    check_eq "buttons" show_hexes [ 0x12; 0x34; 0x56; 0x78 ] r);
  (* nobody answers 0x02 (pak read without its address) *)
  run bn 2000;
  let st, _, _ = poll bn c ~cmd:0x020000 ~nc:1 ~nr:3 in
  check_eq "unknown command" show_status (I.Failed 0) st

let () =
  session false;
  session true;
  exit (if !failures = 0 then 0 else 1)

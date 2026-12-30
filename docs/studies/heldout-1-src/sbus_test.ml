(* S.BUS: the transmitter (inverted by a copy) into both receivers. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let frames = [ (List.init 16 (fun i -> (i * 131 + 172) land 0x7FF), 0x03); (List.init 16 (fun i -> 2047 - (i * 64)), 0x0C) ]

(* the host's unpacking of the raw receiver's 22 channel bytes *)
let unpack bytes =
  let bit k = (List.nth bytes (k / 8) lsr (k mod 8)) land 1 in
  List.init 16 (fun c -> List.fold_left (fun a j -> a lor (bit ((11 * c) + j) lsl j)) 0 (List.init 11 Fun.id))

(* [one]: sbus_core.ml's board, the transmitter on the S.BUS pin itself
   (uo 1) and both receivers on that line (ui 0, ui 1) *)
let run_with ?(one = false) prog () =
  print_endline "sbus: transmitter -> (inverted copy) -> raw receiver; uart level -> receiver";
  let nets = if one then [ ("sbus", [ (0, uo 1); (0, ui 0); (0, ui 1) ]) ] else [ ("uart", [ (0, uo 0); (0, ui 0) ]); ("sbus", [ (0, uo 1); (0, ui 1) ]) ] in
  let bn = bench [ Proto.ir prog ] nets in
  let c = chip bn 0 in
  I.write c "sbus_transmitter" "high_speed" (bits 1 1);
  I.start c "sbus_receiver" "receive_frames";
  I.start c "sbus_receiver_raw" "receive_raw";
  I.start c "sbus_transmitter" "transmit";
  run bn 1000;
  check "sbus idles low" (not (I.resolve [ (I.outputs c).(I.index (uo 1)) ]));
  List.iteri
    (fun k (chs, fl) ->
      List.iter (fun v -> ignore (I.push c "sbus_transmitter" "tx_channels" (bits 11 v))) chs;
      ignore (I.push c "sbus_transmitter" "tx_flags" (bits 8 fl));
      let raw = ref [] in
      (* 7 ms period + a 3 ms frame; the host drains the raw bytes as they come *)
      for _ = 1 to 60 do
        run bn 10_000;
        raw := !raw @ drain c "sbus_receiver_raw" "rx_bytes"
      done;
      let raw = !raw in
      Printf.printf " frame %d (cycle %d)\n" k bn.now;
      check_eq "channels" show_ints chs (drain c "sbus_receiver" "rx_channels");
      check_eq "status" show_hexes [ fl ] (drain c "sbus_receiver" "rx_status");
      check_eq "raw bytes" show_int 25 (List.length raw);
      check "raw: first flag on byte 0 only, no errors" (List.mapi (fun i w -> (w lsr 8) = if i = 0 then 2 else 0) raw |> List.for_all Fun.id);
      let b = List.map (fun w -> w land 0xFF) raw in
      check_eq "raw header" show_hex 0x0F (List.hd b);
      check_eq "raw channels (host unpacks)" show_ints chs (unpack (List.filteri (fun i _ -> i >= 1 && i <= 22) b));
      check_eq "raw flags" show_hex fl (List.nth b 23);
      check_eq "raw footer" show_hex 0 (List.nth b 24))
    frames;
  ()

let run = run_with Sbus.sbus_board

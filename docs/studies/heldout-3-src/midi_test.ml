(* MIDI: (1) MIDI OUT looped to MIDI IN on one chip: running status
   omitted on the wire and reapplied on receive, a realtime clock
   interleaved inside a message; (2) MIDI IN from a behavioural sender
   (another device's running status, realtime between status and data,
   data with no status, a sysex). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui
let bit = Midi.bit

let decode bn name =
  let e = edges bn name in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true e in
  let rec chars t acc =
    match List.find_opt (fun (c, l) -> c > t && not l) e with
    | None -> List.rev acc
    | Some (s, _) ->
        let b k = if level_at (s + (bit * k) + (bit / 2)) then 1 else 0 in
        let v = List.fold_left (fun a k -> a lor (b (k + 1) lsl k)) 0 (List.init 8 Fun.id) in
        chars (s + (bit * 9) + (bit / 2)) (v :: acc)
  in
  chars (-1) []

let m a b c = (a lsl 16) lor (b lsl 8) lor c

(* a UART waveform: bytes back to back from cycle t0, one idle bit between *)
let uart_wave t0 bytes =
  let tbl = Hashtbl.create 1 in
  List.iteri
    (fun i b ->
      let s = t0 + (i * 11 * bit) in
      let lv k = if k = 0 then false else if k = 9 then true else (b lsr (k - 1)) land 1 = 1 in
      for k = 0 to 9 do Hashtbl.replace tbl ((s / bit) + k) lv done;
      ignore s)
    bytes;
  fun t -> if t < t0 then None else
    let k = (t - t0) / bit in
    let i = k / 11 and j = k mod 11 in
    if i >= List.length bytes || j = 10 then Some { I.value = true; enable = true }
    else
      let b = List.nth bytes i in
      let v = if j = 0 then false else if j = 9 then true else (b lsr (j - 1)) land 1 = 1 in
      Some { I.value = v; enable = true }

let run () =
  print_endline "midi: OUT looped to IN";
  let bn = bench [ Proto.ir Midi.midi_board ] [ ("midi", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let msgs = [ 0x90; 0x3C; 0x40; 0x90; 0x3E; 0x40; 0x80; 0x3C; 0x00; 0x80; 0x3E; 0x00; 0xC0; 0x05; 0xC0; 0x06; 0xF2; 0x01; 0x02; 0x90; 0x40; 0x7F ] in
  List.iter (fun b -> ignore (I.push c "midi_tx" "tx_msgs" (bits 8 b))) msgs;
  I.start c "midi_rx" "receive_loop";
  I.start c "midi_tx" "transmit";
  (* a timing clock while the first message is on the wire: after its
     second byte has started *)
  run bn ((10 * bit) + 100);
  ignore (I.push c "midi_tx" "tx_rt" (bits 8 0xF8));
  run bn (25 * 10 * bit);
  let wire = decode bn "midi" in
  check_eq "on the wire (running status omitted, F8 at the next char)" show_hexes
    [ 0x90; 0x3C; 0xF8; 0x40; 0x3E; 0x40; 0x80; 0x3C; 0x00; 0x3E; 0x00; 0xC0; 0x05; 0x06; 0xF2; 0x01; 0x02; 0x90; 0x40; 0x7F ]
    wire;
  check_eq "messages received (status reapplied)" show_hexes
    [ m 0x90 0x3C 0x40; m 0x90 0x3E 0x40; m 0x80 0x3C 0; m 0x80 0x3E 0; m 0xC0 5 0; m 0xC0 6 0; m 0xF2 1 2; m 0x90 0x40 0x7F ]
    (drain c "midi_rx" "rx_msgs");
  check_eq "realtime received" show_hexes [ 0xF8 ] (drain c "midi_rx" "rx_rt");
  print_endline "midi: IN from a behavioural sender";
  let bn = bench [ Proto.ir Midi.midi_board ] [ ("in", [ (0, ui 0) ]); ("out", [ (0, uo 0) ]) ] in
  let c = chip bn 0 in
  let bytes = [ 0x3C; 0x40 (* no status yet: ignored *); 0x92; 0xF8; 0x3C; 0x40; 0x3E; 0xFE; 0x41 (* running status, realtime inside *);
                0xF0; 0x7E; 0x01; 0xF7 (* sysex *); 0x30 (* cancelled: ignored *); 0xD5; 0x10; 0x11 ] in
  drive bn "in" (uart_wave 1000 bytes);
  I.start c "midi_rx" "receive_loop";
  run bn (1000 + ((List.length bytes + 1) * 11 * bit));
  check_eq "messages" show_hexes
    [ m 0x92 0x3C 0x40; m 0x92 0x3E 0x41; m 0xF0 0 0; m 0xF0 0x7E 0; m 0xF0 0x01 0; m 0xF7 0 0; m 0xD5 0x10 0; m 0xD5 0x11 0 ]
    (drain c "midi_rx" "rx_msgs");
  check_eq "realtime" show_hexes [ 0xF8; 0xFE ] (drain c "midi_rx" "rx_rt");
  check_eq "no framing errors" show_hexes [] (drain c "midi_rx" "rx_errors")

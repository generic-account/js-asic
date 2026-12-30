(* S/PDIF loopback: chip-coded and host-coded transmitters into the receiver. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let samples = [ 0x123456; 0xABCDEF; 0x000001; 0x800000; 0x7FFFFF; 0x55AA33; 0x0F0F0F; 0xF0F0F0 ]

(* tx words: block start (frame 0, channel A), C U V, audio *)
let words = List.mapi (fun i s -> (if i = 0 then 1 lsl 27 else 0) lor ((i land 7) lsl 24) lor s) samples

let parity x = let rec go x p = if x = 0 then p else go (x lsr 1) (p lxor (x land 1)) in go x 0

(* the host's NRZI half slots of one subframe, LSB first, 4 words *)
let pre_b = [ 0; 1; 1; 0; 0; 0; 1; 1 ] and pre_m = [ 0; 1; 1; 0; 1; 1; 0; 0 ] and pre_w = [ 0; 1; 1; 0; 1; 0; 0; 1 ]

let halves i w =
  let pre = if i mod 2 = 1 then pre_w else if w lsr 27 = 1 then pre_b else pre_m in
  let d = w land 0x7FFFFFF in
  let bits = List.init 27 (fun k -> (d lsr k) land 1) @ [ parity d ] in
  let l = pre @ List.concat_map (fun b -> [ 0; 1 - b ]) bits in
  List.init 4 (fun j -> List.fold_left (fun acc k -> acc lor (List.nth l ((16 * j) + k) lsl k)) 0 (List.init 16 Fun.id))

let expect = List.mapi (fun i w -> ((if i mod 2 = 1 then 2 else if w lsr 27 = 1 then 1 else 4) lsl 28) lor (1 lsl 27) lor (w land 0x7FFFFFF)) words

let run_board name prog tx_inst ntx push =
  Printf.printf "spdif %s: transmitter looped to receiver\n" name;
  let bn = bench [ Proto.ir prog ] [ ("line", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  push c tx_inst;
  I.start c "spdif_rx" "receive_audio";
  I.start c tx_inst "transmit";
  run bn 6000;
  (* the host's part: the preamble is h xnor pol *)
  let host w =
    let h = (w lsr 29) land 7 and pol = (w lsr 28) land 1 in
    let rel = if pol = 1 then h else lnot h land 7 in
    if rel = 1 || rel = 2 || rel = 4 then Some ((rel lsl 28) lor (w land 0xFFFFFFF)) else None
  in
  let got = List.filter_map host (drain c "spdif_rx" "rx_subframes") in
  print_endline ("  got " ^ show_hexes got);
  let n = List.length got in
  check_eq "subframes" show_hexes (List.filteri (fun i _ -> i < n) expect) got;
  (* the last one has no next preamble to end it *)
  check "all subframes" (n >= ntx - 1)

(* a model transmitter at exactly 48 kHz: 9.765625 cycles a half slot *)
let exact () =
  print_endline "spdif rx: model transmitter at exactly 3.072 Mbit/s (48 kHz)";
  let halves = List.concat (List.mapi (fun i w -> List.concat_map (fun h -> List.init 16 (fun k -> (h lsr k) land 1)) (halves i w)) words) in
  let arr = Array.of_list halves in
  (* NRZI: a 0 changes the level *)
  let lv = Array.make (Array.length arr + 1) false in
  Array.iteri (fun i s -> lv.(i + 1) <- (if s = 0 then not lv.(i) else lv.(i))) arr;
  let bn = bench [ Proto.ir Spdif_rx.spdif_rx_board ] [ ("line", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let t0 = 50 in
  drive bn "line" (fun cyc ->
      let k = if cyc < t0 then 0 else 1 + int_of_float (float_of_int (cyc - t0) /. 9.765625) in
      Some { I.value = lv.(min k (Array.length arr)); enable = true });
  I.start c "spdif_rx" "receive_audio";
  run bn 5200;
  let host w =
    let h = (w lsr 29) land 7 and pol = (w lsr 28) land 1 in
    let rel = if pol = 1 then h else lnot h land 7 in
    if rel = 1 || rel = 2 || rel = 4 then Some ((rel lsl 28) lor (w land 0xFFFFFFF)) else None
  in
  let got = List.filter_map host (drain c "spdif_rx" "rx_subframes") in
  (* the first, read while the receiver locks on from reset, has parity_ok 0
     (the old reader), or is read right (a receiver that hunts the first
     preamble: the core's) *)
  check "first flagged or right" ((List.hd got lsr 27) land 1 = 0 || List.hd got = List.hd expect);
  check_eq "subframes 1..6" show_hexes (List.filteri (fun i _ -> i >= 1 && i < 7) expect) (List.filteri (fun i _ -> i < 6) (List.tl got))

let run () =
  run_board "chip-coded" Spdif.spdif_board "spdif_tx" 8 (fun c n -> List.iter (fun w -> ignore (I.push c n "tx_subframes" (bits 28 w))) words);
  run_board "host-coded" Spdif.spdif_host_coded_board "spdif_txh" 4 (fun c n ->
      List.iteri (fun i w -> List.iter (fun h -> ignore (I.push c n "tx_halves" (bits 16 h))) (halves i w)) (List.filteri (fun i _ -> i < 4) words));
  exact ();
  ()

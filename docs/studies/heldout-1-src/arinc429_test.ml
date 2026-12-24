(* ARINC 429: transmitter looped to receiver; also the wire bits of one word
   against the specification's bit order. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let parity x = let rec go x p = if x = 0 then p else go (x lsr 1) (p lxor (x land 1)) in go x 0

let () =
  print_endline "arinc429: tx looped to rx";
  let bn = bench [ Proto.ir Arinc429.arinc_board ] [ ("a", [ (0, uo 0); (0, ui 0) ]); ("b", [ (0, uo 1); (0, ui 1) ]) ] in
  let c = chip bn 0 in
  (* label 0o203 (altitude), SDI 0, data, SSM 3 *)
  let words = [ 0o203 lor (0x12345 lsl 10) lor (3 lsl 29); 0o310 lor (1 lsl 8) lor (0x7FFFF lsl 10); 0o001; 0x7FFFFFFF ] in
  List.iter (fun w -> ignore (I.push c "arinc_tx" "tx_words" (bits 31 w))) words;
  I.start c "arinc_rx" "receive_words";
  run bn 3000;
  I.start c "arinc_tx" "transmit";
  run bn (4 * 36 * 600 + 5000);
  (* the first word's wire bits: a rise on a = 1, on b = 0 *)
  let ea = List.filter snd (edges bn "a") and eb = List.filter snd (edges bn "b") in
  let rises = List.sort compare (List.map (fun (t, _) -> (t, 1)) ea @ List.map (fun (t, _) -> (t, 0)) eb) in
  let first32 = List.filteri (fun i _ -> i < 32) rises in
  let w0 = List.hd words in
  let label = w0 land 0xFF in
  let want = List.init 8 (fun i -> (label lsr (7 - i)) land 1) @ List.init 23 (fun i -> (w0 lsr (8 + i)) land 1) @ [ 1 - parity w0 ] in
  check_eq "wire bits of word 0" (fun l -> String.concat "" (List.map string_of_int l)) want (List.map snd first32);
  check "bit spacing 600 cycles"
    (let ts = List.map fst first32 in List.for_all2 (fun x y -> y - x = 600) (List.filteri (fun i _ -> i < 31) ts) (List.tl ts));
  let gap = match List.filteri (fun i _ -> i = 31 || i = 32) rises with [ (x, _); (y, _) ] -> y - x | _ -> 0 in
  Printf.printf "  word 0 last bit to word 1 first bit: %d cycles (%d bit times)\n" gap (gap / 600);
  check "gap after bit 32 >= 4 bit times" (gap - 600 >= 4 * 600);
  check_eq "rx words" show_hexes (List.map (fun w -> (1 lsl 31) lor w) words) (drain c "arinc_rx" "rx_words");
  check_eq "rx errors" show_ints [] (drain c "arinc_rx" "rx_errors");
  exit (if !failures = 0 then 0 else 1)

(* IrDA SIR 115.2k: (1) the chip's TX into a behavioural transceiver
   module whose RXD (low per light pulse, 0.2 us later) feeds the chip's
   RX (loopback through the air); (2) a behavioural far-end sender
   driving RXD with pulses of the spec's minimum (1.41 us = 85 cycles)
   and maximum (2.23 us = 134 cycles) width at the rate's limits
   (+-0.87 %: bit 516 and 525 cycles), idle gaps between characters.
   Checked: bytes, every TXD pulse 98 cycles (1.63 us), pulse starts on a
   521-cycle grid inside a character, no pulse for 1 bits, idle low. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let uniq l = List.sort_uniq compare l

(* decode a TXD trace the IrPHY way: a pulse = a 0 bit at its start;
   characters from each start pulse, bits at 521-cycle steps *)
let decode_tx edges =
  let starts = rises edges in
  let rec go acc = function
    | [] -> List.rev acc
    | s :: rest ->
        let bit k = not (List.exists (fun r -> abs (r - (s + (k * 521))) <= 2) rest) in
        let v = List.fold_left (fun a k -> if bit (k + 1) then a lor (1 lsl k) else a) 0 (List.init 8 Fun.id) in
        let rest = List.filter (fun r -> r > s + (9 * 521) + 260) rest in
        go (v :: acc) rest
  in
  go [] starts

let loopback (name, board) =
  Printf.printf "irda (1): TX -> air -> RX (%s)\n" name;
  let bn = bench [ Proto.ir board ] [ ("txd", [ (0, uo 0) ]); ("rxd", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  (* the module: RXD low while the LED was on 12 cycles (0.2 us) ago *)
  let hist = Array.make 16 false in
  drive bn "rxd" (fun t ->
      let led = match bn.last.(net bn "txd") with Some v -> v | None -> false in
      hist.(t mod 16) <- led;
      Some { I.value = not hist.((t + 16 - 12) mod 16); enable = true });
  let msg = [ 0xC0; 0xFF; 0x00; 0x55; 0xAA; 0x01; 0x80; 0xC1 ] in
  List.iter (fun v -> ignore (I.push c (if name = "irda_board" then "irda_tx" else "irda_tx_loop") "tx_bytes" (bits 8 v))) msg;
  I.start c "irda_rx" "receive_bytes";
  if name = "irda_board" then (I.write c "irda_tx" "n" (bits 8 (List.length msg)); I.start c "irda_tx" "transmit_n")
  else I.start c "irda_tx_loop" "transmit";
  run bn (8 * 10 * 521 + 3000);
  check_eq "received bytes" show_hexes msg (drain c "irda_rx" "rx_bytes");
  let e = edges bn "txd" in
  let r = rises e and f = falls e in
  check_eq "every TXD pulse 98 cycles (1.63 us; 3/16 bit = 97.7)" show_ints [ 98 ] (uniq (List.map2 (fun a b -> b - a) r f));
  check_eq "TXD decodes (pulse = 0, LSB first) to the bytes" show_hexes msg (decode_tx e);
  (* pulses start on the bit grid: gaps between pulse starts are multiples of 521 *)
  let gaps = uniq (List.map (fun d -> d mod 521) (List.map2 (fun a b -> b - a) (List.filteri (fun i _ -> i < List.length r - 1) r) (List.tl r))) in
  check_eq "pulse starts on the 521-cycle grid (back-to-back characters)" show_ints [ 0 ] gaps;
  check "TXD idles low (LED off) at the end" (match bn.last.(net bn "txd") with Some v -> not v | None -> false)

(* a far-end sender: character bytes with per-character pulse width and
   bit time, [gap] idle cycles before each *)
let far_end () =
  print_endline "irda (2): far-end sender, pulses 1.41..2.23 us, rate +-0.87 %";
  let bn = bench [ Proto.ir Irda.irda_board ] [ ("txd", [ (0, uo 0) ]); ("rxd", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let chars = [ (0x3A, 85, 516, 200); (0xC5, 134, 525, 0); (0x00, 85, 525, 1000); (0xFF, 134, 516, 50); (0x7E, 98, 521, 0); (0x81, 85, 525, 0) ] in
  let pulses = ref [] and t = ref 500 in
  List.iter
    (fun (v, w, p, gap) ->
      t := !t + gap;
      let bits = false :: List.init 8 (fun k -> (v lsr k) land 1 = 1) @ [ true ] in
      List.iteri (fun k bt -> if not bt then pulses := (!t + (k * p), w) :: !pulses) bits;
      t := !t + (10 * p))
    chars;
  let ps = !pulses in
  drive bn "rxd" (fun now -> Some { I.value = not (List.exists (fun (s, w) -> now >= s && now < s + w) ps); enable = true });
  I.start c "irda_rx" "receive_bytes";
  run bn (!t + 2000);
  check_eq "received bytes" show_hexes (List.map (fun (v, _, _, _) -> v) chars) (drain c "irda_rx" "rx_bytes");
  check_eq "no framing errors" show_ints [] (drain c "irda_rx" "rx_errors")

let run () =
  List.iter loopback Irda.programs;
  far_end ()

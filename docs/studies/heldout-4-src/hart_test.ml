(* HART: (1) the chip's transmitter looped into its own demodulator and
   receiver: the wire decoded by the bench (zero crossings counted per bit
   window: 2 = 1200 Hz mark, 3 or 4 = 2200 Hz space), the tones and phase
   continuity checked on every half period, the characters 8O1; (2) the
   receiver fed by an ideal phase-continuous Bell 202 source at 1200 baud,
   and at +1 % and -1 % (tones and baud), the spec's tolerance. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio

let char_bits b =
  let par = (let rec pc x = if x = 0 then 0 else (x land 1) + pc (x lsr 1) in pc b) land 1 = 0 (* odd: set when the data's ones are even *) in
  (false :: List.init 8 (fun i -> (b lsr i) land 1 = 1)) @ [ par; true ]

(* an ideal source: bits from t0, [bit] cycles each, phase-continuous
   tones f1 (mark) and f0 (space); no carrier (low) outside *)
let fsk_source ~t0 ~scale bytes =
  let bitlen = 50_000.0 /. scale and f1 = 1200.0 *. scale and f0 = 2200.0 *. scale in
  let bs = Array.of_list (List.concat_map char_bits bytes) in
  let ph = Array.make (Array.length bs + 1) 0.0 in
  Array.iteri (fun i b -> ph.(i + 1) <- ph.(i) +. ((if b then f1 else f0) *. bitlen /. 60e6)) bs;
  fun t ->
    let x = float_of_int (t - t0) in
    let i = int_of_float (x /. bitlen) in
    if t < t0 || i >= Array.length bs then Some { I.value = false; enable = true }
    else
      let p = ph.(i) +. ((if bs.(i) then f1 else f0) *. (x -. (float_of_int i *. bitlen)) /. 60e6) in
      Some { I.value = int_of_float (2.0 *. p) land 1 = 1; enable = true }

(* the bench's own decode of the chip's wire *)
let decode_tx bn =
  let e = List.map fst (edges bn "fsk") in
  match e with
  | [] -> ([], [])
  | first :: _ ->
      let t0 = first - (18 * Hart.cell) (* the first bit is a start bit: 2200 Hz from phase 0, a crossing after 18 cells *) in
      let last = List.nth e (List.length e - 1) in
      let nbits = (last - t0 + Hart.bit_tx - 1) / Hart.bit_tx in
      let bitv i = let s = t0 + (i * Hart.bit_tx) in List.length (List.filter (fun t -> t > s && t <= s + Hart.bit_tx) e) = 2 in
      let bits = List.init nbits bitv in
      let rec chars acc = function
        | false :: rest when List.length rest >= 10 ->
            let d = List.filteri (fun i _ -> i < 8) rest in
            let v = List.fold_left (fun a (i, b) -> if b then a lor (1 lsl i) else a) 0 (List.mapi (fun i b -> (i, b)) d) in
            let par = List.nth rest 8 and stop = List.nth rest 9 in
            let ok = stop && par = List.nth (char_bits v) 9 in
            chars ((v, ok) :: acc) (List.filteri (fun i _ -> i >= 10) rest)
        | _ :: rest -> chars acc rest
        | [] -> List.rev acc
      in
      let rec gaps = function a :: (b :: _ as r) -> (b - a) :: gaps r | _ -> [] in
      (chars [] bits, gaps e)

let mk ?(loop = true) ?(prog = Hart.board) () =
  bench [ Proto.ir prog ] ((if loop then [ ("fsk", [ (0, uo 0); (0, ui 0) ]) ] else [ ("fsk", [ (0, ui 0) ]); ("tx", [ (0, uo 0) ]) ]) @ [ ("demod", [ (0, uio 0) ]) ])

let run () =
  print_endline "hart: TX looped into the demodulator and receiver";
  let msg = [ 0x82; 0x1A; 0x00 ] in
  let bn = mk () in
  let c = chip bn 0 in
  List.iter (fun b -> ignore (I.push c "hart_tx" "tx_bytes" (bits 8 b))) msg;
  I.write c "hart_tx" "n_bytes" (bits 6 (List.length msg));
  I.write c "hart_tx" "preamble" (bits 5 5);
  I.start c "hart_demod" "demodulate";
  I.start c "hart_rx" "receive_bytes";
  run bn 40_000;
  I.start c "hart_tx" "send_message";
  run_until ~limit:10_000_000 bn (fun () -> I.status c "hart_tx" = I.Done);
  run bn 200_000;
  let chars, gaps = decode_tx bn in
  check_eq "wire: characters (bench decode, 8O1)" show_hexes ([ 0xFF; 0xFF; 0xFF; 0xFF; 0xFF ] @ msg) (List.map fst chars);
  check "wire: odd parity and stop bits" (List.for_all snd chars);
  let lo = List.fold_left min max_int gaps and hi = List.fold_left max 0 gaps in
  Printf.printf "  half periods: %d .. %d cycles (2200 Hz: 13636, 1200 Hz: 25000)\n" lo hi;
  check "tones: half periods of 18 cells (2201.8 Hz) and 33 cells (1200.96 Hz), within 1 %"
    (List.mem (18 * Hart.cell) gaps && List.mem (33 * Hart.cell) gaps
     && abs_float ((float (18 * Hart.cell) /. 13636.36) -. 1.0) < 0.01 && abs_float ((float (33 * Hart.cell) /. 25000.0) -. 1.0) < 0.01);
  check "phase continuity: every half period between the two tones' (no short or long crossing)" (lo >= 18 * Hart.cell && hi <= 33 * Hart.cell);
  let got = drain c "hart_rx" "rx_bytes" in
  Printf.printf "  received: %s\n" (show_hexes got);
  let n = List.length got in
  check_eq "receiver: the message after the preamble, parity good" show_hexes (List.map (fun b -> 0x100 lor b) msg)
    (List.filteri (fun i _ -> i >= n - 3) got);
  check "receiver: at least 3 preamble characters 0xFF good" (List.length (List.filter (( = ) 0x1FF) got) >= 3);
  let wire = List.map fst (edges bn "fsk") in
  if Hart.neutral then begin
    print_endline "hart: the direct form (Coding.cells ~n:66 ~states:6) makes the same wire";
    let bn2 = mk ~prog:(Lazy.force Hart.board_cells) () in
    let c2 = chip bn2 0 in
    List.iter (fun b -> ignore (I.push c2 "hart_tx_cells" "tx_bytes" (bits 8 b))) msg;
    I.write c2 "hart_tx_cells" "n_bytes" (bits 6 (List.length msg));
    I.write c2 "hart_tx_cells" "preamble" (bits 5 5);
    I.start c2 "hart_demod" "demodulate";
    I.start c2 "hart_rx" "receive_bytes";
    run bn2 40_000;
    I.start c2 "hart_tx_cells" "send_message_c";
    run_until ~limit:10_000_000 bn2 (fun () -> I.status c2 "hart_tx_cells" = I.Done);
    run bn2 200_000;
    let w2 = List.map fst (edges bn2 "fsk") in
    let rel l = match l with [] -> [] | h :: _ -> List.map (fun t -> t - h) l in
    check_eq "cells form: the same crossings (relative to the first)" show_int (List.length wire) (List.length w2);
    check "cells form: every crossing at the same offset" (rel wire = rel w2);
    let got2 = drain c2 "hart_rx" "rx_bytes" in
    check_eq "cells form: received message" show_hexes (List.map (fun b -> 0x100 lor b) msg) (List.filteri (fun i _ -> i >= List.length got2 - 3) got2)
  end;
  List.iter
    (fun scale ->
      Printf.printf "hart: receiver from an ideal Bell 202 source, x%.2f\n" scale;
      let bn = mk ~loop:false () in
      let c = chip bn 0 in
      let bytes = [ 0xFF; 0xFF; 0xFF; 0x86; 0x26; 0xB4 ] in
      drive bn "fsk" (fsk_source ~t0:60_000 ~scale bytes);
      I.start c "hart_demod" "demodulate";
      I.start c "hart_rx" "receive_bytes";
      run bn (60_000 + int_of_float (float (List.length bytes * 11 * 50_000) /. scale) + 200_000);
      let got = drain c "hart_rx" "rx_bytes" in
      check_eq (Printf.sprintf "x%.2f: characters (parity ok @ byte)" scale) show_hexes (List.map (fun b -> 0x100 lor b) bytes) got)
    [ 1.0; 1.01; 0.99 ]

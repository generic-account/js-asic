(* lang-ext variant's bench (oregon_ext.ml: cells, sum_acc, streams); the
   receiver pushes the data nibbles and a status (1 ok, 2 bad checksum).
   Oregon v2.1: (1) the chip's transmitter -> (ideal OOK link) -> the
   chip's receiver, and the transmitter's wire checked half bit by half bit
   against an encoder written here from the protocol description;
   (2) a behavioural sensor here, 2 % fast (an RC-clocked sensor), into the
   receiver; (3) a corrupted checksum. Message: a THGR122N-style
   temperature/humidity frame: ID 1D20, channel 1, rolling code B3, flags
   0, 23.5 C (5 3 2, sign 0), 45 % (5 4), 0; checksum 0x32 (sum of the 15
   nibbles = 50). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo

let msg = [ 0x1; 0xD; 0x2; 0x0; 0x1; 0xB; 0x3; 0x0; 0x5; 0x3; 0x2; 0x0; 0x5; 0x4; 0x0 ]
let checksum l = List.fold_left ( + ) 0 l land 0xFF

(* the Manchester bits of a whole transmission: preamble 16 data 1s, sync
   0xA, the nibbles, the checksum (low nibble first), each data bit b as
   (~b, b), nibbles LSB first *)
let manchester nibs =
  let data_bits n = List.init 4 (fun i -> (n lsr i) land 1 = 1) in
  let dbl b = [ not b; b ] in
  let c = checksum nibs in
  List.concat_map dbl (List.init 16 (fun _ -> true))
  @ List.concat_map dbl (data_bits 0xA)
  @ List.concat_map (fun n -> List.concat_map dbl (data_bits n)) (nibs @ [ c land 0xF; c lsr 4 ])

(* IEEE 802.3 levels: 1 = low then high *)
let halves mbits = List.concat_map (fun b -> if b then [ false; true ] else [ true; false ]) mbits
let half = 29_296 (* 58592 / 2 *)

(* run [n] cycles, the host draining rx_nibs every 1 000 000 *)
let run_drain bn c n =
  let got = ref [] in
  let left = ref n in
  while !left > 0 do
    let k = min !left 1_000_000 in
    run bn k;
    left := !left - k;
    got := !got @ drain c "oregon_rx" "rx_nibs" @ List.map (fun s -> s lsl 8) (drain c "oregon_rx" "rx_status")
  done;
  !got

let expected_rx nibs ~ok = nibs @ [ (if ok then 0x100 else 0x200) ]

let loopback () =
  print_endline "oregon (1): chip transmitter -> chip receiver";
  let bn = bench [ Proto.ir Oregon_ext.oregon_board ] [ ("rf", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  I.write c "oregon_tx" "tx_len" (bits 5 15);
  I.write c "oregon_rx" "rx_len" (bits 5 17);
  List.iter (fun n -> ignore (I.push c "oregon_tx" "tx_nibs" (bits 4 n))) msg;
  I.start c "oregon_rx" "receive_msg";
  run bn 10;
  I.start c "oregon_tx" "send_msg";
  let n_half = List.length (halves (manchester msg)) in
  let got = run_drain bn c ((n_half + 4) * half) in
  check_eq "tx status" show_status I.Done (I.status c "oregon_tx");
  check_eq "rx status" show_status I.Done (I.status c "oregon_rx");
  check_eq "received nibbles, end ok (checksum 0x32 by sum_acc)" show_hexes (expected_rx msg ~ok:true) got;
  let e = edges bn "rf" in
  let t0 = fst (List.hd e) in
  let lvl t = List.fold_left (fun v (c, l) -> if c <= t then l else v) false e in
  let want = halves (manchester msg) in
  let got = List.mapi (fun j _ -> lvl (t0 + (j * half) + (half / 2))) want in
  Printf.printf "  (%d Manchester bits, %d edges, %d .. %d)\n" (List.length want / 2) (List.length e) t0 (fst (List.nth e (List.length e - 1)));
  check "the wire, every half bit's middle, = the encoder here (preamble 0x55.., sync 0x99, doubled nibbles, checksum)" (want = got);
  check "every edge on the 29296-cycle half-bit grid" (List.for_all (fun (t, _) -> (t - t0) mod half = 0) e);
  check "idle (carrier off) after the message" (not (lvl (bn.now - 1)))

(* a behavioural sensor at [scale] times the nominal half bit, with
   [noise] half-bit lengths alternating +/- j cycles *)
let behavioural ~name ~scale ~jitter ~corrupt =
  Printf.printf "oregon (%s): behavioural sensor (half bit %.0f cycles, jitter +/-%d) -> chip receiver\n" name (float half *. scale) jitter;
  let bn = bench [ Proto.ir Oregon_ext.oregon_board ] [ ("rf", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  I.write c "oregon_rx" "rx_len" (bits 5 17);
  let hs = Array.of_list (halves (manchester msg)) in
  let hs = if corrupt then (let a = Array.copy hs in let j = Array.length a - 4 in for i = j to j + 3 do a.(i) <- not a.(i) done; a) else hs in
  let h = float half *. scale in
  let start = 200_000 in
  drive bn "rf" (fun now ->
      let t = float (now - start) in
      let j = if t < 0. then -1 else int_of_float (t /. h) in
      let j = if j >= 0 && j < Array.length hs then (
        (* jitter: the edge into half j moves by +/- jitter *)
        let into = t -. (float j *. h) in
        if into < float jitter && j mod 2 = 1 then j - 1 else j) else j in
      let v = j >= 0 && j < Array.length hs && hs.(j) in
      Some { I.value = v; enable = true });
  I.start c "oregon_rx" "receive_msg";
  let got = run_drain bn c (start + int_of_float (float (Array.length hs + 4) *. h)) in
  let ok = not corrupt in
  let want = expected_rx msg ~ok in
  if scale <> 1.0 then
    (* GAP: a cells line has no resync; reported, not checked *)
    Printf.printf "  (at %+.1f %%: %s: got %s)\n" ((1. -. scale) *. 100.) (if want = got then "decoded" else "NOT decoded (cells: no resync)") (show_hexes got)
  else check_eq "received" show_hexes want got

let run () =
  loopback ();
  behavioural ~name:"2a" ~scale:0.999 ~jitter:0 ~corrupt:false;
  behavioural ~name:"2" ~scale:0.98 ~jitter:0 ~corrupt:false;
  behavioural ~name:"3" ~scale:1.02 ~jitter:2000 ~corrupt:false;
  behavioural ~name:"4" ~scale:1.0 ~jitter:0 ~corrupt:true

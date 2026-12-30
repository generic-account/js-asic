(* FlexRay (flexray_core.ml: the chip-coded frame compliant too): both transmitters looped to the receiver; the wire bits against
   a model coder (TSS, FSS, BSS per byte, FES, header and frame CRC). *)
open Protodsl
open Dut
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui

let crc ~width ~poly ~init bitsl =
  let mask = (1 lsl width) - 1 in
  List.fold_left (fun r b -> let f = b lxor ((r lsr (width - 1)) land 1) in ((r lsl 1) lxor (if f = 1 then poly else 0)) land mask) init bitsl

let bits_of v n = List.init n (fun i -> (v lsr (n - 1 - i)) land 1)

let frame_id = 0x05A and cyc = 0x11
let payload = [ 0xDE; 0xAD; 0xBE; 0xEF ]
let len = List.length payload / 2

let hcrc = crc ~width:11 ~poly:0x385 ~init:0x1A (bits_of 0 1 @ bits_of 0 1 @ bits_of frame_id 11 @ bits_of len 7)

(* R PPI NF SYNC STARTUP ID(11) LEN(7) HCRC(11) CYC(6) *)
let hdr = (0 lsl 39) lor (0 lsl 38) lor (1 lsl 37) lor (0 lsl 36) lor (0 lsl 35) lor (frame_id lsl 24) lor (len lsl 17) lor (hcrc lsl 6) lor cyc
let hdr_bytes = List.init 5 (fun i -> (hdr lsr (8 * (4 - i))) land 0xFF)
let fcrc = crc ~width:24 ~poly:0x5D6DCB ~init:0xFEDCBA (List.concat_map (fun b -> bits_of b 8) (hdr_bytes @ payload))
let all_bytes = hdr_bytes @ payload @ [ fcrc lsr 16; (fcrc lsr 8) land 0xFF; fcrc land 0xFF ]

(* the FlexRay wire: TSS(9) FSS then BSS+byte each, FES *)
let wire = List.init 9 (fun _ -> 0) @ [ 1 ] @ List.concat_map (fun b -> [ 1; 0 ] @ bits_of b 8) all_bytes @ [ 0; 1 ]

let run name start =
  Printf.printf "flexray %s: tx looped to rx\n" name;
  let bn = bench [ Proto.ir Flexray_core.flexray_board ] [ ("bus", [ (0, uo 0); (0, ui 0) ]); ("txen", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  I.write c "flexray_tx" "hdr" (Hardcaml.Bits.of_int ~width:40 hdr);
  I.write c "flexray_tx" "words" (bits 7 len);
  I.write c "flexray_tx" "symbols" (bits 9 (List.length all_bytes));
  List.iter (fun w -> ignore (I.push c "flexray_tx" "tx_payload" (bits 16 w))) [ 0xDEAD; 0xBEEF ];
  List.iter (fun b -> ignore (I.push c "flexray_tx" "tx_symbols" (bits 10 (0x200 lor b)))) all_bytes;
  I.start c "flexray_rx" "receive_frames";
  run bn 200;
  let t0 = bn.now in
  I.start c "flexray_tx" start;
  run bn 1500;
  (* sample the bus wire at each bit middle, from the TSS's fall *)
  let e = edges_from bn "bus" t0 in
  let level_at t = List.fold_left (fun l (c, v) -> if c <= t then v else l) true e in
  let t_fall = match e with (c, false) :: _ -> c | _ -> 0 in
  let sampled = List.init (List.length wire + 1) (fun i -> if level_at (t_fall + (6 * i) + 3) then 1 else 0) in
  let show l = String.concat "" (List.map string_of_int l) in
  print_endline ("  want " ^ show wire ^ " 1");
  print_endline ("  wire " ^ show sampled);
  let rx = drain c "flexray_rx" "rx_frames" in
  print_endline ("  rx_frames " ^ show_hexes rx ^ " headers " ^ show_hexes (drain c "flexray_rx" "rx_headers") ^ " payload " ^ show_hexes (drain c "flexray_rx" "rx_payload"));
  (sampled = wire @ [ 1 ], rx)

let run () =
  let ok, rx = run "host-coded" "send_frame_hostcoded" in
  check "wire is FlexRay" ok;
  check_eq "rx: crc ok, FES ok, hcrc, cycle, length" show_hexes [ (3 lsl 24) lor (hcrc lsl 13) lor (cyc lsl 7) lor len ] rx;
  let ok, rx = run "chars" "send_frame" in
  check "wire is FlexRay (chip-coded: FES right after the CRC)" ok;
  check_eq "rx: crc ok, FES ok" show_hexes [ (3 lsl 24) lor (hcrc lsl 13) lor (cyc lsl 7) lor len ] rx;
  ()

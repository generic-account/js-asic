(* CRSF bench: a behavioural handset on the one wire (the chip's crsf_tx
   and crsf_rx tied), at the true 420 kbaud (bit edges at round(k x
   60e6 / 420000) cycles; the chip runs 143 cycles a bit). It sends an RC
   frame to the module (EE) every 4 ms; the host checks the CRC and
   supplies the answer (LINK_STATISTICS, its CRC computed here). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uio = Proto.uio
let m = "crsf_module"

(* CRC-8/DVB-S2: poly D5, init 0, MSB first *)
let crc8 l =
  List.fold_left
    (fun c b ->
      let c = ref (c lxor b) in
      for _ = 1 to 8 do c := if !c land 0x80 <> 0 then ((!c lsl 1) lxor 0xD5) land 0xFF else (!c lsl 1) land 0xFF done;
      !c)
    0 l

let frame addr typ payload = [ addr; List.length payload + 2; typ ] @ payload @ [ crc8 (typ :: payload) ]
let edge k = (k * 60_000_000 + 210_000) / 420_000 (* the k-th bit edge, rounded *)

let wave bytes =
  let bits = List.concat_map (fun b -> (false :: List.init 8 (fun i -> (b lsr i) land 1 = 1)) @ [ true ]) bytes in
  let n = List.length bits in
  let a = Bytes.make (edge n) '1' in
  List.iteri (fun k v -> for c = edge k to edge (k + 1) - 1 do Bytes.set a c (if v then '1' else '0') done) bits;
  Bytes.to_string a

let mk () =
  let bn = bench [ Proto.ir Crsf.crsf_board ] [ ("wire", [ (0, uio 0); (0, ui 0) ]) ] in
  let w = ref "" and w0 = ref 0 in
  drive bn "wire" (fun c ->
      let i = c - !w0 in
      if i >= 0 && i < String.length !w then Some { I.value = !w.[i] = '1'; enable = true } else None);
  (bn, w, w0)

let decode bn t0 =
  let e = edges_from bn "wire" t0 in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true e in
  let rec go t acc =
    match List.find_opt (fun (c, l) -> c > t && not l) e with
    | None -> List.rev acc
    | Some (s, _) ->
        let b = List.fold_left (fun a k -> if level_at (s + 71 + (143 * (k + 1))) then a lor (1 lsl k) else a) 0 (List.init 8 Fun.id) in
        go (s + (143 * 9) + 71) ((s, b) :: acc)
  in
  go t0 []

let rc_payload = List.init 22 (fun i -> (i * 29 + 7) land 0xFF)
let link_stats = [ 0x3C; 0x40; 0x64; 0x0A; 0x00; 0x04; 0x02; 0x3A; 0x5F; 0x0C ]

let send_frame (bn, w, w0) bytes ~after =
  w := wave bytes;
  w0 := bn.now;
  let fe = bn.now + String.length !w in
  run bn (String.length !w + after);
  fe

let run () =
  print_endline "crsf: an RC frame to the module, the module answers with LINK_STATISTICS";
  let ((bn, _, _) as t) = mk () in
  let c = chip bn 0 in
  I.write c m "plen" (bits 8 (List.length link_stats));
  let answer = (0x14 :: link_stats) @ [ crc8 (0x14 :: link_stats) ] in
  List.iter (fun b -> ignore (I.push c m "reply" (bits 8 b))) answer;
  I.start c m "serve";
  run bn 6000;
  let fe = send_frame t (frame 0xEE 0x16 rc_payload) ~after:(4 * 60_000 - 3000) in
  check_eq "payload to the host" show_hexes rc_payload (drain c m "payload");
  let fr = drain c m "frames" in
  check_eq "frames: type @ CRC" show_hexes [ (0x16 lsl 8) lor crc8 (0x16 :: rc_payload) ] fr;
  check "host: the CRC checks" (match fr with [ x ] -> x land 0xFF = crc8 ((x lsr 8) :: rc_payload) | _ -> false);
  let got = decode bn fe in
  check_eq "the answer" show_hexes (frame 0xEA 0x14 link_stats) (List.map snd got);
  (match got with
  | (s, _) :: _ ->
      let d = s - fe in
      Printf.printf "  turnaround %d cycles (%.2f us) after the RC frame's last stop bit\n" d (float d /. 60.);
      check "turnaround ~20 us (19..21)" (d >= 1140 && d <= 1260);
      let last, _ = List.nth got (List.length got - 1) in
      let e = last + (10 * 143) in
      Printf.printf "  the answer ends %.1f us after the RC frame\n" (float (e - fe) /. 60.);
      check "the answer ends before the next RC frame (4 ms period)" (e - fe < 4 * 60_000 - (26 * 10 * 143))
  | [] -> check "answered" false);
  check_eq "events" show_ints [ 3 ] (drain c m "status");
  (* no answer queued: none sent *)
  let fe = send_frame t (frame 0xEE 0x16 rc_payload) ~after:6000 in
  ignore (drain c m "payload");
  ignore (drain c m "frames");
  check_eq "no answer queued: silence" show_int 0 (List.length (decode bn fe));
  check_eq "events: No_reply" show_ints [ 2 ] (drain c m "status");
  (* a frame of another type to the module: kept for the host, no answer *)
  List.iter (fun b -> ignore (I.push c m "reply" (bits 8 b))) answer;
  let fe = send_frame t (frame 0xEE 0x2D [ 0xEE; 0xEA; 0x01; 0x02 ]) ~after:6000 in
  check_eq "other type: payload" show_hexes [ 0xEE; 0xEA; 0x01; 0x02 ] (drain c m "payload");
  check_eq "other type: silence" show_int 0 (List.length (decode bn fe));
  check_eq "events: Other_frame" show_ints [ 0 ] (drain c m "status");
  ignore (drain c m "frames");
  (* a frame to the flight controller (C8): not ours *)
  let fe = send_frame t (frame 0xC8 0x16 rc_payload) ~after:6000 in
  check_eq "to C8: silence" show_int 0 (List.length (decode bn fe));
  check_eq "to C8: nothing to the host" show_int 0 (List.length (drain c m "payload"));
  ignore (drain c m "status");
  (* the next RC frame gets the queued answer *)
  let fe = send_frame t (frame 0xEE 0x16 rc_payload) ~after:30000 in
  check_eq "events: Replied" show_ints [ 3 ] (drain c m "status");
  check_eq "answer again" show_hexes (frame 0xEA 0x14 link_stats) (List.map snd (decode bn fe))

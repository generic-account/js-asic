(* S.BUS2 bench: a behavioural receiver sends S.BUS2 frames (100 kbaud
   8E2 inverted, 600 cycles a bit, 25 bytes back to back), then listens;
   two sensors (slot 3 and slot 13) share the wire. The wire is the
   receiver's level, or a sensor's tx while its oe is high (idle low).
   Slot k of a group starts 2000 + 660 k us after the frame's end. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let bit = 600
let us x = x * 60
let s1 = "sbus2_sensor#1" and s2 = "sbus2_sensor#2"
let par b = List.fold_left (fun p i -> p lxor ((b lsr i) land 1)) 0 (List.init 8 Fun.id)

(* wire levels of characters: start 1, data inverted, parity inverted, 2 stop 0 *)
let chars_wave bytes =
  let a = Buffer.create 100_000 in
  let put v n = for _ = 1 to n do Buffer.add_char a (if v then '1' else '0') done in
  List.iter
    (fun b ->
      put true bit;
      for i = 0 to 7 do put ((b lsr i) land 1 = 0) bit done;
      put (par b = 0) bit;
      put false (2 * bit))
    bytes;
  Buffer.contents a

type b = { bn : bench; mutable w : string; mutable w0 : int; log : Buffer.t }

let mk () =
  let nets = List.concat (List.init 2 (fun i -> [ (Printf.sprintf "rx%d" i, [ (0, ui i) ]); (Printf.sprintf "tx%d" i, [ (0, uo (2 * i)) ]); (Printf.sprintf "oe%d" i, [ (0, uo ((2 * i) + 1)) ]) ])) in
  let bn = bench [ Proto.ir Sbus2_ext.sbus2_board ] nets in
  let s = { bn; w = ""; w0 = 0; log = Buffer.create 1_000_000 } in
  let lv name = match bn.last.(net bn name) with Some v -> v | None -> true in
  let wire c =
    let i = c - s.w0 in
    let rcv = i >= 0 && i < String.length s.w && s.w.[i] = '1' in
    let sensor k = lv (Printf.sprintf "oe%d" k) && lv (Printf.sprintf "tx%d" k) in
    rcv || sensor 0 || sensor 1
  in
  for i = 0 to 1 do
    drive bn (Printf.sprintf "rx%d" i) (fun c -> Some { I.value = wire c; enable = true })
  done;
  (s, wire)

let step (s, wire) =
  Buffer.add_char s.log (if wire s.bn.now then '1' else '0');
  Harness.step s.bn

let run_for t n = for _ = 1 to n do step t done

(* a frame: 0F, 22 channel bytes, flags, end; returns the frame's end *)
let frame (s, w) ending =
  let data = List.init 22 (fun i -> (i * 37) land 0xFF) in
  s.w <- chars_wave ((0x0F :: data) @ [ 0x00; ending ]);
  s.w0 <- s.bn.now;
  let fe = s.w0 + String.length s.w in
  run_for (s, w) (String.length s.w + us 8000);
  fe

(* the characters on the wire from [t0]: (start, byte, parity ok) *)
let decode (s, _) t0 t1 =
  let a = Buffer.contents s.log in
  let lvl i = i < String.length a && a.[i] = '1' in
  let rec go i acc =
    if i >= t1 then List.rev acc
    else if not (lvl i) then go (i + 1) acc
    else
      let v = List.fold_left (fun v k -> if not (lvl (i + (bit / 2) + (bit * (k + 1)))) then v lor (1 lsl k) else v) 0 (List.init 8 Fun.id) in
      let p = if lvl (i + (bit / 2) + (9 * bit)) then 0 else 1 in
      go (i + (11 * bit)) ((i, v, p = par v) :: acc)
  in
  go t0 []

let bitrev5 x = List.fold_left (fun a i -> a lor (((x lsr i) land 1) lsl (4 - i))) 0 (List.init 5 Fun.id)
let slot_id s = (bitrev5 s lsl 3) lor 3
let show_chars l = String.concat " " (List.map (fun (t, v, p) -> Printf.sprintf "%02x%s@%d" v (if p then "" else "!par") t) l)

let check_slot name t fe slot value =
  let got = decode t fe (fe + us 8000) in
  Printf.printf "  %s: %s (relative to the frame's end)\n" name (show_chars (List.map (fun (a, v, p) -> (a - fe, v, p)) got));
  check_eq (name ^ ": bytes (ID, value hi, lo)") show_hexes [ slot_id slot; value lsr 8; value land 0xFF ] (List.map (fun (_, v, _) -> v) got);
  check (name ^ ": parity") (List.for_all (fun (_, _, p) -> p) got);
  match got with
  | (a, _, _) :: _ ->
      let want = us (2000 + (660 * (slot land 7))) in
      let d = a - fe - want in
      Printf.printf "  %s: slot start %+d cycles from 2000 + 660 x %d us\n" name d (slot land 7);
      check (name ^ ": slot start within 1 us") (abs d <= 60);
      check (name ^ ": back to back, 3 x 120 us") (List.map (fun (a', _, _) -> a' - a) got = [ 0; 12 * bit; 24 * bit ])
  | [] -> check (name ^ ": answered") false

let run () =
  print_endline "sbus2_ext: two sensors (slots 3 and 13) answer after the frames that select their groups";
  let ((s, _) as t) = mk () in
  let c = chip s.bn 0 in
  I.write c s1 "my_slot" (bits 5 3);
  I.write c s2 "my_slot" (bits 5 13);
  ignore (I.push c s1 "tele" (bits 16 0x1234));
  ignore (I.push c s2 "tele" (bits 16 0xBEEF));
  I.start c s1 "serve";
  I.start c s2 "serve";
  run_for t (us 2000);
  let fe = frame t 0x04 in
  check_slot "group 0 (end 04): slot 3" t fe 3 0x1234;
  let fe = frame t 0x14 in
  check_slot "group 1 (end 14): slot 13" t fe 13 0xBEEF;
  let fe = frame t 0x24 in
  check_eq "group 2 (end 24): silence" show_int 0 (List.length (decode t fe (fe + us 8000)));
  ignore (I.push c s1 "tele" (bits 16 0x0042));
  let fe = frame t 0x04 in
  check_slot "group 0 again, new value" t fe 3 0x0042;
  (* a plain S.BUS end byte (00): not S.BUS2 *)
  let fe = frame t 0x00 in
  check_eq "end 00: silence" show_int 0 (List.length (decode t fe (fe + us 8000)));
  let ev = drain c s1 "events" in
  check_eq "sensor 1 events (Frame x4, Answered x2, Bad_end)" show_ints [ 0; 1; 0; 0; 0; 1; 2 ] ev

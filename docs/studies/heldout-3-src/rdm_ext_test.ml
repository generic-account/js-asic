(* RDM responder bench: a behavioural controller (E1.20 Table 3-1:
   BREAK 200 us, MAB 16 us, 8N2 at 250 kbit/s = 240 cycles a bit, slots
   back to back) drives each responder's receiver; the bus is the
   controller's level and every responder's driver (tx where de is high,
   low wins: a collision model). A responder's receiver is off while its
   de is high (RE = not DE). The bus is decoded here: BREAKs, MABs and
   8N2 bytes. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let bit = 240
let us x = x * 60

(* ---- the controller ---- *)
let sum16 l = List.fold_left ( + ) 0 l land 0xFFFF
let be n v = List.init n (fun i -> (v lsr (8 * (n - 1 - i))) land 0xFF)
let ctrl_uid = 0x7FF0_00000001

let request ?(src = ctrl_uid) ?(tn = 5) ~dest ~cc ~pid pd =
  let body = [ 0xCC; 0x01; 24 + List.length pd ] @ be 6 dest @ be 6 src @ [ tn; 1; 0 ] @ be 2 0 @ [ cc ] @ be 2 pid @ [ List.length pd ] @ pd in
  body @ be 2 (sum16 body)

(* levels from cycle 0: BREAK, MAB, the bytes; ends idle *)
let wave ?(brk = us 200) ?(mab = us 16) bytes =
  let a = Buffer.create 100_000 in
  let put v n = for _ = 1 to n do Buffer.add_char a (if v then '1' else '0') done in
  put true (us 20);
  put false brk;
  put true mab;
  List.iter (fun b -> put false bit; for i = 0 to 7 do put ((b lsr i) land 1 = 1) bit done; put true (2 * bit)) bytes;
  Buffer.contents a

type b = { bn : bench; mutable ctrl : string; mutable c0 : int; buslog : Buffer.t; n : int }

let ctrl_level s c = let i = c - s.c0 in i < 0 || i >= String.length s.ctrl || s.ctrl.[i] = '1'

let mk prog n =
  let nets = List.concat (List.init n (fun i -> [ (Printf.sprintf "rx%d" i, [ (0, ui i) ]); (Printf.sprintf "tx%d" i, [ (0, uo (2 * i)) ]); (Printf.sprintf "de%d" i, [ (0, uo ((2 * i) + 1)) ]) ])) in
  let bn = bench [ Proto.ir prog ] nets in
  let s = { bn; ctrl = ""; c0 = 0; buslog = Buffer.create 1_000_000; n } in
  let lv name = match bn.last.(net bn name) with Some v -> v | None -> true in
  let drv i = (not (lv (Printf.sprintf "de%d" i))) || lv (Printf.sprintf "tx%d" i) in
  for i = 0 to n - 1 do
    drive bn (Printf.sprintf "rx%d" i) (fun c ->
        let others = List.for_all (fun j -> j = i || drv j) (List.init n Fun.id) in
        (* RE = not DE: while this responder drives, its receiver idles high *)
        let v = if not (drv i && lv (Printf.sprintf "de%d" i) = false) && lv (Printf.sprintf "de%d" i) then true else ctrl_level s c && others in
        Some { I.value = v; enable = true })
  done;
  s

let bus s = Buffer.contents s.buslog
let step s =
  Harness.step s.bn;
  let lv name = match s.bn.last.(net s.bn name) with Some v -> v | None -> true in
  let v = ref true in
  for i = 0 to s.n - 1 do
    if lv (Printf.sprintf "de%d" i) && not (lv (Printf.sprintf "tx%d" i)) then v := false
  done;
  Buffer.add_char s.buslog (if !v then '1' else '0')

(* responders' drive only (the controller's own bytes are known) *)
let send s ?brk ?mab bytes ~after =
  s.ctrl <- wave ?brk ?mab bytes;
  s.c0 <- s.bn.now;
  let end_ = s.c0 + String.length s.ctrl - us 0 in
  let t0 = s.bn.now in
  while s.bn.now < t0 + String.length s.ctrl + after do step s done;
  (* the request's last stop bit ends here *)
  (t0, end_)

type ev = Break of int * int | Mab of int | Byte of int * int * bool

let decode s from =
  let a = bus s in
  let n = String.length a in
  let lvl i = i >= n || a.[i] = '1' in
  let run_from i v = let j = ref i in while !j < n && lvl !j = v do incr j done; !j - i in
  let rec go i acc =
    if i >= n then List.rev acc
    else if lvl i then go (i + 1) acc
    else
      let l = run_from i false in
      if l > 11 * bit then
        let m = run_from (i + l) true in
        go (i + l) (Mab m :: Break (i, l) :: acc)
      else
        let v = List.fold_left (fun v k -> if lvl (i + (bit / 2) + (bit * (k + 1))) then v lor (1 lsl k) else v) 0 (List.init 8 Fun.id) in
        let stop = lvl (i + (bit / 2) + (9 * bit)) && lvl (i + (bit / 2) + (10 * bit)) in
        go (i + (bit / 2) + (10 * bit)) (Byte (i, v, stop) :: acc)
  in
  go from []

let bytes_of evs = List.filter_map (function Byte (_, v, _) -> Some v | _ -> None) evs
let first_fall s from = let a = bus s in let rec f i = if i >= String.length a then -1 else if a.[i] = '0' then i else f (i + 1) in f from

(* the responder only: decode the bus after the request's end *)
let response s (_, end_) = decode s end_

let check_turnaround name s req =
  let f = first_fall s (snd req) in
  let d = f - snd req in
  Printf.printf "  %s: turnaround %d cycles (%.1f us)\n" name d (float d /. 60.);
  (* E1.20 Table 3-3: 176 us .. 2.0 ms *)
  check (name ^ ": turnaround in 176 us .. 2 ms") (d >= us 176 && d <= us 2000)

let encoded_uid uid = List.concat_map (fun b -> [ b lor 0xAA; b lor 0x55 ]) (be 6 uid)

let dub_bytes uid =
  let e = encoded_uid uid in
  let c = sum16 e in
  List.init 7 (fun _ -> 0xFE) @ [ 0xAA ] @ e @ [ (c lsr 8) lor 0xAA; (c lsr 8) lor 0x55; (c land 0xFF) lor 0xAA; (c land 0xFF) lor 0x55 ]

(* a controller's DUB decode (E1.20 §7.5): after the preamble and AA, 12 + 4 bytes *)
let dub_decode bs =
  let rec drop = function 0xFE :: r -> drop r | 0xAA :: r -> Some r | _ -> None in
  match drop bs with
  | Some r when List.length r >= 16 ->
      let e = List.filteri (fun i _ -> i < 12) r and c = List.filteri (fun i _ -> i >= 12 && i < 16) r in
      let uid = List.fold_left (fun a i -> (a lsl 8) lor (List.nth e (2 * i) land List.nth e ((2 * i) + 1))) 0 (List.init 6 Fun.id) in
      let ck = ((List.nth c 0 land List.nth c 1) lsl 8) lor (List.nth c 2 land List.nth c 3) in
      if ck = sum16 e then Some uid else None
  | _ -> None

let ev_names = [| "Bad_checksum"; "Not_rdm"; "Framing"; "Muted"; "Unmuted"; "Dub_answered"; "Answered"; "No_answer"; "Request" |]
let events c inst = List.map (fun e -> ev_names.(e)) (drain c inst "events")
let show_names = String.concat ", "
let r = "rdm_responder"

let check_packet name bs =
  let n = List.length bs in
  let body = List.filteri (fun i _ -> i < n - 2) bs in
  check (name ^ ": checksum") (n > 2 && sum16 body = (List.nth bs (n - 2) lsl 8) lor List.nth bs (n - 1))

let run () =
  print_endline "rdm_ext: responder UID 1234:56789ABC";
  let uid = 0x1234_56789ABC in
  let s = mk Rdm_ext.rdm_board 1 in
  let c = chip s.bn 0 in
  I.write c r "my_uid" (bits 48 uid);
  I.start c r "serve";
  for _ = 1 to 100 do step s done;
  (* 1. DISC_UNIQUE_BRANCH over the whole range *)
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0 @ be 6 0xFFFF_FFFFFFFF)) ~after:(us 3000) in
  let rsp = response s req in
  check "DUB answer: no BREAK" (List.for_all (function Break _ -> false | _ -> true) rsp);
  check_eq "DUB answer bytes (FE x7, AA, EUID, encoded checksum)" show_hexes (dub_bytes uid) (bytes_of rsp);
  check "DUB answer: stop bits" (List.for_all (function Byte (_, _, st) -> st | _ -> true) rsp);
  check_eq "controller decodes the UID" (function Some u -> show_hex u | None -> "collision") (Some uid) (dub_decode (bytes_of rsp));
  check_turnaround "DUB" s req;
  check_eq "events" show_names [ "Dub_answered" ] (events c r);
  (* 2. a range without it *)
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0x2000_00000000 @ be 6 0xFFFF_FFFFFFFF)) ~after:(us 3000) in
  check_eq "DUB out of range: silent" show_int 0 (List.length (response s req));
  (* 3. DISC_MUTE to its UID: an ACK with the control field *)
  let req = send s (request ~tn:9 ~dest:uid ~cc:0x10 ~pid:0x0002 []) ~after:(us 4000) in
  let rsp = response s req in
  (match rsp with
  | Break (_, l) :: Mab m :: _ ->
      Printf.printf "  mute ACK: BREAK %d us, MAB %d us\n" (l / 60) (m / 60);
      check "BREAK 176..352 us (Table 3-2)" (l >= us 176 && l <= us 352);
      check "MAB 12..88 us (Table 3-2)" (m >= us 12 && m <= us 88)
  | _ -> check "mute ACK starts with a BREAK" false);
  let bs = bytes_of rsp in
  check_eq "mute ACK packet" show_hexes
    (let b = [ 0xCC; 0x01; 26 ] @ be 6 ctrl_uid @ be 6 uid @ [ 9; 0; 0 ] @ be 2 0 @ [ 0x11 ] @ be 2 0x0002 @ [ 2; 0; 0 ] in b @ be 2 (sum16 b))
    bs;
  check_packet "mute ACK" bs;
  check_turnaround "mute ACK" s req;
  (* 4. muted: DUB gets nothing *)
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0 @ be 6 0xFFFF_FFFFFFFF)) ~after:(us 3000) in
  check_eq "muted: DUB silent" show_int 0 (List.length (response s req));
  (* 5. DISC_UN_MUTE broadcast: no answer, unmuted *)
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0003 []) ~after:(us 3000) in
  check_eq "broadcast un-mute: silent" show_int 0 (List.length (response s req));
  check_eq "events" show_names [ "Answered"; "Muted"; "Unmuted" ] (List.sort compare (events c r));
  (* 6. a bad checksum: ignored *)
  let p = request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0 @ be 6 0xFFFF_FFFFFFFF) in
  let p = List.mapi (fun i b -> if i = List.length p - 1 then b lxor 1 else b) p in
  let req = send s p ~after:(us 3000) in
  check_eq "bad checksum: silent" show_int 0 (List.length (response s req));
  check_eq "events" show_names [ "Bad_checksum" ] (events c r);
  (* 7. a DMX null START code packet *)
  let req = send s [ 0x00; 1; 2; 3 ] ~after:(us 1000) in
  check_eq "null START code: silent" show_int 0 (List.length (response s req));
  check_eq "events" show_names [ "Not_rdm" ] (events c r);
  (* 8. GET DEVICE_INFO (0060) with PD, answered by the host *)
  let p = request ~tn:0x33 ~dest:uid ~cc:0x20 ~pid:0x0060 [ 0xAB; 0xCD ] in
  s.ctrl <- wave p;
  s.c0 <- s.bn.now;
  let t0 = s.bn.now in
  let end_ = t0 + String.length s.ctrl in
  let answered = ref false in
  while s.bn.now < end_ + us 4000 do
    step s;
    if (not !answered) && I.level c r "requests" >= 2 then begin
      answered := true;
      let rq = drain c r "requests" and pd = drain c r "pd_bytes" in
      check_eq "request to the host: pid, cc @ pdl" show_hexes [ 0x0060; 0x2002 ] rq;
      check_eq "PD bytes to the host" show_hexes [ 0xAB; 0xCD ] pd;
      List.iter (fun b -> ignore (I.push c r "answer" (bits 8 b))) [ 0x00; 3; 0x01; 0x02; 0x03 ]
    end
  done;
  let rsp = response s (t0, end_) in
  let bs = bytes_of rsp in
  check_eq "GET answer" show_hexes
    (let b = [ 0xCC; 0x01; 27 ] @ be 6 ctrl_uid @ be 6 uid @ [ 0x33; 0; 0 ] @ be 2 0 @ [ 0x21 ] @ be 2 0x0060 @ [ 3; 1; 2; 3 ] in b @ be 2 (sum16 b))
    bs;
  check_packet "GET answer" bs;
  check_turnaround "GET answer" s (t0, end_);
  check_eq "events" show_names [ "Request"; "Answered" ] (events c r);
  (* the PD's checksum, on chip: a GET with a bad PD byte is dropped *)
  let p = request ~dest:uid ~cc:0x20 ~pid:0x0060 [ 0xAB; 0xCD ] in
  let p = List.mapi (fun i b -> if i = List.length p - 3 then b lxor 4 else b) p in
  let req = send s p ~after:(us 3000) in
  check_eq "GET with a bad PD byte: silent" show_int 0 (List.length (response s req));
  check_eq "events" show_names [ "Bad_checksum" ] (events c r);
  check_eq "nothing to the host" show_int 0 (List.length (drain c r "requests"));
  ignore (drain c r "pd_bytes");
  (* 9. collisions: two responders both in range *)
  print_endline "rdm: two responders, DUB collision then a split range";
  let u1 = 0x1234_00000010 and u2 = 0x1234_00000020 in
  let s = mk Rdm_ext.rdm_pair 2 in
  let c = chip s.bn 0 in
  I.write c (r ^ "#1") "my_uid" (bits 48 u1);
  I.write c (r ^ "#2") "my_uid" (bits 48 u2);
  I.start c (r ^ "#1") "serve";
  I.start c (r ^ "#2") "serve";
  for _ = 1 to 100 do step s done;
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0 @ be 6 0xFFFF_FFFFFFFF)) ~after:(us 3000) in
  let bs = bytes_of (response s req) in
  Printf.printf "  collided bytes: %s\n" (show_hexes bs);
  (* low wins: (a|AA) & (b|AA) = (a&b)|AA, so the overlap can decode
     with a good checksum to a phantom UID; E1.20's discovery then mutes
     the UID found and only trusts it if the mute is answered *)
  (match dub_decode bs with
  | None -> check "collision: bad checksum" true
  | Some u ->
      Printf.printf "  collision decodes to %s: a phantom\n" (show_hex u);
      check "collision: neither UID" (u <> u1 && u <> u2);
      let req = send s (request ~dest:u ~cc:0x10 ~pid:0x0002 []) ~after:(us 4000) in
      check_eq "mute to the phantom: silent" show_int 0 (List.length (response s req)));
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0 @ be 6 0x1234_00000018)) ~after:(us 3000) in
  Printf.printf "  lower half bytes: %s\n" (show_hexes (bytes_of (response s req)));
  Printf.printf "  events: %s / %s\n" (show_names (events c (r ^ "#1"))) (show_names (events c (r ^ "#2")));
  check_eq "lower half: u1 alone" (function Some u -> show_hex u | None -> "collision") (Some u1) (dub_decode (bytes_of (response s req)));
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0x1234_00000019 @ be 6 0xFFFF_FFFFFFFF)) ~after:(us 3000) in
  check_eq "upper half: u2 alone" (function Some u -> show_hex u | None -> "collision") (Some u2) (dub_decode (bytes_of (response s req)));
  (* discovery's next step: mute u1, then the whole range finds u2 alone *)
  let req = send s (request ~dest:u1 ~cc:0x10 ~pid:0x0002 []) ~after:(us 4000) in
  check_packet "u1's mute ACK" (bytes_of (response s req));
  let req = send s (request ~dest:0xFFFF_FFFFFFFF ~cc:0x10 ~pid:0x0001 (be 6 0 @ be 6 0xFFFF_FFFFFFFF)) ~after:(us 3000) in
  check_eq "u1 muted: whole range finds u2" (function Some u -> show_hex u | None -> "collision") (Some u2) (dub_decode (bytes_of (response s req)))

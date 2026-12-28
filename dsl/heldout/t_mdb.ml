(* MDB at 9600 baud: the VMC (chip 0) polls a peripheral at address 1
   (chip 1). Nets: VMC TX -> peripheral RX; peripheral TX (open drain,
   pulled up) -> VMC RX. The v1 scenarios (heldout-2-src/mdb_test.ml), and
   a RET: a glitch on the first answer's first data bit spoils its CHK, the
   VMC sends RET and the peripheral sends the kept bytes again. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio
let sum l = List.fold_left ( + ) 0 l land 0xFF
let full = Proto.Chip.[ times 2 full ]
let pv () = program ~engines:full "mdb_vmc" Proto.(Mdb.[ place mdb_vmc [ vtx => uo 0; vrx => ui 0 ] ])
let pp () = program ~engines:full "mdb_peripheral" Proto.(Mdb.[ place mdb_peripheral [ ptx => uio 1; prx => ui 1 ] ])

(* the 11-bit characters on a net: (byte, mode, stop), from the edges, at 6250 cycles a bit *)
let decode bn name =
  let e = edges bn name in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true e in
  let rec chars t acc =
    match List.find_opt (fun (c, l) -> c > t && not l) e with
    | None -> List.rev acc
    | Some (s, _) ->
        let bit k = if level_at (s + (6250 * k) + 3125) then 1 else 0 in
        let b = List.fold_left (fun a k -> a lor (bit (k + 1) lsl k)) 0 (List.init 8 Fun.id) in
        chars (s + (6250 * 10) + 3125) ((b, bit 9, bit 10) :: acc)
  in
  chars (-1) []

let show_chars l = String.concat " " (List.map (fun (b, m, s) -> Printf.sprintf "%02x%s%s" b (if m = 1 then "*" else "") (if s = 1 then "" else "!stop")) l)

(* [glitch]: pull the peripheral's line low through the first data bit of
   its first answer character *)
let run_case ?(glitch = false) name ~cmd ~resp ~addr =
  Printf.printf "mdb: %s\n" name;
  let bn = bench [ pv (); pp () ] [ ("vmc", [ (0, uo 0); (1, ui 1) ]); ("per", [ (1, uio 1); (0, ui 0) ]) ] in
  let cv = chip bn 0 and cp = chip bn 1 in
  I.write cp "mdb_peripheral" "my_addr" (bits 5 addr);
  I.write cv "mdb_vmc" "v_len" (bits 8 (List.length cmd));
  List.iter (fun b -> ignore (I.push cv "mdb_vmc" "v_cmd" (bits 8 b))) cmd;
  (if glitch then
     let first = ref None and i = net bn "per" in
     drive bn "per" (fun now ->
         (match !first, bn.last.(i) with None, Some false -> first := Some now | _ -> ());
         match !first with
         | Some s when now >= s + 6250 + 500 && now < s + 12500 - 500 -> Some { I.value = false; enable = true }
         | _ -> None));
  I.start cp "mdb_peripheral" "serve";
  run bn 10_000;
  I.start cv "mdb_vmc" "command";
  (* the host answers once it sees the command *)
  let answered = ref false in
  (try
     run_until ~limit:4_000_000 bn (fun () ->
         (match resp with
         | Some r when (not !answered) && I.level cp "mdb_peripheral" "p_status" > 0 ->
             answered := true;
             ignore (I.push cp "mdb_peripheral" "p_resp_len" (bits 8 (List.length r)));
             List.iter (fun b -> ignore (I.push cp "mdb_peripheral" "p_resp" (bits 9 b))) r
         | _ -> ());
         I.status cv "mdb_vmc" <> I.Busy)
   with Failure m -> print_endline ("  " ^ m));
  run bn 200_000;
  let st = drain cp "mdb_peripheral" "p_status" and pc = drain cp "mdb_peripheral" "p_cmd" in
  Printf.printf "  vmc %s; on the VMC line: %s\n  on the peripheral line: %s\n  peripheral cmd %s status %s\n" (show_status (I.status cv "mdb_vmc"))
    (show_chars (decode bn "vmc")) (show_chars (decode bn "per")) (show_hexes pc) (show_hexes st);
  (bn, cv, cp, st, pc)

(* POLL (0x0B) with a 2-byte answer, then the VMC's ACK *)
let poll () =
  let cmd = [ 0x0B ] and resp = [ 0x01; 0x02 ] in
  let bn, cv, cp, st, pc = run_case "POLL, data response" ~cmd ~resp:(Some resp) ~addr:1 in
  check_eq "VMC line" show_chars [ (0x0B, 1, 1); (0x0B, 0, 1); (0x00, 0, 1) ] (decode bn "vmc");
  check_eq "peripheral line" show_chars [ (0x01, 0, 1); (0x02, 0, 1); (0x03, 1, 1) ] (decode bn "per");
  check_eq "vmc done" show_status I.Done (I.status cv "mdb_vmc");
  check_eq "vmc got" show_hexes resp (drain cv "mdb_vmc" "v_resp");
  check_eq "vmc count" show_int 2 (int (I.read cv "mdb_vmc" "v_count"));
  check_eq "peripheral saw" show_hexes (cmd @ [ sum cmd ]) pc;
  check_eq "statuses (Cmd_ok n=2, Vmc_ack)" show_hexes [ 0x0002; 0x4000 ] st;
  check_eq "answer bytes committed" show_int 0 (I.level cp "mdb_peripheral" "p_resp");
  (* response time: the CHK's stop bit end to the answer's first start bit *)
  let chk_end = (match List.filter (fun (_, l) -> not l) (edges bn "vmc") with _ :: (s, _) :: _ -> s | _ -> 0) + (11 * 6250) in
  match edges bn "per" with
  | (f, _) :: _ ->
      let us = (f - chk_end) / 60 in
      Printf.printf "  peripheral answered %d us after the CHK's stop bit\n" us;
      check "t_response <= 5 ms" (us <= 5000)
  | [] -> check "an answer" false

(* VEND-like command with data, nothing prepared: ACK *)
let ack () =
  let cmd = [ 0x0D; 0x05; 0x10 ] in
  let bn, cv, _, st, _ = run_case "command with data, peripheral ACKs" ~cmd ~resp:None ~addr:1 in
  check_eq "peripheral line" show_chars [ (0x00, 1, 1) ] (decode bn "per");
  check_eq "vmc done, single ACK" show_hex 0 (int (I.read cv "mdb_vmc" "v_single"));
  check_eq "statuses (Cmd_ok, Acked)" show_hexes [ 0x0004; 0x2004 ] st;
  check_eq "vmc done" show_status I.Done (I.status cv "mdb_vmc")

(* another address: silence, VMC times out *)
let silent () =
  let bn, cv, _, _, _ = run_case "other address: no response" ~cmd:[ 0x33 ] ~resp:None ~addr:1 in
  check_eq "silent" show_int 0 (List.length (decode bn "per"));
  check_eq "vmc failed No_response" show_status (I.Failed 0) (I.status cv "mdb_vmc")

(* a spoiled answer: RET, the same bytes again from the kept FIFO *)
let ret () =
  let cmd = [ 0x0B ] and resp = [ 0x01; 0x02 ] in
  let bn, cv, cp, st, _ = run_case ~glitch:true "POLL, the first answer spoiled: RET" ~cmd ~resp:(Some resp) ~addr:1 in
  check_eq "VMC line (RET, then ACK)" show_chars [ (0x0B, 1, 1); (0x0B, 0, 1); (0xAA, 0, 1); (0x00, 0, 1) ] (decode bn "vmc");
  check_eq "peripheral line (spoiled, then again)" show_chars [ (0x00, 0, 1); (0x02, 0, 1); (0x03, 1, 1); (0x01, 0, 1); (0x02, 0, 1); (0x03, 1, 1) ] (decode bn "per");
  check_eq "vmc done" show_status I.Done (I.status cv "mdb_vmc");
  check_eq "vmc got the good copy only" show_hexes resp (drain cv "mdb_vmc" "v_resp");
  check_eq "statuses (Cmd_ok n=2, Vmc_ret, Vmc_ack)" show_hexes [ 0x0002; 0x5000; 0x4000 ] st;
  check_eq "answer bytes committed" show_int 0 (I.level cp "mdb_peripheral" "p_resp")

let tests = [ ("mdb_poll", poll); ("mdb_ack", ack); ("mdb_silent", silent); ("mdb_ret", ret) ]

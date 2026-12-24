(* MDB at 9600 baud: the VMC polls a coin changer (address 0x08). Nets:
   VMC TX -> peripheral RX; peripheral TX (open drain, pulled up) -> VMC RX. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio
let sum l = List.fold_left ( + ) 0 l land 0xFF

(* the 11-bit characters on a net: (byte, mode), from the edges, at 6250 cycles a bit *)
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

let run_case name ~cmd ~resp ~addr =
  Printf.printf "mdb: %s\n" name;
  let bn = bench [ Proto.ir Mdb.mdb_board ] [ ("vmc", [ (0, uo 0); (0, ui 1) ]); ("per", [ (0, uio 1); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  I.write c "mdb_peripheral" "my_addr" (bits 5 addr);
  I.write c "mdb_vmc" "v_len" (bits 8 (List.length cmd));
  List.iter (fun b -> ignore (I.push c "mdb_vmc" "v_cmd" (bits 8 b))) cmd;
  I.start c "mdb_peripheral" "serve";
  run bn 10_000;
  I.start c "mdb_vmc" "command";
  (* the host answers once it sees the command *)
  (try
     run_until ~limit:3_000_000 bn (fun () ->
         (match resp with
         | Some r when I.level c "mdb_peripheral" "p_status" > 0 && I.level c "mdb_peripheral" "p_resp_len" = 0 && I.level c "mdb_peripheral" "p_resp" = 0 ->
             ignore (I.push c "mdb_peripheral" "p_resp_len" (bits 8 (List.length r)));
             List.iter (fun b -> ignore (I.push c "mdb_peripheral" "p_resp" (bits 8 b))) r
         | _ -> ());
         I.status c "mdb_vmc" <> I.Busy)
   with Failure m -> print_endline ("  " ^ m));
  run bn 200_000;
  let st = drain c "mdb_peripheral" "p_status" and pc = drain c "mdb_peripheral" "p_cmd" in
  Printf.printf "  vmc %s; on the VMC line: %s\n  on the peripheral line: %s\n  peripheral cmd %s status %s\n" (show_status (I.status c "mdb_vmc"))
    (show_chars (decode bn "vmc")) (show_chars (decode bn "per")) (show_hexes pc) (show_hexes st);
  (bn, c, st, pc)

let () =
  (* POLL (0x0B) with a 2-byte answer, then the VMC's ACK *)
  let cmd = [ 0x0B ] and resp = [ 0x01; 0x02 ] in
  let bn, c, st, pc = run_case "POLL, data response" ~cmd ~resp:(Some resp) ~addr:1 in
  check_eq "VMC line" show_chars [ (0x0B, 1, 1); (0x0B, 0, 1); (0x00, 0, 1) ] (decode bn "vmc");
  check_eq "peripheral line" show_chars [ (0x01, 0, 1); (0x02, 0, 1); (0x03, 1, 1) ] (decode bn "per");
  check_eq "vmc done" show_status I.Done (I.status c "mdb_vmc");
  check_eq "vmc got" show_hexes resp (drain c "mdb_vmc" "v_resp");
  check_eq "peripheral saw" show_hexes (cmd @ [ sum cmd ]) pc;
  check_eq "statuses (Cmd_ok n=2, Vmc_ack)" show_hexes [ 0x0002; 0x4000 ] st;
  (* response time: CHK's stop bit to the first answer start *)
  let ev = edges bn "vmc" and ep = edges bn "per" in
  (match (List.rev ev, ep) with
  | _, (f, _) :: _ -> Printf.printf "  peripheral answered %d us after the VMC's first start bit\n" (f / 60)
  | _ -> ());
  ignore ev;
  (* VEND-like command with data, nothing prepared: ACK *)
  let cmd = [ 0x0D; 0x05; 0x10 ] in
  let bn, c, st, _ = run_case "command with data, peripheral ACKs" ~cmd ~resp:None ~addr:1 in
  check_eq "peripheral line" show_chars [ (0x00, 1, 1) ] (decode bn "per");
  check_eq "vmc done, single ACK" show_hex 0 (int (I.read c "mdb_vmc" "v_single"));
  check_eq "statuses (Cmd_ok, Acked)" show_hexes [ 0x0004; 0x2004 ] st;
  check_eq "vmc done" show_status I.Done (I.status c "mdb_vmc");
  (* another address: silence, VMC times out *)
  let bn, c, st, _ = run_case "other address: no response" ~cmd:[ 0x33 ] ~resp:None ~addr:1 in
  check_eq "silent" show_int 0 (List.length (decode bn "per"));
  check_eq "vmc failed No_response" show_status (I.Failed 0) (I.status c "mdb_vmc");
  exit (if !failures = 0 then 0 else 1)

(* PROFIBUS DP at 12 Mbaud: test master -> slave (SRD with data), slave's
   response back. Two nets: master D -> slave R, slave D -> master R. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui
let par b = let rec go b = if b = 0 then 0 else (b land 1) lxor go (b lsr 1) in go b
let raw b = 0x400 lor (par b lsl 9) lor (b lsl 1)
let sum l = List.fold_left ( + ) 0 l land 0xFF

let run_case name ~da ~data ~resp ~bad_sum =
  Printf.printf "profibus: %s\n" name;
  let bn = bench [ Proto.ir Profibus.profibus_board ] [ ("m2s", [ (0, uo 2); (0, ui 0) ]); ("s2m", [ (0, uo 0); (0, ui 1) ]) ] in
  let c = chip bn 0 in
  I.write c "dp_slave" "address" (bits 7 5);
  I.write c "dp_slave" "tsdr" (bits 16 60);
  (match resp with
  | Some r ->
      ignore (I.push c "dp_slave" "resp_head" (bits 16 ((List.length r lsl 8) lor sum r)));
      List.iter (fun b -> ignore (I.push c "dp_slave" "resp_data" (bits 8 b))) r
  | None -> ());
  I.write c "dp_master" "m_da" (bits 8 da);
  I.write c "dp_master" "m_fc" (bits 8 0x7D);
  I.write c "dp_master" "m_len" (bits 8 (List.length data));
  I.write c "dp_master" "m_sum" (bits 8 (sum data + if bad_sum then 1 else 0));
  List.iter (fun b -> ignore (I.push c "dp_master" "m_out" (bits 8 b))) data;
  I.start c "dp_slave" "serve";
  run bn 300;
  I.start c "dp_master" "srd";
  (try run_until ~limit:20_000 bn (fun () -> I.status c "dp_master" <> I.Busy) with Failure m -> print_endline ("  " ^ m));
  run bn 300;
  let ev = drain c "dp_slave" "events" and rx = drain c "dp_slave" "rx_data" in
  Printf.printf "  master %s; slave events %s; slave rx_data %s\n" (show_status (I.status c "dp_master")) (show_hexes ev) (show_hexes rx);
  (ev, rx, c, bn)

let () =
  (* 1: data exchange with a prepared response: SD2 both ways *)
  let data = [ 0x11; 0x22; 0x33 ] and resp = [ 0x33; 0x44 ] in
  let ev, rx, c, bn = run_case "SRD with data, SD2 response" ~da:5 ~data ~resp:(Some resp) ~bad_sum:false in
  check_eq "slave event Ok_sd2" show_hexes [ (1 lsl 20) lor (2 lsl 16) lor (0x7D lsl 8) lor 2 ] ev;
  check_eq "data units (raw chars)" show_hexes (List.map raw data) rx;
  check_eq "response SD" show_hex 0x68 (int (I.read c "dp_master" "m_first"));
  let m = drain c "dp_master" "m_in" in
  let fcs = sum ([ 2; 5; 0x08 ] @ resp) in
  check_eq "response chars" show_hexes (List.map raw ([ 5; 0x68; 2; 5; 0x08 ] @ resp @ [ fcs; 0x16 ])) m;
  (* bit times on the wire: every edge 5 cycles apart (multiples) *)
  let e = edges bn "s2m" in
  check "slave tx edges on a 5-cycle grid" (match e with [] -> false | (c0, _) :: _ -> List.for_all (fun (c1, _) -> (c1 - c0) mod 5 = 0) e);
  let e2 = edges bn "m2s" in
  (match (List.rev e2, e) with
  | (last_m, _) :: _, (first_s, _) :: _ -> Printf.printf "  turnaround: request's last edge %d, response's first %d (%d cycles)\n" last_m first_s (first_s - last_m)
  | _ -> ());
  (* 2: no response prepared: SC *)
  let ev, _, c, _ = run_case "SRD, no response ready: SC" ~da:5 ~data ~resp:None ~bad_sum:false in
  check_eq "slave event Ok_sd2" show_int 1 (List.length ev);
  check_eq "response SC" show_hex 0xE5 (int (I.read c "dp_master" "m_first"));
  (* 3: another station: no response *)
  let ev, rx, c, _ = run_case "SRD to station 6: silence" ~da:6 ~data ~resp:(Some resp) ~bad_sum:false in
  check_eq "no event" show_int 0 (List.length ev);
  check "master still waiting" (I.status c "dp_master" = I.Busy);
  (* 4: a bad FCS over the data units: the slave cannot see it (GAP) *)
  let ev, _, c, _ = run_case "SRD with a wrong FCS (documents the sum gap)" ~da:5 ~data ~resp:(Some resp) ~bad_sum:true in
  Printf.printf "  slave answered anyway: %b (the standard says discard)\n" (I.status c "dp_master" = I.Done);
  exit (if !failures = 0 then 0 else 1)

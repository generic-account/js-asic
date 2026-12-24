(* IO-Link: the master against the device model on one C/Q wire (wired AND
   of the two TxDs, both idle high). WURQ, the rate search (COM3 first),
   then 3 cyclic TYPE_2 M-sequences, 2 PDout octets, 2 PDin octets. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo

let compress c =
  let b i = (c lsr i) land 1 in
  ((b 7 lxor b 5 lxor b 3 lxor b 1) lsl 5)
  lor ((b 6 lxor b 4 lxor b 2 lxor b 0) lsl 4)
  lor ((b 7 lxor b 6) lsl 3)
  lor ((b 5 lxor b 4) lsl 2)
  lor ((b 3 lxor b 2) lsl 1)
  lor (b 1 lxor b 0)

let () =
  print_endline "iolink: master <-> device on one wire";
  let bn = bench [ Proto.ir Iolink.iolink_loop ] [ ("cq", [ (0, uo 0); (0, uo 2); (0, ui 0); (0, ui 1) ]); ("en", [ (0, uo 1) ]); ("den", [ (0, uo 3) ]) ] in
  let c = chip bn 0 in
  let m = "iolink_master" and d = "iolink_device" in
  I.write c m "t_reply" (bits 24 (60 * 260));
  I.write c m "m_n" (bits 4 2);
  I.write c m "d_n" (bits 4 2);
  I.write c m "mtype" (bits 2 2);
  I.write c m "cycle_time" (bits 24 60_000);
  I.write c d "dev_bitc" (bits 16 260);
  I.write c d "dev_m_n" (bits 4 2);
  I.write c d "dev_d_n" (bits 4 2);
  I.write c d "min_cycle_time" (bits 8 0x1C);
  I.start c m "establish";
  run bn 6000 (* the device starts after the WURQ *);
  I.start c d "device";
  run_until ~limit:200_000 bn (fun () -> I.status c m <> I.Busy);
  Printf.printf "  establish: %s at cycle %d\n" (show_status (I.status c m)) bn.now;
  check_eq "rate (3 = COM3)" show_int 3 (int (I.read c m "rate"));
  check_eq "MinCycleTime" show_hex 0x1C (int (I.read c m "min_cycle"));
  let cycles = 3 in
  for k = 0 to cycles - 1 do
    List.iter (fun v -> ignore (I.push c m "msg" (bits 8 v))) [ 0x00; 0x10 + k; 0x20 + k ];
    List.iter (fun v -> ignore (I.push c d "pd_in" (bits 8 v))) [ 0x30 + k; 0x40 + k ]
  done;
  let t0 = bn.now in
  I.start c m "cyclic";
  run bn (cycles * 60_000 + 30_000);
  Printf.printf "  cyclic: %s after %d cycles\n" (show_status (I.status c m)) (bn.now - t0);
  let got = drain c d "got" and rep = drain c m "reply" in
  print_endline ("  device got " ^ show_hexes got ^ "\n  master reply " ^ show_hexes rep);
  let want_got = List.concat (List.init cycles (fun k -> [ 0x00; 0x10 + k; 0x20 + k ])) in
  let want_rep = List.concat (List.init cycles (fun k -> [ 0x30 + k; 0x40 + k; compress (0x52 lxor (0x30 + k) lxor (0x40 + k)) ])) in
  check_eq "device got" show_hexes want_got got;
  check_eq "master reply" show_hexes want_rep rep;
  (* cycle period: the master's first falling edge of each M-sequence *)
  let e = List.filter (fun (cy, v) -> cy >= t0 && not v) (edges bn "en") in
  let en_up = List.filter (fun (cy, v) -> cy >= t0 && v) (edges bn "en") in
  ignore e;
  let rec diffs = function a :: (b :: _ as r) -> (b - a) :: diffs r | _ -> [] in
  print_endline ("  EN rises (cycle starts) every " ^ show_ints (diffs (List.map fst en_up)));
  (* the bit time on the wire: the first M-sequence's shortest low *)
  let cq = edges_from bn "cq" t0 in
  let rec lows = function (a, false) :: (b, true) :: r -> (b - a) :: lows r | _ :: r -> lows r | [] -> [] in
  print_endline ("  shortest low on C/Q " ^ show_int (List.fold_left min max_int (lows cq)));
  exit (if !failures = 0 then 0 else 1)

(* CAN (dsl/examples/can.ml) and CAN FD (dsl/fanout/can_fd.ml): two nodes
   on one bus, each with random frames, both started together (so their
   first frames arbitrate). The Python side decodes the bus with sigrok's
   can decoder and compares with the hosts' frames and what each node
   delivered. *)
open Protodsl
open Harness
module I = Interp
module B = Hardcaml.Bits

let ( => ) = Proto.( => )

(* a random frame identity, distinct from those in [used] *)
let rec fresh st used ~rtr_ok =
  let ext = Random.State.int st 3 = 0 in
  (* ISO 11898-1: the 7 most significant ID bits not all recessive *)
  let id = if ext then Random.State.int st (0x7F0 lsl 18) else Random.State.int st 0x7F0 in
  let rtr = rtr_ok && Random.State.int st 6 = 0 in
  if List.mem (ext, id, rtr) used then fresh st used ~rtr_ok else (ext, id, rtr)

let can_classic st =
  let p n = Proto.ir (Proto.Declare.program n (Proto.chip [ Proto.place Can.can_node Can.[ can_tx => Proto.uo 1; can_rx => Proto.ui 0 ] ])) in
  let bn = bench [ p "can_a"; p "can_b" ] [ ("bus", [ (0, Proto.uo 1); (0, Proto.ui 0); (1, Proto.uo 1); (1, Proto.ui 0) ]) ] in
  let used = ref [] in
  let total = ref 0 in
  for c = 0 to 1 do
    for _ = 1 to Scen.int_in st (if c = 0 then 1 else 0) 3 do
      let ext, id, rtr = fresh st !used ~rtr_ok:true in
      used := (ext, id, rtr) :: !used;
      (* remote frames: DLC 0 mostly (sigrok reads DLC x 8 data bits after any DLC) *)
      let dlc = if rtr && Random.State.int st 4 > 0 then 0 else Random.State.int st 9 in
      let data = Scen.bytes st (if rtr then 0 else dlc) in
      let d64 = List.fold_left (fun (a, k) b -> (Int64.logor a (Int64.shift_left (Int64.of_int b) (56 - (8 * k))), k + 1)) (0L, 0) data |> fst in
      let w =
        B.concat_msb
          [ bits 1 (Bool.to_int ext); bits 11 (if ext then id lsr 18 else id); bits 18 (if ext then id land 0x3FFFF else 0);
            bits 1 (Bool.to_int rtr); bits 4 dlc; B.of_int64 ~width:64 d64 ]
      in
      ignore (I.push (chip bn c) "can_node" "tx_queue" w);
      incr total
    done
  done;
  Tap.notef "frames" "%d" !total;
  I.start (chip bn 0) "can_node" "node";
  I.start (chip bn 1) "can_node" "node";
  (* per frame at most ~160 bits of 120 cycles, plus idle and intermission *)
  let delivered () = I.level (chip bn 0) "can_node" "rx_frames" + I.level (chip bn 1) "can_node" "rx_frames" in
  (try run_until ~limit:(4000 + (!total * 25_000)) bn (fun () -> delivered () >= !total) with Failure _ -> ());
  run bn 3000;
  for c = 0 to 1 do
    ignore (drain (chip bn c) "can_node" "rx_frames")
  done

let dlc_len = [| 0; 1; 2; 3; 4; 5; 6; 7; 8; 12; 16; 20; 24; 32; 48; 64 |]

let can_fd st =
  let p = Proto.ir Can_fd.can_fd_board in
  let bn = bench [ p; p ] [ ("bus", [ (0, Proto.uo 0); (0, Proto.ui 0); (1, Proto.uo 0); (1, Proto.ui 0) ]) ] in
  let used = ref [] and total = ref 0 and bits_total = ref 0 in
  for c = 0 to 1 do
    for _ = 1 to Scen.int_in st (if c = 0 then 1 else 0) 2 do
      let ext, id, _ = fresh st !used ~rtr_ok:false in
      used := (ext, id, false) :: !used;
      let dlc = if Random.State.int st 3 = 0 then Random.State.int st 16 else Random.State.int st 9 in
      let data = Scen.bytes st dlc_len.(dlc) in
      List.iter (fun x -> ignore (I.push (chip bn c) "can_fd_node" "tx_data" (bits 8 x))) data;
      let head =
        B.concat_msb
          [ bits 1 (Bool.to_int ext); bits 11 (if ext then id lsr 18 else id); bits 18 (if ext then id land 0x3FFFF else 0);
            bits 1 0; bits 1 0; bits 4 dlc ]
      in
      ignore (I.push (chip bn c) "can_fd_node" "tx_heads" head);
      bits_total := !bits_total + 100 + (dlc_len.(dlc) * 10);
      incr total
    done
  done;
  Tap.notef "frames" "%d" !total;
  I.start (chip bn 0) "can_fd_node" "node";
  I.start (chip bn 1) "can_fd_node" "node";
  let delivered () = I.level (chip bn 0) "can_fd_node" "rx_heads" + I.level (chip bn 1) "can_fd_node" "rx_heads" in
  (try run_until ~limit:(10_000 + (!bits_total * 480)) bn (fun () -> delivered () >= !total) with Failure _ -> ());
  run bn 8000;
  for c = 0 to 1 do
    ignore (drain (chip bn c) "can_fd_node" "rx_heads");
    ignore (drain (chip bn c) "can_fd_node" "rx_data")
  done

let () =
  Scen.register "can_classic" can_classic;
  Scen.register "can_fd" can_fd

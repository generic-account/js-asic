(* LIN (dsl/fanout/lin.ml): a commander and a responder chip on one bus, as
   in the board test, with a random schedule: random IDs (diagnostic 0x3C /
   0x3D included), 1..8 data bytes, classic or enhanced checksums, frames
   published by the commander, by the responder, or by no one; the
   responder's nominal bit time off by up to +-10 % (it measures the sync
   byte). The Python side decodes the bus with sigrok's lin decoder (over
   uart) and works out the expected frames from the host's operations. *)
open Harness
module I = Interp
module B = Hardcaml.Bits

let n = "lin_node"

let word64 l = B.of_int64 ~width:64 (List.fold_left (fun (a, k) b -> (Int64.logor a (Int64.shift_left (Int64.of_int b) (8 * k)), k + 1)) (0L, 0) l |> fst)

let lin st =
  let p = solo "lin.lin_node" in
  let bn = bench [ p; p ] [ ("lin", [ (0, uo 0); (0, ui 0); (1, uo 0); (1, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  (* the core node refuses bit_cycles outside 2600..5700 (Bad_param: the
     range its schedule check is given, lin.ml): the responder's +-10 %
     kept inside *)
  let bit = Scen.int_in st 3000 5150 in
  let rbit = int_of_float (float bit *. Scen.float_in st 0.9 1.1) in
  Tap.notef "bit_cycles" "%d" bit;
  (* distinct IDs: 0 = responder publishes, 1..3 = responder subscribes, 4 = nobody's *)
  let rec ids acc = if List.length acc = 6 then acc else
      let i = if Random.State.int st 8 = 0 then Scen.pick st [ 0x3C; 0x3D ] else Random.State.int st 0x3C in
      ids (if List.mem i acc then acc else i :: acc) in
  let ids = Array.of_list (ids []) in
  let len = Array.map (fun _ -> Scen.int_in st 1 8) ids in
  let classic = Array.map (fun _ -> Random.State.int st 3 = 0) ids in
  let entry i = (1 lsl 10) lor ((Bool.to_int classic.(i)) lsl 9) lor ((len.(i) - 1) lsl 6) lor ids.(i) in
  let frames = List.fold_left (fun (a, k) i -> (Int64.logor a (Int64.shift_left (Int64.of_int (entry i)) (11 * k)), k + 1)) (0L, 0) [ 0; 1; 2; 3 ] |> fst in
  I.write cb n "bit_cycles" (bits 16 rbit);
  I.write cb n "frames" (B.of_int64 ~width:44 frames);
  I.write cb n "event" (bits 1 0);
  ignore (I.push cb n "tx_data" (word64 (Scen.bytes st 8)));
  I.write ca n "bit_cycles" (bits 16 bit);
  (* slots: 0 the commander reads; 1..3 and 5 the commander publishes (5: nobody
     subscribes); 4 nobody answers *)
  let slots = List.init (Scen.int_in st 2 5) (fun _ -> Scen.pick st [ 0; 0; 1; 2; 3; 4; 5 ]) in
  let total = ref 0 in
  List.iter
    (fun i ->
      let pub = i <> 0 && i <> 4 in
      let units = ((34 + (14 * (len.(i) + 1))) * bit / 64) + 60 in
      total := !total + (units * 64);
      ignore
        (I.push ca n "schedule"
           (bits 32 ((units lsl 16) lor ((Bool.to_int classic.(i)) lsl 10) lor ((Bool.to_int pub) lsl 9) lor ((len.(i) - 1) lsl 6) lor ids.(i))));
      if pub then ignore (I.push ca n "tx_data" (word64 (Scen.bytes st 8))))
    slots;
  I.start ca n "run_schedule";
  I.start cb n "serve";
  run bn (!total + (40 * bit));
  List.iter (fun c -> ignore (drain c n "status"); ignore (drain c n "rx_bytes")) [ ca; cb ]

let () = Scen.register "lin" lin

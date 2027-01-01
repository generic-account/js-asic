(* DMX512 (dsl/fanout/dmx512.ml): the transmitter looped to the receiver,
   as the board test, with 1..3 random packets (START code 0 mostly,
   sometimes another; 0..40 slots), random BREAK and MAB extensions and a
   random footprint. The Python side decodes the line with sigrok's
   dmx512 decoder. *)
open Harness
module I = Interp

let dmx st =
  let b = board "dmx512" [ "dmx512.transmitter"; "dmx512.receiver" ] in
  let bn = bench [ b ] [ ("dmx", [ (0, at b "transmitter" "dmx_tx"); (0, at b "receiver" "dmx_rx") ]); ("de", [ (0, at b "transmitter" "dmx_de") ]) ] in
  let c = chip bn 0 in
  let bx = Scen.int_in st 0 3000 and mx = Scen.int_in st 0 600 in
  I.write c "transmitter" "break_extra" (bits 16 bx);
  I.write c "transmitter" "mab_extra" (bits 16 mx);
  let first = Scen.int_in st 1 20 and fp = Scen.int_in st 1 10 in
  I.write c "receiver" "first_slot" (bits 16 first);
  I.write c "receiver" "footprint" (bits 16 fp);
  I.write c "receiver" "start_code" (bits 8 0);
  let packets = Scen.int_in st 1 3 in
  let total = ref 0 in
  for _ = 1 to packets do
    let n = Scen.int_in st 0 40 in
    let code = if Random.State.int st 4 = 0 then Scen.int_in st 1 255 else 0 in
    ignore (I.push c "transmitter" "tx_lengths" (bits 16 n));
    (* the slots as the FIFO has room (32 words: the host driver's flow) *)
    flow bn c "transmitter" "tx_slots" (List.map (bits 8) (code :: Scen.bytes st n));
    total := !total + n
  done;
  Tap.notef "first_slot" "%d" first;
  Tap.notef "footprint" "%d" fp;
  I.start c "transmitter" "transmit";
  I.start c "receiver" "receive_packets";
  (* each packet: >= 1204 us BREAK to BREAK, 44 us a slot *)
  run bn ((packets * (75_000 + bx + mx)) + (!total * 2700) + 200_000);
  ignore (drain c "receiver" "rx_slots");
  ignore (drain c "receiver" "rx_status")

let () = Scen.register "dmx512" dmx

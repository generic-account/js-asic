(* 10BASE-T (dsl/examples/eth10.ml, the ethernet board) on t_examples.ml's
   two-chip bench: A sends 1..2 random frames (random unicast addresses
   and EtherType, 60..300 bytes; 1 in 8 cases one 1514-byte frame) to B, whose
   host drains rx_bytes as they come (a 16-word FIFO). The Python side
   Manchester-decodes A's td and parses the frames with scapy and zlib's
   CRC-32. *)
open Protodsl
open Harness
module I = Interp
module E = T_examples

let eth st =
  let bn = E.eth_bench () in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "eth_tx" "seed" (bits 16 (Scen.int_in st 1 0xFFFF));
  I.write cb "eth_tx" "seed" (bits 16 (Scen.int_in st 1 0xFFFF));
  let mac () = (Random.State.int st 128 * 2) :: Scen.bytes st 5 in
  (* tx_bytes holds 1514 bytes: a longest frame goes alone (both queued
     up front, a second one would not fit) *)
  let long = Random.State.int st 8 = 0 in
  let frames = if long then 1 else Scen.int_in st 1 2 in
  for _ = 1 to frames do
    let n = if long then 1514 else Scen.int_in st 60 300 in
    let ty = Scen.pick st [ [ 0x08; 0x00 ]; [ 0x88; 0xB5 ]; [ 0x86; 0xDD ]; Scen.bytes st 2 ] in
    E.queue_frame ca (mac () @ mac () @ ty @ Scen.bytes st (n - 14))
  done;
  List.iter (fun c -> I.start c "eth_tx" "transmit"; I.start c "eth_rx" "receive_frames") [ ca; cb ];
  let statuses = ref 0 in
  run_until ~limit:400_000 bn (fun () ->
      ignore (drain cb "eth_rx" "rx_bytes");
      statuses := !statuses + List.length (drain cb "eth_rx" "rx_status");
      !statuses >= frames);
  run bn 1000;
  ignore (drain cb "eth_rx" "rx_bytes");
  ignore (drain cb "eth_rx" "rx_status");
  Tap.notef "rx_overflow" "%b" (fst (I.fifo_flags cb "eth_rx" "rx_bytes"))

let () = Scen.register "ethernet" eth

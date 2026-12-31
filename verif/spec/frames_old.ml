(* The old DSL's programs against the frame monitors (Frame_kit over
   Irsem: goes with the old DSL; Core_frames runs the core's). *)
open Frame_kit
open Frames
module S = Jsverif.Smt
module R = Jsverif.Report

let () = boards := All_boards.all @ Verif_boards.all


let subjects : (string * subject) list =
  [ ("uart_tx", subject ~board:"uart" ~inst:"transmitter" ~tx:"send_bytes" ~bound:(Printf.sprintf "%d characters" depth) ~fuel:(200 * depth) ~cuts:false ~stop_after:depth ());
    ("uart_rx", subject ~board:"uart" ~inst:"receiver" ~tx:"receive_bytes" ~bound:(Printf.sprintf "%d characters" depth) ~fuel:(200 * depth) ~cuts:false ~stop_after:depth ());
    ( "spi_target",
      subject ~board:"spi_pair" ~inst:"spi_target#1" ~tx:"serve" ~bound:(Printf.sprintf "%d bytes, CS anywhere" (depth + 1)) ~fuel:(300 * depth) ~cuts:true ~stop_after:depth () );
    ("spi_ctrl", subject ~board:"spi_ctrl" ~inst:"spi_controller" ~tx:"exchange" ~bound:("1 byte (the transaction)") ~fuel:(400) ~cuts:false ~stop_after:99 ());
    ("i2c_ctrl", subject ~board:"i2c_pair" ~inst:"i2c_node#1" ~tx:"read_register" ~bound:("the transaction; target role to its first state") ~fuel:(2000) ~cuts:false ~prune:true ~stop_after:0 ());
    ("i2c_target", subject ~board:"i2c_pair" ~inst:"i2c_node#1" ~tx:"target" ~bound:(Printf.sprintf "%d host words; START / STOP at any timed point" depth) ~fuel:600 ~cuts:true ~prune:true ~stop_after:depth ~stop_states:[ 0 ] ());
    ( "can_rx",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one base data frame (ID 07F, DLC 1, 00) on the bus; each one bit flip or none (%d runs)" (1 + Can.wlen Can.base)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.rx_env ~bus:(Can.rx_bus Can.base) ~variants:(1 + Can.wlen Can.base) () );
    ( "can_rx_ext",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one extended remote frame (ID 400/3FFFF, DLC 2); each one bit flip or none (%d runs)" (1 + Can.wlen Can.remote)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.rx_env ~bus:(Can.rx_bus Can.remote) ~variants:(1 + Can.wlen Can.remote) () );
    ( "can_tx",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one base data frame (ID 07F, DLC 1, 00) from the host, alone on the bus; ACK either x each one bit flip or none (%d runs)" (Can.tx_variants Can.base)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.tx_env ~inputs:(Can.host_inputs Can.base) ~bus:(Can.tx_bus Can.base) ~variants:(Can.tx_variants Can.base) () );
    ( "can_tx_ext",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one extended data frame (ID 155/0F0F0, DLC 9 = 8 bytes), alone; ACK either x each one bit flip or none (%d runs)" (Can.tx_variants Can.ext)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.tx_env ~inputs:(Can.host_inputs Can.ext) ~bus:(Can.tx_bus Can.ext) ~variants:(Can.tx_variants Can.ext) () );
    ( "can_arb",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:"we send ID 123, another node ID 122 (DLC 2): we lose at the ID's last bit" ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.tx_env ~inputs:(Can.host_inputs Can.loser) ~bus:(Can.arb_bus Can.winner) () );
    ("qspi_read", subject ~board:"qspi" ~inst:"flash_reader" ~tx:"fast_read_quad" ~bound:"length <= 2, dummy <= 8" ~fuel:600 ~stop_after:99 ~restrict:[ ("length", le 16 2); ("dummy", le 8 8) ] ());
    ("qspi_poll", subject ~board:"qspi" ~inst:"flash_reader" ~tx:"wait_ready" ~bound:"max_polls <= 2" ~fuel:600 ~stop_after:99 ~restrict:[ ("max_polls", le 16 2) ] ());
    ("ow_command", subject ~board:"onewire" ~inst:"onewire_master" ~tx:"command" ~bound:"writes <= 1, reads <= 2; every ROM command, crc_last, pullup; standard speed at the start" ~fuel:600 ~stop_after:99 ~start:[ ("fast", 0) ] ~restrict:[ ("writes", le 8 1); ("reads", le 8 2) ] ());
    ("ow_search", subject ~board:"onewire" ~inst:"onewire_master" ~tx:"search_first" ~bound:"search_first: the command and the first 4 id bits; either speed" ~fuel:600 ~stop_after:99 ~prune:true ~stop_at:[ ("idx", 5) ] ());
    ("dmx_tx", subject ~board:"dmx512" ~inst:"transmitter" ~tx:"transmit" ~bound:"one packet; length <= 2 or > 512" ~fuel:600 ~stop_after:2 ~restrict:[ ("length", fun v -> S.bor (le 16 2 v) (S.ult (S.of_int ~width:16 512) v)) ] ());
    ("dmx_rx", subject ~board:"dmx512" ~inst:"receiver" ~tx:"receive_packets" ~bound:"a packet to its 2nd slot; BREAK / 1 s timeout at any timed point; first_slot, footprint <= 512 (E1.11 addresses)" ~fuel:600 ~cuts:true ~restrict:[ ("first_slot", le 16 512); ("footprint", le 16 512) ] ~stop_after:99 ~stop_states:[ 0 ] ~stop_at:[ ("slot_no", 3) ] ()) ]

let subject n = match List.assoc_opt n subjects with Some s -> s | None -> failwith ("frames: no subject " ^ n)

let all ?(only = []) () =
  let want n = only = [] || List.mem n only in
  let run ?assume n claim m =
    if not (want n) then []
    else
      let r = check ?assume (subject n) ~claim m in
      mutant := true;
      let t = check ?assume (subject n) ~claim m in
      mutant := false;
      let teeth =
        { r with R.claim = "teeth: the monitor with one error is refuted"; bound = t.bound; time = t.time;
          status = (match t.status with R.Refuted _ -> R.Proved | R.Proved -> R.Refuted "the mutated monitor passed: the claim may be vacuous" | s -> s) }
      in
      [ r; teeth ]
  in
  run "uart_tx" "8E1 encoder: every byte popped is sent exactly" Uart.tx
  @ run "uart_rx" "8E1 decoder: valid char -> its byte; bad parity/stop -> error word" Uart.rx
  @ run "spi_target" "mode 0 register target: command, writes to host, reads from host, CS anywhere" Spi.target
  @ run "spi_ctrl" "mode 0 controller: CS frames 8 bits MSB first, both ways" Spi.controller
  @ run "can_rx" "receiver: F decoded and delivered, ACK driven; a single flipped bit never delivers another frame" (Can.rx Can.base)
  @ run "can_rx_ext" "receiver, extended remote frame: as can_rx" (Can.rx Can.remote)
  @ run "can_tx" "transmitter: F encoded and stuffed, EOF; ACK error; bit error; arbitration loss stops driving" (Can.tx Can.base)
  @ run "can_tx_ext" "transmitter, extended, DLC 9: as can_tx (8 data bytes)" (Can.tx Can.ext)
  @ run "can_arb" "arbitration lost: stop driving at the bit, ACK the winner, deliver it, ours stays pending" (Can.arb Can.loser Can.winner)
  @ run ~assume:I2c.assume "i2c_target" "target: address ACK, register writes to the host, reads from the host, NACK ends; START/STOP anywhere" I2c_target.target
  @ run "ow_command" "reset/presence, ROM command LSB first, ROM id, writes, reads, CRC-8, strong pullup" Onewire.command
  @ run "ow_search" "search: F0/EC, per id bit two reads and the direction written" Onewire.search
  @ run "qspi_read" "1-1-4 fast read: CS#, 6Bh, address, dummy, data bytes" Qspi.read
  @ run "qspi_poll" "status poll: CS#, 05h, WIP" Qspi.poll
  @ run "dmx_tx" "transmitter: BREAK, MAB, START code + slots 8N2 LSB first, <= 512" Dmx.tx
  @ run "dmx_rx" "receiver: START code filter, slot window, framing, short MAB" Dmx.rx
  @ run ~assume:I2c.assume "i2c_ctrl" "register read: S addr A reg A Sr addr A data N P; NACK, arbitration, busy, stretch" I2c.read_register
  @ (if List.mem "advisory" only then run "uart_rx" "ADVISORY false start rejected" Uart.rx_false_start else [])

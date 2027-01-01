(* SPI, QSPI, SD and I2S: randomised cases for checks/spi.py. Each reuses
   a board test's partner model (dsl/interp/test, linked into oracle.exe)
   with random messages and timing; the Python side decodes the wires with
   sigrok's spi, sdcard_sd and i2s decoders and compares with the host. *)
open Harness
module I = Interp

let ri = Scen.int_in

(* ---------------- SPI targets (spi_pair board) ----------------

   A mode-0 controller model (Models.spi_xfer) with a random half
   period (5..20 cycles: SCK up to 6 MHz, spi.ml's limit) makes 1..6
   transfers to target 1 or 2: writes (command bit 7 = 0, 1..6 data bytes)
   or reads (bit 7 = 1, 1..6 bytes clocked); random MOSI, random gaps. The
   host pushes read words to each target first, sometimes fewer than its
   reads take (underrun). *)
let spi_targets st =
  let half = ri st 5 20 in
  let xs =
    List.init (ri st 1 6) (fun _ ->
        let t = ri st 0 1 and read = Random.State.bool st in
        let cmd = (if read then 0x80 else 0) lor ri st 0 0x7F in
        (t, cmd :: Scen.bytes st (ri st 1 6), ri st 10 200))
  in
  let len = List.fold_left (fun a (_, b, g) -> a + (2 * half * (List.length b + 1) * 8) + g + (4 * half)) 50 xs in
  let n = len + 200 in
  let m = { Models.sck = Models.wave n false; mosi = Models.wave n false; cs = [| Models.wave n true; Models.wave n true |] } in
  let at = ref 30 in
  List.iter
    (fun (t, b, g) ->
      ignore (Models.spi_xfer m ~half ~at:!at ~cs:[ t ] b);
      at := !at + (2 * half * 8 * List.length b) + (3 * half) + g)
    xs;
  Tap.notef "half" "%d" half;
  let bn =
    let p = multi "spi_pair" in
    let t1 = "spi_target" and t2 = "spi_target#2" in
    bench [ p ]
      [ ("sck", pins p 0 [ (t1, "sck"); (t2, "sck") ]); ("mosi", pins p 0 [ (t1, "mosi"); (t2, "mosi") ]); ("cs1", pins p 0 [ (t1, "cs_n") ]);
        ("cs2", pins p 0 [ (t2, "cs_n") ]); ("miso", pins p 0 [ (t1, "miso"); (t2, "miso") ]) ]
  in
  drive bn "sck" (Models.play m.sck);
  drive bn "mosi" (Models.play m.mosi);
  drive bn "cs1" (Models.play m.cs.(0));
  drive bn "cs2" (Models.play m.cs.(1));
  let c0 = chip bn 0 in
  List.iteri
    (fun t inst ->
      let reads = List.fold_left (fun a (t', b, _) -> if t' = t && List.hd b land 0x80 <> 0 then a + List.length b - 1 else a) 0 xs in
      let k = if Random.State.int st 4 = 0 then ri st 0 reads else reads in
      List.iter (fun v -> ignore (I.push c0 inst "read_data" (bits 8 v))) (Scen.bytes st k);
      I.start c0 inst "serve")
    [ "spi_target"; "spi_target#2" ];
  run bn n;
  List.iter (fun inst -> ignore (drain c0 inst "writes")) [ "spi_target"; "spi_target#2" ]

(* The controller of the board test (spi.spi_controller, 3 bytes, mode
   0, SCK 5 MHz) against our target: random bytes both ways. *)
let spi_controller st =
  let bn =
    bench [ solo "spi.spi_controller"; solo "spi.spi_target" ]
      [ ("sck", [ (0, uo 0); (1, ui 0) ]); ("mosi", [ (0, uo 1); (1, ui 1) ]); ("miso", [ (0, ui 0); (1, uio 0) ]); ("cs_n", [ (0, uio 0); (1, ui 2) ]) ]
  in
  let ca = chip bn 0 and cb = chip bn 1 in
  let b = Scen.bytes st 3 in
  let b = (if Random.State.bool st then List.hd b lor 0x80 else List.hd b land 0x7F) :: List.tl b in
  List.iter2 (fun n v -> I.write ca "spi_controller" n (bits 8 v)) [ "b0"; "b1"; "b2" ] b;
  List.iter (fun v -> ignore (I.push cb "spi_target" "read_data" (bits 8 v))) (Scen.bytes st 2);
  I.start ca "spi_controller" "transfer";
  I.start cb "spi_target" "serve";
  run bn 500;
  List.iter (fun n -> ignore (I.read ca "spi_controller" n)) [ "r0"; "r1"; "r2" ];
  ignore (drain cb "spi_target" "writes")

(* Mode 1 (t_paths): random byte from the target, read by the controller. *)
let spi_mode1 st =
  let a = solo "spi.mode1_controller" and b = solo "spi.mode1_target" in
  let bn = bench [ a; b ] [ ("sck", [ (0, uo 0); (1, ui 0) ]); ("cs_n", [ (0, uio 0); (1, ui 1) ]); ("miso", [ (1, uo 0); (0, ui 0) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write cb "mode1_target" "tb" (bits 8 (Random.State.int st 256));
  I.start ca "mode1_controller" "xfer";
  I.start cb "mode1_target" (Scen.pick st [ "reply"; "reply_on" ]);
  run bn 400;
  ignore (I.read ca "mode1_controller" "cr")

(* Two lanes (t_paths lanes): random byte. *)
let spi_lanes st =
  let a = solo "misc_paths.l_sender" and b = solo "misc_paths.l_receiver" in
  let bn = bench [ a; b ] [ ("k", [ (0, uo 0); (1, ui 0) ]); ("d1", [ (0, uo 1); (1, ui 1) ]); ("d0", [ (0, uo 2); (1, ui 2) ]) ] in
  let ca = chip bn 0 and cb = chip bn 1 in
  I.write ca "l_sender" "b" (bits 8 (Random.State.int st 256));
  I.start ca "l_sender" "l_send";
  I.start cb "l_receiver" "l_receive";
  run bn 200;
  ignore (drain cb "l_receiver" "got")

(* ---------------- QSPI (flash model of t_fanout_lanes) ----------------

   Fast Read Quad Output of 1..24 bytes at a random address from random
   memory, then a status poll: the flash reports WIP (bit 0) for 0..4
   bytes, random other bits; max_polls random (sometimes too few:
   Busy_timeout). *)
let qspi st =
  let bn = bench [ solo "qspi.flash_reader" ] [ ("sck", [ (0, uo 0) ]); ("cs_n", [ (0, uio 4) ]); ("io0", [ (0, uio 0) ]); ("io1", [ (0, uio 1) ]); ("io2", [ (0, uio 2) ]); ("io3", [ (0, uio 3) ]) ] in
  let c = chip bn 0 and m = "flash_reader" in
  let salt = Random.State.bits st in
  let mem a = Hashtbl.hash (a, salt) land 0xFF in
  let busy = ri st 0 4 in
  let stat = Array.init 64 (fun k -> let r = Random.State.int st 256 in if k < busy then r lor 1 else r land 0xFE) in
  let _, model = E2e_peers.Peers.qspi_flash ~mem ~status:(fun k -> stat.(min k 63)) (bench_world bn 0) in
  let transact name params =
    List.iter (fun (n, w, v) -> I.write c m n (bits w v)) params;
    I.start c m name;
    model ();
    step bn;
    sim bn ~until:(fun () -> not (Models.busy c m)) model
  in
  let addr = Random.State.int st 0x1000000 and len = ri st 1 24 in
  transact "fast_read_quad" [ ("dummy", 8, 8); ("address", 24, addr); ("length", 16, len); ("max_polls", 16, ri st 0 6) ];
  ignore (drain c m "data");
  Tap.notef "mem_salt" "%d" salt;
  transact "wait_ready" [];
  ignore (I.read c m "status");
  Tap.notef "status_bytes" "%s" (String.concat "," (List.init 8 (fun k -> string_of_int stat.(k))));
  for _ = 1 to 10 do model (); step bn done

(* ---------------- SD (card model of t_fanout_lanes) ----------------

   init then read_block: random clk_half (8..20), N_CR (2..12), N_AC
   (2..40), R1b busy (1..40 clocks), ACMD41 busy count (0..3), SDHC or
   SDSC, a random block and block number. *)
let sd st =
  let bn = bench [ solo "sd.sd_host" ] [ ("clk", [ (0, uo 0) ]); ("cmd", [ (0, uio 0) ]); ("dat0", [ (0, ui 0) ]) ] in
  let c = chip bn 0 and m = "sd_host" in
  let block = Scen.bytes st 512 in
  let sdhc = Random.State.bool st in
  let _, tick =
    E2e_peers.Peers.sd_card ~ncr:(ri st 2 12) ~nac:(ri st 2 40) ~busy_clocks:(ri st 1 40) ~acmd41_busy:(ri st 0 3) ~sdhc block (bench_world bn 0)
  in
  I.write c m "clk_half" (bits 9 (ri st 8 20));
  I.write c m "nac_limit" (bits 24 10_000);
  ignore (Models.sd_run bn c m tick "init");
  List.iter (fun r -> ignore (I.read c m r)) [ "rca"; "ocr"; "cid" ];
  I.write c m "clk_half" (bits 9 (ri st 8 20));
  I.write c m "block" (bits 32 (Random.State.int st 0x100000));
  ignore (Models.sd_run bn c m tick "read_block");
  ignore (I.read c m "status");
  Tap.notef "sdhc" "%b" sdhc;
  Tap.notef "block" "%s" (String.concat "," (List.map string_of_int block));
  ignore (drain c m "block_data");
  for _ = 1 to 200 do tick (); step bn done

(* ---------------- I2S ----------------

   Slave board against the codec model of t_fanout_sync (SCK 1.5 MHz, 32-bit
   slots): 2..5 frames of random samples each way. Master board: random
   half period (10..40), random samples looped back. *)
let i2s_slave st =
  let bn =
    let b = board "i2s_slave" [ "i2s.audio_rx"; "i2s.audio_tx" ] in
    bench [ b ]
      [ ("sck", pins b 0 [ ("audio_rx", "sck"); ("audio_tx", "sck") ]); ("ws", pins b 0 [ ("audio_rx", "ws"); ("audio_tx", "ws") ]); ("sd_in", pins b 0 [ ("audio_rx", "sd_in") ]);
        ("sd_out", pins b 0 [ ("audio_tx", "sd_out") ]) ]
  in
  let c = chip bn 0 in
  let frames = ri st 2 5 in
  let s () = List.init frames (fun _ -> Random.State.int st 0x1000000) in
  let left = s () and right = s () in
  let codec, _ = Models.i2s_codec bn ~left ~right in
  List.iter
    (fun inst -> I.write c inst "slots" (bits 4 2); I.write c inst "tdm" (bits 1 0); I.write c inst "padded" (bits 1 1))
    [ "audio_rx"; "audio_tx" ];
  let out = List.init (2 * frames) (fun _ -> Random.State.int st 0x1000000) in
  List.iter (fun v -> ignore (I.push c "audio_tx" "tx_samples" (bits 24 v))) out;
  I.start c "audio_rx" "receive_audio";
  I.start c "audio_tx" "send_audio";
  sim_for bn ((24 * 40) + ((frames + 1) * 2560)) codec;
  ignore (drain ~w:28 c "audio_rx" "rx_samples");
  ignore (drain c "audio_tx" "tx_lost")

let i2s_master st =
  let b = board "i2s_master" [ "i2s.audio_clocks"; "i2s.audio_rx"; "i2s.audio_tx" ] in
  let bn = bench [ b ] [ ("sck", pins b 0 [ ("audio_clocks", "sck_out"); ("audio_rx", "sck"); ("audio_tx", "sck") ]); ("ws", pins b 0 [ ("audio_clocks", "ws_out"); ("audio_rx", "ws"); ("audio_tx", "ws") ]); ("sd", pins b 0 [ ("audio_tx", "sd_out"); ("audio_rx", "sd_in") ]) ] in
  let c = chip bn 0 in
  (* the core's audio_clocks refuses half_period under 16 (Bad_param: the
     shortest SCK phase its schedule check is given, i2s.ml) *)
  let half = ri st 16 40 in
  List.iter
    (fun inst -> I.write c inst "slots" (bits 4 2); I.write c inst "tdm" (bits 1 0); I.write c inst "padded" (bits 1 1))
    [ "audio_clocks"; "audio_rx"; "audio_tx" ];
  I.write c "audio_clocks" "half_period" (bits 8 half);
  let n = 2 * ri st 1 4 in
  List.iter (fun _ -> ignore (I.push c "audio_tx" "tx_samples" (bits 24 (Random.State.int st 0x1000000)))) (List.init n Fun.id);
  I.start c "audio_clocks" "make_clocks";
  I.start c "audio_rx" "receive_audio";
  I.start c "audio_tx" "send_audio";
  run bn (((n / 2) + 2) * 128 * half);
  ignore (drain ~w:28 c "audio_rx" "rx_samples");
  ignore (drain c "audio_tx" "tx_lost")

(* A single SPI target, for the cocotbext-spi cosim (rev_spi.py). *)
let () =
  Serve.reg "spi_target" (lazy (solo "spi.spi_target"))

let () =
  Scen.register "spi_targets" spi_targets;
  Scen.register "spi_controller" spi_controller;
  Scen.register "spi_mode1" spi_mode1;
  Scen.register "spi_lanes" spi_lanes;
  Scen.register "qspi" qspi;
  Scen.register "sd" sd;
  Scen.register "i2s_slave" i2s_slave;
  Scen.register "i2s_master" i2s_master

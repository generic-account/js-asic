(* TDM-8 slave against a codec model (the clock master) and a second
   transmitter on the shared SD line. The codec: BCLK period [p] cycles
   (falls at multiples of p, rises at p/2), FS high in bit 255 of each
   frame (the LSB of slot 7, one bit before slot 0's MSB), its ADC data on
   SD_IN in all 8 slots, changed on the cycle after each fall; it reads the
   shared SD line at each rise. The other transmitter drives SD in its own
   slots (changing with the codec's data) and is high-Z in the rest; the
   chip transmits in [tx_slots]. A slot nobody drives reads all 1s (pull-up). *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let ui = Proto.ui and uio = Proto.uio

let adc n s = ((n land 0xFF) lsl 24) lor (s lsl 16) lor (0xA5C3 lxor (n * 31 + s)) (* slot s of frame n *)
let other n s = 0x5A000000 lor (s lsl 16) lor (n land 0xFFFF)

(* the codec, as the clock master: drives BCLK, FS and SD_IN; [oth]
   drives the shared SD in [other_slots]; [heard] gets what it reads *)
let codec bn ~p ~other_slots =
  let g = ref 200 in
  let level frame f v = (v lsr (31 - (f mod 32))) land 1 = 1 && frame >= 0 in
  let bclk = ref true and fsv = ref false and sdi = ref true and oth = ref None in
  let heard = Hashtbl.create 64 and cur = ref 0 in
  drive bn "bclk" (fun _ -> Some { I.value = !bclk; enable = true });
  drive bn "fs" (fun _ -> Some { I.value = !fsv; enable = true });
  drive bn "sd_in" (fun _ -> Some { I.value = !sdi; enable = true });
  drive bn "sd" (fun _ -> Option.map (fun v -> { I.value = v; enable = true }) !oth);
  let tick () =
    let t = bn.now in
    bclk := t mod p >= p / 2;
    if t mod p = 1 then (
      incr g;
      let n = !g / 256 and f = !g mod 256 in
      let s = f / 32 in
      fsv := f = 255;
      sdi := level n f (adc n s);
      oth := if (other_slots lsr s) land 1 = 1 then Some (level n f (other n s)) else None);
    if t mod p = p / 2 then (
      let n = !g / 256 and f = !g mod 256 in
      cur := (!cur lsl 1) lor (match bn.last.(net bn "sd") with Some true | None -> 1 | Some false -> 0);
      if f mod 32 = 31 then (Hashtbl.replace heard (n, f / 32) (!cur land 0xFFFFFFFF); cur := 0))
  in
  (tick, heard)

let pair l = let rec go = function a :: b :: r -> ((a lsl 16) lor b) :: go r | _ -> [] in go l

(* every slot both ways (the workaround board): the chip owns the line *)
let fast p =
  let bn = bench [ Proto.ir I2s_tdm.tdm_fast_board ] [ ("bclk", [ (0, ui 0) ]); ("fs", [ (0, ui 1) ]); ("sd_in", [ (0, ui 2) ]); ("sd", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  let tick, heard = codec bn ~p ~other_slots:0 in
  let frames = 2 in
  let tx_words = List.init (16 * frames) (fun k -> 0x1000 + k) in
  List.iter (fun v -> ignore (I.push c "tdm_tx_all" "tx_data" (bits 16 v))) tx_words;
  I.write c "tdm_tx_all" "tx_words" (bits 16 (16 * frames));
  I.start c "tdm_rx_all" "receive_all";
  I.start c "tdm_tx_all" "send_all";
  let rx = ref [] in
  for _ = 1 to p * (56 + (256 * frames) + 4) do
    tick (); step bn;
    rx := !rx @ drain c "tdm_rx_all" "rx_all"
  done;
  print_endline " fast board (every slot, one stream each way):";
  let want = List.concat_map (fun n -> List.concat_map (fun s -> [ adc n s lsr 16; adc n s land 0xFFFF ]) (List.init 8 Fun.id)) (List.init frames (fun n -> n + 1)) in
  check_eq "rx_all: every slot of frames 1, 2" show_hexes want (List.filteri (fun i _ -> i < List.length want) !rx);
  let seen = List.concat_map (fun n -> List.init 8 (fun s -> Option.value ~default:(-1) (Hashtbl.find_opt heard (n, s)))) (List.init frames (fun n -> n + 1)) in
  check_eq "tx_all: the host's words in every slot" show_hexes (pair tx_words) seen

let run () =
  let p = I2s_tdm.p in
  print_string (Proto.Barrel.report I2s_tdm.tdm_board);
  print_string (Proto.Barrel.report I2s_tdm.tdm_fast_board);
  let bn = bench [ Proto.ir I2s_tdm.tdm_board ] [ ("bclk", [ (0, ui 0) ]); ("fs", [ (0, ui 1) ]); ("sd_in", [ (0, ui 2) ]); ("sd", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  let rx_slots = 0b1000_0011 and tx_slots = 0b0011_0100 and other_slots = 0b0000_1011 in
  I.write c "tdm_rx" "rx_slots" (bits 8 rx_slots);
  I.write c "tdm_tx" "tx_slots" (bits 8 tx_slots);
  let tx_words = List.concat (List.init 12 (fun k -> [ 0xC000 lor k; 0x0F00 lor k ])) in
  List.iter (fun v -> ignore (I.push c "tdm_tx" "tx_data" (bits 16 v))) tx_words;
  let tick, heard = codec bn ~p ~other_slots in
  let sim n = for _ = 1 to n do tick (); step bn done in
  Printf.printf "i2s_tdm: TDM-8 slave, BCLK %d cycles (%.2f MHz; 12.288 MHz is 4.88 cycles)\n" p (60. /. float p);
  I.start c "tdm_rx" "receive_tdm";
  I.start c "tdm_tx" "send_tdm";
  let frames = 4 in
  sim (p * (56 + (256 * frames) + 4));
  (* receiver: frames 1.. (after the first FS), slots 0, 1, 7, hi then lo *)
  let rx = drain c "tdm_rx" "rx_data" in
  let want_rx =
    List.concat_map (fun n -> List.concat_map (fun s -> if (rx_slots lsr s) land 1 = 1 then [ adc n s lsr 16; adc n s land 0xFFFF ] else []) (List.init 8 Fun.id)) (List.init frames (fun n -> n + 1))
  in
  check_eq "rx: slots 0, 1, 7 of each frame" show_hexes want_rx (List.filteri (fun i _ -> i < List.length want_rx) rx);
  check_eq "rx: no sync loss" show_ints [] (drain c "tdm_rx" "rx_lost");
  (* the shared line, as the codec heard it *)
  let slot n s = Option.value ~default:(-1) (Hashtbl.find_opt heard (n, s)) in
  let tx_seen = List.concat_map (fun n -> List.filter_map (fun s -> if (tx_slots lsr s) land 1 = 1 then Some (slot n s) else None) (List.init 8 Fun.id)) (List.init frames (fun n -> n + 1)) in
  let want_tx = List.filteri (fun i _ -> i < List.length tx_seen) (pair tx_words) in
  check_eq "tx: the chip's slots 2, 4, 5 carry the host's words" show_hexes want_tx tx_seen;
  let oth_seen = List.concat_map (fun n -> List.filter_map (fun s -> if (other_slots lsr s) land 1 = 1 then Some (slot n s) else None) (List.init 8 Fun.id)) (List.init frames (fun n -> n + 1)) in
  check_eq "the other transmitter's slots 0, 1, 3 unharmed" show_hexes
    (List.concat_map (fun n -> List.map (fun s -> other n s) [ 0; 1; 3 ]) (List.init frames (fun n -> n + 1))) oth_seen;
  check_eq "slots 6, 7 (nobody's) read high: the chip is high-Z there" show_hexes (List.init (2 * frames) (fun _ -> 0xFFFFFFFF))
    (List.concat_map (fun n -> [ slot n 6; slot n 7 ]) (List.init frames (fun n -> n + 1)));
  check_eq "tx: nothing lost" show_ints [] (drain c "tdm_tx" "tx_lost");
  (* SD_OUT edges: after BCLK falls (t_hold 0: seen 2 late, driven 1 more) *)
  let sd_edges = List.filter (fun (e, _) -> e > p * 60) (edges bn "sd") in
  check_eq "SD edges in the cycle(s) after a fall (the other: 1; the chip: 3)" show_ints [ 1; 3 ] (List.sort_uniq compare (List.map (fun (e, _) -> e mod p) sd_edges));
  fast p

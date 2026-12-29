(* LTC: (1) the chip's generator looped to its reader at 1x; the wire is
   checked against a reference decoder (biphase mark intervals, the sync
   word, bit 27's even-zeros rule); (2) a behavioural LTC source (written
   from ST 12-1, see ltc.ml) at fixed speeds 10x, 1x, 0.1x, a shuttle ramp
   1x -> 10x within the frame, and played backwards; the reader must give
   each whole frame's bits 0..63, the direction, and its bit length.
   E2E_OUT or H4_SHORT: only 10x forward and backward. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let short = Sys.getenv_opt "E2E_OUT" <> None || Sys.getenv_opt "H4_SHORT" <> None
let bit = Ltc.bit_1x

(* bits 0..63 of a 30-fps frame, BCD fields [12-1 (mem)], user bits 0 *)
let tc_bits ?(ub = 0) h m s fr =
  let put v at w acc = acc lor ((v land ((1 lsl w) - 1)) lsl at) in
  0 |> put (fr mod 10) 0 4 |> put (fr / 10) 8 2 |> put (s mod 10) 16 4 |> put (s / 10) 24 3 |> put (m mod 10) 32 4 |> put (m / 10) 40 3
  |> put (h mod 10) 48 4 |> put (h / 10) 56 2 |> put ub 4 4

let popcount v = let rec go v n = if v = 0 then n else go (v land (v - 1)) (n + 1) in go v 0

(* bit 27 as the standard sets it: zeros in the 80 bits even *)
let with_polarity d =
  let d = d land lnot (1 lsl 27) in
  let ones = popcount d + popcount Ltc.sync in
  if ones mod 2 = 1 then d lor (1 lsl 27) else d

(* the 80 bits of a frame, bit 0 first *)
let frame80 d = List.init 64 (fun k -> (d lsr k) land 1 = 1) @ List.init 16 (fun k -> (Ltc.sync lsr k) land 1 = 1)

(* a biphase-mark waveform: the bits, each [len i] cycles (i the bit's
   index in the stream), from [t0]; returns the transition times *)
let bmc_edges t0 len bits =
  let t = ref t0 and out = ref [] in
  List.iteri
    (fun i b ->
      let l = len i in
      out := !t :: !out;
      if b then out := (!t + (l / 2)) :: !out;
      t := !t + l)
    bits;
  (List.rev !out, !t)

(* drive a net from transition times, starting low *)
let drive_edges bn name edges =
  let rest = ref edges and lv = ref false in
  drive bn name (fun now ->
      let rec go () = match !rest with t :: r when t <= now -> lv := not !lv; rest := r; go () | _ -> () in
      go ();
      Some { I.value = !lv; enable = true })

let frames c = drain c "ltc_reader" "frames"
let infos c = drain c "ltc_reader" "info"

let reader_case name ~speed_len ~frames_in ~backward =
  Printf.printf "ltc: behavioural source, %s\n" name;
  let bn = bench [ Proto.ir Ltc.ltc_read_board ] [ ("ltc", [ (0, ui 0) ]) ] in
  let c = chip bn 0 in
  I.start c "ltc_reader" "read_ltc";
  (* the source: the sync word of the frame before, then the frames (the
     reader needs a sync word, then 80 bits, then the next sync word);
     backward, the same played in reverse *)
  let ds = List.map with_polarity frames_in in
  let fwd = List.init 16 (fun k -> (Ltc.sync lsr k) land 1 = 1) @ List.concat_map frame80 ds in
  let bits = if backward then List.rev (List.concat_map frame80 ds) @ List.rev (List.init 16 (fun k -> (Ltc.sync lsr k) land 1 = 1)) else fwd in
  (* 8 zeros before (the reader locks its threshold on a whole bit) and
     after (a bit is complete at the edge that ends it) *)
  let z = List.init 8 (fun _ -> false) in
  let edges, t_end = bmc_edges 1000 (fun i -> speed_len (max 0 (i - 8))) (z @ bits @ z) in
  drive_edges bn "ltc" edges;
  run bn (t_end + 2000 - bn.now);
  let want = if backward then List.rev ds else ds in
  check_eq "frames" show_hexes want (frames c);
  let inf = infos c in
  check_eq "direction" show_ints (List.map (fun _ -> if backward then 1 else 0) want) (List.map (fun v -> v lsr 18) inf);
  (* the last whole bit's length the reader reports, against the source's *)
  List.iteri
    (fun j v ->
      let per = v land 0x3FFFF in
      (* the frame's last bit (its sync word's last) is bit 80 (j + 1) + 15 of the stream *)
      let i = (80 * (j + 1)) + 15 in
      let l = speed_len i and l' = speed_len (i - 1) in
      Printf.printf "  frame %d: bit length read %d (source %d / %d)\n" j per l l';
      check "bit length = the source's last whole bit" (abs (per - l) <= 4 || abs (per - l') <= 4))
    inf

let run () =
  (* 1: generator -> reader at 1x *)
  if not short then begin
    print_endline "ltc: generator looped to the reader, 1x 30 fps";
    let bn = bench [ Proto.ir Ltc.ltc_loop_board ] [ ("ltc", [ (0, uo 0); (0, ui 0) ]) ] in
    let c = chip bn 0 in
    let tcs = [ tc_bits 10 59 59 28; tc_bits 10 59 59 29; tc_bits ~ub:0x5 11 0 0 0; tc_bits 11 0 0 1 ] in
    List.iter (fun d -> ignore (I.push c "ltc_generator" "tc" (Hardcaml.Bits.of_int ~width:64 d))) tcs;
    I.start c "ltc_reader" "read_ltc";
    I.start c "ltc_generator" "generate";
    run bn ((4 * 80 * bit) + 5000);
    let e = List.map fst (edges bn "ltc") in
    (* reference decode of the wire: intervals of half and whole bits *)
    let rec ivals = function a :: (b :: _ as r) -> (b - a) :: ivals r | _ -> [] in
    let iv = ivals e in
    check "every interval is half a bit or a bit (12500 / 25000)" (List.for_all (fun d -> d = bit / 2 || d = bit) iv);
    let rec dec acc = function d :: r when d = bit -> dec (false :: acc) r | d :: d' :: r when d = bit / 2 && d' = bit / 2 -> dec (true :: acc) r | _ -> List.rev acc in
    let wire = dec [] iv in
    let want = List.concat_map (fun d -> frame80 (with_polarity d)) tcs in
    (* the first edge is bit 0's start; the last bit's end has no edge, so the wire decodes 319 of 320 *)
    let n = List.length wire in
    check_eq "wire bits (biphase mark, sync word, bit 27)" show_int 0
      (List.length (List.filteri (fun i b -> i < n && b <> List.nth want i) wire));
    check "decoded at least 319 bits" (n >= 319);
    List.iteri (fun j d -> check_eq (Printf.sprintf "frame %d: zeros in 80 bits even" j) show_int 0 ((80 - popcount d - popcount Ltc.sync) mod 2)) (List.map with_polarity tcs);
    (* frames 2 and 3: each follows a sync word (a frame is complete at the next frame's first edge) *)
    check_eq "frames read" show_hexes (List.map with_polarity [ List.nth tcs 1; List.nth tcs 2 ]) (frames c);
    check_eq "info: forward, 25000 cycles a bit" show_ints [ bit; bit ] (List.map (fun v -> v land 0x3FFFF) (infos c))
  end;
  let tcs = [ tc_bits 1 2 3 4; tc_bits 1 2 3 5 ] in
  reader_case "10x forward (2500 cycles a bit)" ~speed_len:(fun _ -> bit / 10) ~frames_in:tcs ~backward:false;
  reader_case "10x backward" ~speed_len:(fun _ -> bit / 10) ~frames_in:tcs ~backward:true;
  if not short then begin
    reader_case "2x backward" ~speed_len:(fun _ -> bit / 2) ~frames_in:[ tc_bits 23 59 59 29; tc_bits 23 59 59 28; tc_bits 23 59 59 27 ] ~backward:true;
    (* shuttle: 1x to 10x over 3 frames, the bit length falling linearly *)
    let ramp i = bit - ((bit - (bit / 10)) * min i 255 / 255) in
    reader_case "ramp 1x -> 10x over 3 frames" ~speed_len:ramp ~frames_in:[ tc_bits 0 0 1 0; tc_bits 0 0 1 1; tc_bits 0 0 1 2 ] ~backward:false;
    let down i = (bit / 10) + ((bit - (bit / 10)) * min i 175 / 175) in
    reader_case "ramp 10x -> 1x backward over 2 frames" ~speed_len:down ~frames_in:[ tc_bits 5 6 7 8; tc_bits 5 6 7 7 ] ~backward:true;
    reader_case "1x forward" ~speed_len:(fun _ -> bit) ~frames_in:[ tc_bits 12 34 56 7 ] ~backward:false;
    if Sys.getenv_opt "LTC_SLOW" <> None then
      reader_case "0.1x forward (250000 cycles a bit)" ~speed_len:(fun _ -> bit * 10) ~frames_in:[ tc_bits 9 8 7 6 ] ~backward:false
  end

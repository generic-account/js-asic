(* POCSAG: (1) the chip's transmitter looped to its decoder: the wire
   against a reference encoder written from M.584 (BCH(31,21) by long
   division, even parity, the sync and idle codewords), the decoder's
   address filter by frame, a message across a batch boundary, ended by
   an idle codeword; (2) a behavioural sender with bit errors: single
   errors corrected (data, check and parity bits), a double error
   reported; (3) the transmitter's bit time at 1200 and 512 bit/s on the
   first preamble bits. The decode benches run at [fast] cycles a bit
   (the program is the same; [div] is a param): 1200 bit/s with the 576-bit
   preamble is 56M cycles. POCSAG_SLOW=1 adds the loop at 1200 bit/s.
   E2E_OUT or H4_SHORT: case (1) with one batch only. *)
open Protodsl
open Dut
open Harness
module I = Interp

let ui = Proto.ui and uo = Proto.uo
let short = Sys.getenv_opt "E2E_OUT" <> None || Sys.getenv_opt "H4_SHORT" <> None
let fast = match Sys.getenv_opt "POCSAG_DIV" with Some s -> int_of_string s | None -> 4000

(* reference encoder [M.584 (mem)] *)
let bch d21 =
  let r = ref (d21 lsl 10) in
  for i = 30 downto 10 do if (!r lsr i) land 1 = 1 then r := !r lxor (Pocsag.gpoly lsl (i - 10)) done;
  !r
let parity v = let rec go v p = if v = 0 then p else go (v land (v - 1)) (p lxor 1) in go v 0
let encode d21 = let c = (d21 lsl 11) lor (bch d21 lsl 1) in c lor parity c
let addr_cw ric func = encode ((ric lsr 3) lsl 2 lor func)
let msg_cw m20 = encode ((1 lsl 20) lor m20)
let idle21 = Pocsag.idle lsr 11

let bits_of_cw c = List.init 32 (fun i -> (c lsr (31 - i)) land 1 = 1)
let preamble = List.init Pocsag.preamble_bits (fun i -> i mod 2 = 0)
let batch cws = bits_of_cw Pocsag.sync @ List.concat_map bits_of_cw cws

(* a waveform of bits from [t0], [p] cycles each, low before and after *)
let wave t0 p bits =
  let a = Array.of_list bits in
  fun t -> let i = (t - t0) / p in Some { I.value = t >= t0 && i < Array.length a && a.(i); enable = true }

(* the wire's bits from its first rise (the preamble's first 1) *)
let wire_bits bn net p n =
  match edges bn net with
  | (t0, true) :: _ ->
      let e = edges bn net in
      let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) false e in
      List.init n (fun i -> level_at (t0 + (i * p) + (p / 2)))
  | _ -> []

let ric = 1234567 (* frame 7 *)
let other = 0x0ABCD0 (* frame 0 *)
let entry kind st data = (kind lsl 22) lor (st lsl 20) lor data
let a18f ric f = (((ric lsr 3) land 0x3FFFF) lsl 2) lor f

let run () =
  print_endline "pocsag: reference: the idle codeword is a codeword";
  check_eq "encode (idle's 21 bits)" show_hex Pocsag.idle (encode idle21);
  check_eq "sync codeword: BCH and parity good" show_hex Pocsag.sync (encode (Pocsag.sync lsr 11));
  if short then begin
    (* e2e: the decoder does not compile for the barrel (results); the
       transmitter's first 64 bits at [fast] *)
    let bn = bench [ Proto.ir Pocsag.pocsag_tx_board ] [ ("rf", [ (0, uo 0) ]) ] in
    let c = chip bn 0 in
    List.iter (fun v -> ignore (I.push c "pocsag_tx" "tx_cw" (bits 21 v))) (List.init 16 (fun _ -> idle21));
    I.write c "pocsag_tx" "div" (bits 17 fast);
    I.write c "pocsag_tx" "batches" (bits 8 1);
    I.start c "pocsag_tx" "transmit";
    run bn (66 * fast);
    check_eq "first 64 wire bits: reversals" show_int 0 (List.length (List.filter Fun.id (List.map2 ( <> ) (List.filteri (fun i _ -> i < 64) preamble) (wire_bits bn "rf" fast 64))));
    check "every edge on the bit grid" (match edges bn "rf" with (t0, _) :: _ as e -> List.for_all (fun (t, _) -> (t - t0) mod fast = 0) e | [] -> false)
  end else begin
  (* 1: transmitter -> decoder *)
  Printf.printf "pocsag: transmitter looped to the decoder, %d cycles a bit\n" fast;
  let bn = bench [ Proto.ir Pocsag.pocsag_loop_board ] [ ("rf", [ (0, uo 0); (0, ui 0) ]) ] in
  let c = chip bn 0 in
  let idle_cw = idle21 in
  let b1 =
    [ (other lsr 3) lsl 2 lor 1; (1 lsl 20) lor 0x11111 (* another pager's address, frame 0, and its message *) ]
    @ List.init 12 (fun _ -> idle_cw)
    @ [ ((ric lsr 3) lsl 2) lor 3; (1 lsl 20) lor 0xA1B2C ]
  in
  let b2 = [ (1 lsl 20) lor 0x3D4E5; (1 lsl 20) lor 0x6F708; idle_cw ] @ List.init 11 (fun _ -> idle_cw) @ [ ((ric lsr 3) lsl 2) lor 0; idle_cw ] in
  let nb = if short then 1 else 2 in
  let payload = if short then b1 else b1 @ b2 in
  List.iter (fun v -> ignore (I.push c "pocsag_tx" "tx_cw" (bits 21 v))) payload;
  List.iter (fun p -> I.write c p "div" (bits 17 fast)) [ "pocsag_tx"; "pocsag_rx" ];
  I.write c "pocsag_tx" "batches" (bits 8 nb);
  I.write c "pocsag_rx" "addr" (bits 21 ric);
  I.start c "pocsag_rx" "decode";
  I.start c "pocsag_tx" "transmit";
  let total = Pocsag.preamble_bits + (nb * 17 * 32) in
  run bn ((total + 40) * fast);
  check_eq "transmitter done" show_status I.Done (I.status c "pocsag_tx");
  let want = preamble @ List.concat_map batch (List.init nb (fun i -> List.map encode (List.filteri (fun k _ -> k / 16 = i) payload))) in
  let got = wire_bits bn "rf" fast total in
  (match List.find_index Fun.id (List.map2 ( <> ) want got) with
  | Some i -> Printf.printf "  first difference at wire bit %d (batch bit %d)\n" i (i - Pocsag.preamble_bits)
  | None -> ());
  check_eq "wire bits differing from the reference (preamble, sync, BCH, parity)" show_int 0
    (List.length (List.filter Fun.id (List.map2 ( <> ) want got)));
  check "every edge on the bit grid" (match edges bn "rf" with (t0, _) :: _ as e -> List.for_all (fun (t, _) -> (t - t0) mod fast = 0) e | [] -> false);
  let want_out =
    [ entry 1 0 (a18f ric 3); entry 2 0 0xA1B2C ]
    @ if short then [ entry 3 0 0 (* no sync codeword: the message ends *) ] else [ entry 2 0 0x3D4E5; entry 2 0 0x6F708; entry 3 0 0; entry 1 0 (a18f ric 0); entry 3 0 0 ]
  in
  check_eq "decoder: our address (frame 7), the message across the batch boundary, ended by idle" show_hexes want_out (drain c "pocsag_rx" "rx_out");
  if not short then begin
    (* 2: errors *)
    print_endline "pocsag: behavioural sender with bit errors";
    let bn = bench [ Proto.ir Pocsag.pocsag_rx_board ] [ ("rf", [ (0, ui 0) ]) ] in
    let c = chip bn 0 in
    I.write c "pocsag_rx" "div" (bits 17 fast);
    I.write c "pocsag_rx" "addr" (bits 21 ric);
    I.start c "pocsag_rx" "decode";
    let flip v l = List.fold_left (fun v b -> v lxor (1 lsl b)) v l in
    let cws =
      List.init 14 (fun _ -> Pocsag.idle)
      @ [ flip (addr_cw ric 2) [ 25 ] (* an address bit *); flip (msg_cw 0x12345) [ 5 ] (* a check bit *) ]
      @ [ flip (msg_cw 0x6789A) [ 0 ] (* the parity bit *); flip (msg_cw 0x0BCDE) [ 30; 12 ] (* two errors *); flip (msg_cw 0x55555) [ 31 ] (* the flag *) ]
      @ [ flip Pocsag.idle [ 9 ] ]
      @ List.init 12 (fun _ -> Pocsag.idle)
    in
    let wbits = preamble @ batch (List.filteri (fun i _ -> i < 16) cws) @ batch (List.filteri (fun i _ -> i >= 16) cws) in
    drive bn "rf" (wave 1000 fast wbits);
    run bn (1000 + ((List.length wbits + 40) * fast));
    let raw = (msg_cw 0x0BCDE lxor (1 lsl 30) lxor (1 lsl 12)) lsr 11 land 0xFFFFF in
    check_eq "corrected address, check bit, parity bit, flag; double error reported; idle with an error ends it" show_hexes
      [ entry 1 1 (a18f ric 2); entry 2 1 0x12345; entry 2 1 0x6789A; entry 2 2 raw; entry 2 1 0x55555; entry 3 1 0 ]
      (drain c "pocsag_rx" "rx_out");
    (* 3: the transmitter's bit time at the standard rates *)
    List.iter
      (fun (name, p, nbits) ->
        Printf.printf "pocsag: transmitter at %s (%d cycles a bit), the first %d preamble bits\n" name p nbits;
        let bn = bench [ Proto.ir Pocsag.pocsag_tx_board ] [ ("rf", [ (0, uo 0) ]) ] in
        let c = chip bn 0 in
        I.write c "pocsag_tx" "div" (bits 17 p);
        I.write c "pocsag_tx" "batches" (bits 8 1);
        I.start c "pocsag_tx" "transmit";
        run bn (((nbits + 1) * p) + 100);
        let e = List.map fst (edges bn "rf") in
        let rec ivals = function a :: (b :: _ as r) -> (b - a) :: ivals r | _ -> [] in
        check_eq "preamble edges a bit apart" show_ints (List.init (List.length e - 1) (fun _ -> p)) (ivals e);
        check "edges for each preamble bit" (List.length e >= nbits);
        I.stop c "pocsag_tx")
      [ ("1200 bit/s", Pocsag.bit_1200, 40); ("512 bit/s", Pocsag.bit_512, 16) ];
    if Sys.getenv_opt "POCSAG_SLOW" <> None then begin
      print_endline "pocsag: loop at 1200 bit/s, one batch";
      let bn = bench [ Proto.ir Pocsag.pocsag_loop_board ] [ ("rf", [ (0, uo 0); (0, ui 0) ]) ] in
      let c = chip bn 0 in
      List.iter (fun v -> ignore (I.push c "pocsag_tx" "tx_cw" (bits 21 v))) b1;
      List.iter (fun p -> I.write c p "div" (bits 17 Pocsag.bit_1200)) [ "pocsag_tx"; "pocsag_rx" ];
      I.write c "pocsag_tx" "batches" (bits 8 1);
      I.write c "pocsag_rx" "addr" (bits 21 ric);
      I.start c "pocsag_rx" "decode";
      I.start c "pocsag_tx" "transmit";
      run bn ((Pocsag.preamble_bits + 544 + 40) * Pocsag.bit_1200);
      check_eq "decoder at 1200" show_hexes [ entry 1 0 (a18f ric 3); entry 2 0 0xA1B2C; entry 3 0 0 ] (drain c "pocsag_rx" "rx_out")
    end
  end
  end

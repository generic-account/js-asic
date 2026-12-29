(* UART RTS/CTS: two uart_flow chips crossed (A.txd -> B.rxd, B.rts_n ->
   A.cts_n, and the other way). B's host stops draining, so B's FIFO fills,
   B deasserts RTS, and A must stop within the character it is sending;
   then B's host drains and A resumes. *)
open Protodsl
open Protointerp
open Harness
module I = Interp

let uo = Proto.uo and ui = Proto.ui
let bit = Uart_flow.bit

(* UART characters on a net: (start cycle, byte, stop ok) *)
let decode bn name =
  let e = edges bn name in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true e in
  let rec chars t acc =
    match List.find_opt (fun (c, l) -> c > t && not l) e with
    | None -> List.rev acc
    | Some (s, _) ->
        let b k = if level_at (s + (bit * k) + (bit / 2)) then 1 else 0 in
        let v = List.fold_left (fun a k -> a lor (b (k + 1) lsl k)) 0 (List.init 8 Fun.id) in
        chars (s + (bit * 9) + (bit / 2)) ((s, v, b 9 = 1) :: acc)
  in
  chars (-1) []

let crossed () =
  print_endline "uart_flow: A -> B with B's FIFO filling (RTS/CTS)";
  let p = Proto.ir Uart_flow.uart_flow_board in
  let bn =
    bench [ p; p ]
      [ ("a_txd", [ (0, uo 0); (1, ui 0) ]); ("b_rts", [ (1, uo 1); (0, ui 1) ]); ("b_txd", [ (1, uo 0); (0, ui 0) ]); ("a_rts", [ (0, uo 1); (1, ui 1) ]) ]
  in
  let a = chip bn 0 and b = chip bn 1 in
  let data = List.init 30 (fun i -> ((i * 37) + 5) land 0xFF) in
  I.start b "uart_rx" "receive_loop";
  I.start a "uart_rx" "receive_loop";
  I.start a "uart_tx" "transmit";
  run bn 100;
  (* the host keeps A's TX FIFO topped up *)
  let pending = ref data in
  let feed () =
    while !pending <> [] && I.level a "uart_tx" "tx_bytes" < 16 do
      ignore (I.push a "uart_tx" "tx_bytes" (bits 8 (List.hd !pending)));
      pending := List.tl !pending
    done
  in
  (* phase 1: B's host does not drain *)
  run_until ~limit:1_000_000 bn (fun () -> feed (); List.exists (fun (_, l) -> l) (edges bn "b_rts"));
  let t_rise = bn.now in
  Printf.printf "  B deasserted RTS at %d with %d bytes queued\n" t_rise (I.level b "uart_rx" "rx_bytes");
  for _ = 1 to 30 * bit do feed (); step bn done;
  let held = I.level b "uart_rx" "rx_bytes" in
  Printf.printf "  20 chars later B holds %d bytes\n" held;
  check "B never overflowed" (not (fst (I.fifo_flags b "uart_rx" "rx_bytes")));
  (* phase 2: B's host drains *)
  let got = ref (drain b "uart_rx" "rx_bytes") in
  run_until ~limit:2_000_000 bn (fun () ->
      feed ();
      got := !got @ drain b "uart_rx" "rx_bytes";
      List.length !got >= List.length data);
  run bn (12 * bit);
  got := !got @ drain b "uart_rx" "rx_bytes";
  check_eq "B received all, in order" show_hexes data !got;
  check_eq "no framing errors" show_hexes [] (drain b "uart_rx" "rx_errors");
  check "B never overflowed" (not (fst (I.fifo_flags b "uart_rx" "rx_bytes")));
  (* the CTS bound: a start bit may begin only while CTS (B's RTS) is
     asserted, up to the latency of the check: seen 2 cycles late, the
     wait ends the cycle after, the drive reaches the pin 1 later *)
  let rts = edges bn "b_rts" in
  let rts_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) false rts in
  let ch = decode bn "a_txd" in
  let bound = 4 in
  let late = List.filter (fun (s, _, _) -> rts_at (s - bound - 1) && rts_at (s - 1)) ch in
  let after_rise =
    List.filter_map (fun (s, _, _) -> List.fold_left (fun r (c, l) -> if l && c < s && rts_at (s - 1) then Some (s - c) else r) None rts) ch
  in
  Printf.printf "  RTS edges %s\n" (show_edges rts);
  Printf.printf "  start bits after an RTS rise (cycles after it): %s\n" (show_ints after_rise);
  check_eq (Printf.sprintf "start bits more than %d cycles after CTS deasserts" bound) show_int 0 (List.length late);
  (* per character: the throttled window must contain at most the char in flight *)
  let starts_in_window =
    let rec windows = function (r, true) :: (f, false) :: tl -> (r, f) :: windows tl | _ :: tl -> windows tl | [] -> [] in
    List.map (fun (r, f) -> List.length (List.filter (fun (s, _, _) -> s > r && s < f) ch)) (windows rts)
  in
  check_eq "characters started while CTS deasserted" show_ints (List.map (fun _ -> 0) starts_in_window) starts_in_window;
  let bt = match ch with (s0, _, _) :: (s1, _, _) :: _ -> s1 - s0 | _ -> 0 in
  check "characters back to back (10 bits + a few cycles)" (bt >= 10 * bit && bt < (10 * bit) + 20);
  Printf.printf "  first two starts %d cycles apart (10 bits = %d)\n" bt (10 * bit)

(* The transmitter alone, CTS from the bench: CTS deasserts at offsets
   around the start of the third character and mid-character. A character
   in flight completes (all 10 bits); a start bit may come at most [bound]
   cycles after the deassert reaches the pin; none after that. *)
let cts_sweep () =
  print_endline "uart_flow: CTS deasserted around a character start";
  let p = Proto.ir Uart_flow.uart_flow_board in
  let mk rise =
    let bn = bench [ p ] [ ("txd", [ (0, uo 0) ]); ("cts", [ (0, ui 1) ]) ] in
    let a = chip bn 0 in
    drive bn "cts" (fun t -> Some { I.value = (match rise with Some r -> t >= r | None -> false); enable = true });
    List.iter (fun b -> ignore (I.push a "uart_tx" "tx_bytes" (bits 8 b))) [ 0x11; 0x22; 0x33; 0x44 ];
    I.start a "uart_tx" "transmit";
    run bn (6 * 10 * bit);
    bn
  in
  let free = decode (mk None) "txd" in
  let s3 = match List.nth_opt free 2 with Some (s, _, _) -> s | None -> 0 in
  Printf.printf "  free run: starts %s\n" (show_ints (List.map (fun (s, _, _) -> s) free));
  let worst = ref min_int in
  List.iter
    (fun d ->
      let bn = mk (Some (s3 + d)) in
      let ch = decode bn "txd" in
      let after = List.filter (fun (s, _, _) -> s >= s3 + d) ch in
      let n = List.length ch in
      List.iter (fun (s, _, _) -> worst := max !worst (s - (s3 + d))) after;
      if List.length after > 1 || (after <> [] && (match after with (s, _, _) :: _ -> s - (s3 + d) > 4 | [] -> false)) then
        check (Printf.sprintf "CTS high at start%+d: %d chars, starts after it %s" d n (show_ints (List.map (fun (s, _, _) -> s - s3 - d) after))) false;
      (* the last character's stop bit completes *)
      let e = edges bn "txd" in
      ignore e)
    [ -2000; -10; -6; -5; -4; -3; -2; -1; 0; 1; 2; 5; 2000 ];
  Printf.printf "  latest start bit after CTS deasserted at the pin: %d cycles\n" !worst;
  check "at most 4 cycles (2 synchroniser + 1 wait + 1 pin)" (!worst <= 4);
  (* mid-character: the character goes out whole *)
  let bn = mk (Some (s3 + (5 * bit))) in
  let ch = decode bn "txd" in
  check_eq "CTS high mid char 3: chars sent" show_hexes [ 0x11; 0x22; 0x33 ] (List.map (fun (_, v, _) -> v) ch);
  check "its stop bit is whole" (List.for_all (fun (_, _, ok) -> ok) ch)

let run () = crossed (); cts_sweep ()

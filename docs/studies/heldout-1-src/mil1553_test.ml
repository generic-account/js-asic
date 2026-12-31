(* 1553 bench: a bus controller and a monitor (DSL processes) and the RT on
   one chip, joined by a model bus: positive while an enabled transmitter
   drives high, negative while one drives low. *)
open Protodsl
open Dut
open Harness
module I = Interp

let c = I.create (Proto.ir Mil1553.bench_board)
let now = ref 0
let pos_log = Buffer.create 100000

(* bus state per cycle: 0 idle, 1 positive, 2 negative *)
let trace = ref []

let step () =
  let o = I.outputs c in
  let v i = o.(8 + i).I.value in
  let pos = (v 3 && v 2) || (v 1 && v 0) and neg = (v 3 && not (v 2)) || (v 1 && not (v 0)) in
  let wire = Array.map (fun x -> x.I.value) o in
  wire.(0) <- pos; wire.(2) <- pos; wire.(1) <- neg; wire.(3) <- neg;
  trace := (if pos then 1 else if neg then 2 else 0) :: !trace;
  ignore (I.step c wire);
  incr now

let run n = for _ = 1 to n do step () done

let cmd ~addr ~tr ~sa ~wc = (addr lsl 11) lor (tr lsl 10) lor (sa lsl 5) lor wc

let bc_send words =
  List.iter (fun (s, w) -> ignore (I.push c "bus_controller" "bc_words" (bits 17 ((if s then 1 lsl 16 else 0) lor w)))) words;
  I.write c "bus_controller" "bc_count" (bits 6 (List.length words));
  I.start c "bus_controller" "send_words"

(* sync starts: cycles where the bus leaves idle, or a 90-cycle level begins after the end of a word *)
let word_starts from =
  let t = Array.of_list (List.rev !trace) in
  let starts = ref [] in
  let i = ref from in
  while !i < Array.length t do
    if t.(!i) <> 0 && (!i = 0 || t.(!i - 1) = 0 || (match !starts with s :: _ -> !i - s = 1200 | [] -> false)) then (starts := !i :: !starts; i := !i + 1)
    else i := !i + 1
  done;
  List.rev !starts

let heard () = drain c "bus_monitor" "heard"
let rtw () = drain c "remote_terminal" "rx_words"

let run () =
  I.write c "remote_terminal" "rt_addr" (bits 5 5);
  I.write c "remote_terminal" "status_flags" (bits 5 0);
  I.write c "remote_terminal" "bit_word" (bits 16 0xB17B);
  I.write c "remote_terminal" "vector_word" (bits 16 0x0FEC);
  I.start c "remote_terminal" "serve";
  I.start c "bus_monitor" "monitor";
  run 50;
  print_endline "1553: BC->RT, 3 data words";
  let t0 = !now in
  let c1 = cmd ~addr:5 ~tr:0 ~sa:3 ~wc:3 in
  bc_send [ (true, c1); (false, 0x1234); (false, 0xFFFF); (false, 0x0001) ];
  run 7000;
  let starts = word_starts t0 in
  print_endline ("  word starts " ^ show_ints (List.map (fun s -> s - t0) starts));
  let t = Array.of_list (List.rev !trace) in
  let tr = ref [] in
  for i = t0 + 5040 to t0 + 6280 do if t.(i) <> t.(i - 1) then tr := Printf.sprintf "%d:%d" (i - t0) t.(i) :: !tr done;
  print_endline ("  status edges " ^ String.concat " " (List.rev !tr));
  print_endline ("  bus after the status: " ^ String.concat "" (List.init 20 (fun i -> string_of_int t.(t0 + 6245 + i))));
  let tags w = w in
  check_eq "rt got" show_hexes [ c1; 0x10000 lor 0x1234; 0x1FFFF; 0x10001 ] (List.map tags (rtw ()));
  let status = 5 lsl 11 in
  check_eq "monitor" show_hexes [ 0x30000 lor c1; 0x11234; 0x1FFFF; 0x10001; 0x30000 lor status ] (heard ());
  (match starts with
   | a :: b :: cc :: d :: e :: _ ->
       check "contiguous" (b - a = 1200 && cc - b = 1200 && d - cc = 1200);
       (* mid-parity of the last word (19.5 us in) to mid-sync of the status (1.5 us in) *)
       let resp = e + 90 - (d + 1170) in
       Printf.printf "  response time %d cycles = %.2f us\n" resp (float resp /. 60.);
       check "response 4..12 us" (resp >= 240 && resp <= 720)
   | _ -> check "5 words on the bus" false);
  print_endline "1553: RT->BC, 2 data words";
  ignore (I.push c "remote_terminal" "tx_words" (bits 16 0xCAFE));
  ignore (I.push c "remote_terminal" "tx_words" (bits 16 0x5A5A));
  let t1 = !now in
  let c2 = cmd ~addr:5 ~tr:1 ~sa:7 ~wc:2 in
  bc_send [ (true, c2) ];
  run 6000;
  let starts = word_starts t1 in
  print_endline ("  word starts " ^ show_ints (List.map (fun s -> s - t1) starts));
  check_eq "monitor" show_hexes [ 0x30000 lor c2; 0x30000 lor status; 0x1CAFE; 0x15A5A ] (heard ());
  check_eq "rt got" show_hexes [ c2 ] (rtw ());
  print_endline "1553: broadcast BC->RT 1 word (no status), then Transmit Status (mode 2): BCR set";
  let c3 = cmd ~addr:31 ~tr:0 ~sa:3 ~wc:1 in
  bc_send [ (true, c3); (false, 0x7777) ];
  run 4000;
  let c4 = cmd ~addr:5 ~tr:1 ~sa:0 ~wc:2 in
  bc_send [ (true, c4) ];
  run 3000;
  check_eq "monitor" show_hexes [ 0x30000 lor c3; 0x17777; 0x30000 lor c4; 0x30000 lor status lor 0x10 ] (heard ());
  print_endline "1553: Transmit Last Command (mode 18) and BIT word (mode 19)";
  bc_send [ (true, cmd ~addr:5 ~tr:1 ~sa:31 ~wc:18) ];
  run 4000;
  bc_send [ (true, cmd ~addr:5 ~tr:1 ~sa:0 ~wc:19) ];
  (* r5: 4000 -> 4500, room for a response time up to 12 us (the core RT's 8.5) *)
  run 4500;
  check_eq "monitor" show_hexes
    [ 0x30000 lor cmd ~addr:5 ~tr:1 ~sa:31 ~wc:18; 0x30000 lor status lor 0x10; 0x10000 lor c4;
      0x30000 lor cmd ~addr:5 ~tr:1 ~sa:0 ~wc:19; 0x30000 lor status; 0x1B17B ]
    (heard ());
  print_endline "1553: BC->RT 2 words announced, 1 sent: message error, no status; then mode 2 reports ME";
  bc_send [ (true, cmd ~addr:5 ~tr:0 ~sa:3 ~wc:2); (false, 0x4242) ];
  run 4000;
  bc_send [ (true, c4) ];
  run 3000;
  check_eq "monitor" show_hexes [ 0x30000 lor cmd ~addr:5 ~tr:0 ~sa:3 ~wc:2; 0x14242; 0x30000 lor c4; 0x30000 lor status lor 0x400 ] (heard ());
  ignore pos_log;
  ()

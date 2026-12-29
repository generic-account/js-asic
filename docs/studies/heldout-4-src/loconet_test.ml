(* LocoNet: two nodes (chips 0 and 1, the same program) on one
   open-collector wire with a pull-up, plus a behavioural third device on
   the wire (a sender written from the spec, and a collision injector).
   Checks values (messages, checksums, status) and pin timing against
   PE 1.0 (see loconet.ml): the 3600-cycle bit grid, the CSMA backoff
   from the last mark-going edge, the BREAK of at least 15 bit times, and
   the retry after it. Set E2E_OUT or H4_SHORT for the short bench (cases
   1 and 4). *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio
let bit = Loconet.bit
let bk = 26 * bit (* CD 20 bit times + priority 6 (PE 1.0 (mem): 2..20) *)
let short = Sys.getenv_opt "E2E_OUT" <> None || Sys.getenv_opt "H4_SHORT" <> None
let rxp = "loconet_rx" and txp = "loconet_tx"
let chk l = 0xFF lxor List.fold_left ( lxor ) 0 l

(* characters on the wire from cycle [from]: (start fall, byte, stop ok) *)
let decode bn from =
  let e = edges_from bn "ln" from in
  let level_at t = List.fold_left (fun v (c, l) -> if c <= t then l else v) true (edges bn "ln") in
  let rec go t acc =
    match List.find_opt (fun (c, l) -> c > t && not l) e with
    | None -> List.rev acc
    | Some (s, _) ->
        let b k = if level_at (s + (bit * k) + (bit / 2)) then 1 else 0 in
        let v = List.fold_left (fun a k -> a lor (b (k + 1) lsl k)) 0 (List.init 8 Fun.id) in
        let stop = b 9 = 1 in
        go (s + (bit * 9) + (bit / 2)) ((s, v, stop) :: acc)
  in
  go (from - 1) []

let bytes_of l = List.map (fun (_, v, _) -> v) l

(* the behavioural device: a queue of (cycle, level) it drives low/releases *)
type dev = { mutable plan : (int * bool) list; mutable low : bool; mutable armed : int; mutable inject_at : int; mutable s : int }

let dev () = { plan = []; low = false; armed = -1; inject_at = 0; s = -1 }

let uart_plan t0 bytes =
  List.concat
    (List.mapi
       (fun k c ->
         let bits = (false :: List.init 8 (fun i -> (c lsr i) land 1 = 1)) @ [ true ] in
         List.mapi (fun i v -> (t0 + (((k * 10) + i) * bit), not v)) bits)
       bytes)

let attach bn d =
  let lv () = match bn.last.(net bn "ln") with Some v -> v | None -> true in
  drive bn "ln" (fun now ->
      (match d.plan with (t, l) :: r when t <= now -> d.low <- l; d.plan <- r | _ -> ());
      (* collision injector: the first fall after [armed] is a start bit;
         pull bit [inject_at] of that character low *)
      if d.armed >= 0 && now >= d.armed && d.s < 0 && not (lv ()) then d.s <- now - 1;
      let inj = d.s >= 0 && now >= d.s + (d.inject_at * bit) && now < d.s + ((d.inject_at + 1) * bit) in
      if d.low || inj then Some { I.value = false; enable = true } else None)

(* low intervals of the wire from [from]: (fall, length) *)
let lows bn from =
  let rec go = function (t0, false) :: ((t1, true) :: _ as r) -> (t0, t1 - t0) :: go r | _ :: r -> go r | [] -> [] in
  go (edges_from bn "ln" from)

let run () =
  let p = Proto.ir Loconet.loconet_board in
  let bn = bench [ p; p ] [ ("ln", [ (0, uio 0); (1, uio 0) ]) ] in
  let a = chip bn 0 and b = chip bn 1 in
  let d = dev () in
  attach bn d;
  List.iter (fun c -> I.write c txp "backoff" (bits 20 bk); I.start c rxp "receive_loop"; I.start c txp "transmit") [ a; b ];
  let send c l = List.iter (fun v -> ignore (I.push c txp "tx_q" (bits 8 v))) l in
  let wait_done c n = run_until bn (fun () -> I.level c txp "tx_done" >= n) ~limit:3_000_000 in
  (* 1: a 4-byte message A -> B *)
  print_endline "loconet: OPC_SW_REQ A -> B";
  let t0 = bn.now in
  send a [ 0xB0; 0x01; 0x02 ];
  wait_done a 1;
  run bn (2 * bit);
  let w = decode bn t0 in
  check_eq "wire" show_hexes [ 0xB0; 0x01; 0x02; chk [ 0xB0; 0x01; 0x02 ] ] (bytes_of w);
  check_eq "check byte 0x4C" show_hex 0x4C (chk [ 0xB0; 0x01; 0x02 ]);
  check "stop bits" (List.for_all (fun (_, _, s) -> s) w);
  let s0 = match w with (s, _, _) :: _ -> s | [] -> 0 in
  check "characters back to back on the 3600-cycle grid" (List.for_all2 (fun (s, _, _) k -> s = s0 + (k * 10 * bit)) w (List.init (List.length w) Fun.id));
  check "every edge on the bit grid" (List.for_all (fun (t, _) -> (t - s0) mod bit = 0) (edges_from bn "ln" t0));
  Printf.printf "  first start bit at %d (backoff %d from reset: stable since cycle 0)\n" s0 bk;
  check "first start bit >= backoff after reset" (s0 >= bk);
  check_eq "A tx_done" show_ints [ 1 ] (drain a txp "tx_done");
  check_eq "B rx_data" show_hexes [ 0x01; 0x02 ] (drain b rxp "rx_data");
  check_eq "B rx_status (ok, 4 bytes, B0)" show_hexes [ 0x84B0 ] (drain b rxp "rx_status");
  check_eq "A heard its own message" show_hexes [ 0x01; 0x02; 0x84B0 ] (drain a rxp "rx_data" @ drain a rxp "rx_status");
  (* 4: collision *)
  print_endline "loconet: collision on A's opcode, BREAK, retry";
  run bn (40 * bit);
  let t1 = bn.now in
  d.armed <- t1;
  d.inject_at <- 5 (* d4 of 0xB0 = 1: the injector pulls it low *);
  send a [ 0xB0; 0x05; 0x20 ];
  wait_done a 2;
  run bn (2 * bit);
  let s = d.s in
  d.armed <- -1;
  d.s <- -1;
  check_eq "A tx_done: collision, then sent" show_ints [ 2; 1 ] (drain a txp "tx_done");
  (match lows bn t1 with
  | (l0, len0) :: _ ->
      (* start bit and d0..d3 are 0, d4 is the injected 0, then the BREAK:
         one low run from the start bit *)
      let brk = len0 - (5 * bit) in
      Printf.printf "  start bit at %d; low for %d cycles, %.2f bit times from the collision bit d4\n" l0 len0 (float brk /. float bit);
      check "the low run starts at the start bit" (l0 = s);
      (* the echo of d4 is read mid-bit (+3 cycles pin time); the BREAK starts there *)
      check "BREAK >= 15 bit times from the collision's read" (brk >= (bit / 2) + (15 * bit));
      (* the drive lands as the transfer releases tx, at the next bit's change (proto.mli Lines: End) *)
      check "BREAK = 15 bit times from the next bit boundary (+ <= 10 cycles)" (brk >= 16 * bit && brk <= (16 * bit) + 10);
      let brk_end = l0 + len0 in
      let retry = decode bn brk_end in
      (match retry with
      | (r, _, _) :: _ ->
          Printf.printf "  retry starts %d cycles (%.2f bit times) after the BREAK ends\n" (r - brk_end) (float (r - brk_end) /. float bit);
          check "retry >= backoff after the BREAK" (r - brk_end >= bk);
          check "retry within backoff + 40 cycles" (r - brk_end <= bk + 40)
      | [] -> check "a retry" false);
      check_eq "retry bytes" show_hexes [ 0xB0; 0x05; 0x20; chk [ 0xB0; 0x05; 0x20 ] ] (bytes_of retry)
  | [] -> check "low intervals" false);
  check_eq "B got only the retried message" show_hexes [ 0x05; 0x20 ] (drain b rxp "rx_data");
  check_eq "B rx_status" show_hexes [ 0x84B0 ] (drain b rxp "rx_status");
  check_eq "A heard only the retry" show_hexes [ 0x05; 0x20; 0x84B0 ] (drain a rxp "rx_data" @ drain a rxp "rx_status");
  if not short then begin
    (* 2: variable length *)
    print_endline "loconet: variable length (OPC_WR_SL_DATA, 14 bytes) B -> A";
    run bn (40 * bit);
    let m = [ 0xEF; 0x0E; 0x03; 0x33; 0x10; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00 ] in
    let msg = List.filteri (fun i _ -> i < 13) m in
    let t2 = bn.now in
    send b msg;
    wait_done b 1;
    run bn (2 * bit);
    check_eq "wire" show_hexes (msg @ [ chk msg ]) (bytes_of (decode bn t2));
    check_eq "B tx_done" show_ints [ 1 ] (drain b txp "tx_done");
    check_eq "A rx_data" show_hexes (List.tl (List.tl msg)) (drain a rxp "rx_data");
    check_eq "A rx_status (ok, 14, EF)" show_hexes [ 0x8EEF ] (drain a rxp "rx_status");
    check_eq "B heard it" show_ints [ 11; 1 ] [ List.length (drain b rxp "rx_data"); List.length (drain b rxp "rx_status") ];
    (* 3: CSMA deferral behind the behavioural sender, and a 2-byte message *)
    print_endline "loconet: A defers to a message on the wire (CSMA)";
    run bn (40 * bit);
    let t3 = bn.now + bit in
    d.plan <- uart_plan t3 [ 0x83; chk [ 0x83 ] ];
    run bn (3 * bit) (* the device's first character is on the wire *);
    send a [ 0x82 ];
    wait_done a 1;
    run bn (2 * bit);
    let w = decode bn t3 in
    check_eq "wire: OPC_GPON then A's OPC_GPOFF" show_hexes [ 0x83; 0x7C; 0x82; 0x7D ] (bytes_of w);
    (match w with
    | [ _; (s2, _, _); (s3, _, _); _ ] ->
        let mark_from = s2 + (9 * bit) (* the device's last stop bit starts *) in
        Printf.printf "  A starts %d cycles after the wire went mark (backoff %d)\n" (s3 - mark_from) bk;
        check "A waited the backoff (+ <= 40 cycles)" (s3 - mark_from >= bk && s3 - mark_from <= bk + 40)
    | _ -> check "4 characters" false);
    check_eq "no data bytes" show_hexes [] (drain a rxp "rx_data" @ drain b rxp "rx_data");
    check_eq "status: A and B got OPC_GPON and A's OPC_GPOFF" show_hexes [ 0x8283; 0x8282; 0x8283; 0x8282 ] (drain a rxp "rx_status" @ drain b rxp "rx_status");
    ignore (drain a txp "tx_done");
    (* 5: a bad check byte *)
    print_endline "loconet: a bad check byte";
    run bn (40 * bit);
    d.plan <- uart_plan (bn.now + bit) [ 0xB0; 0x01; 0x02; 0x00 ];
    run bn (45 * bit);
    check_eq "B rx_data" show_hexes [ 0x01; 0x02 ] (drain b rxp "rx_data");
    check_eq "B rx_status: bad, 4, B0" show_hexes [ 0x04B0 ] (drain b rxp "rx_status");
    check_eq "A too" show_hexes [ 0x01; 0x02; 0x04B0 ] (drain a rxp "rx_data" @ drain a rxp "rx_status")
  end

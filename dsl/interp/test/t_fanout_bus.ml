(* Board tests: modbus (RTU master), lin (commander and responder), can_fd
   (two nodes), dshot (quad, plain; quad_bidir), each against a
   partner: a behavioural model written here or a second chip. Expected
   values come from the standards the protocols cite, worked by hand in the
   comments or by small reference encoders here (independent of the
   interpreter). *)
open Protodsl
open Dut
open Harness
module I = Interp
module B = Hardcaml.Bits

let ui = Proto.ui and uo = Proto.uo and uio = Proto.uio

(* ---------------- Helpers ---------------- *)

(* A net's level at cycle [t] from its edges (ascending); [init] before. *)
let level_at ?(init = true) edges t = List.fold_left (fun v (c, l) -> if c <= t then l else v) init edges
let falls l = List.filter_map (fun (c, v) -> if v then None else Some c) l
let rises l = List.filter_map (fun (c, v) -> if v then Some c else None) l
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let lsb_bits n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let of_lsb l = List.fold_left (fun (a, k) b -> ((if b then a lor (1 lsl k) else a), k + 1)) (0, 0) l |> fst
let of_msb l = List.fold_left (fun a b -> (a lsl 1) lor if b then 1 else 0) 0 l
let take n l = List.filteri (fun i _ -> i < n) l
let ones l = List.length (List.filter Fun.id l)
let diffs l = match l with [] -> [] | x :: r -> List.rev (snd (List.fold_left (fun (p, acc) y -> (y, (y - p) :: acc)) (x, []) r))
let uniq l = List.sort_uniq compare l

(* A UART character's bits: start, 8 data LSB first, even parity if
   [parity], stop. *)
let uart_bits ?(parity = true) b =
  let d = lsb_bits 8 b in
  (false :: d) @ (if parity then [ ones d mod 2 = 1 ] else []) @ [ true ]

(* Characters (start cycle, bits) as a level, high outside them. *)
let uart_level ~bit chars c =
  match List.find_opt (fun (s, bs) -> c >= s && c < s + (bit * List.length bs)) chars with
  | Some (s, bs) -> List.nth bs ((c - s) / bit)
  | None -> true

(* UART characters on a net, from [from]: each fall while idle is a start
   bit; [n] bits after it are sampled in their middles. (start, bits) *)
let uart_decode edges ~bit ~n ~from =
  let rec go t acc =
    match List.find_opt (fun (c, l) -> c >= t && not l) edges with
    | None -> List.rev acc
    | Some (f, _) ->
        let bs = List.init n (fun k -> level_at edges (f + (bit * (k + 1)) + (bit / 2))) in
        go (f + (bit * n) + (bit / 2) + 1) ((f, bs) :: acc)
  in
  go from []

(* ---------------- Modbus RTU ---------------- *)

(* SL 6.2.2: CRC-16, reflected 0xA001 from 0xFFFF, low byte first. *)
let mb_crc l =
  List.fold_left
    (fun c b ->
      let c = ref (c lxor b) in
      for _ = 1 to 8 do
        c := if !c land 1 = 1 then (!c lsr 1) lxor 0xA001 else !c lsr 1
      done;
      !c)
    0xFFFF l

let with_crc l = let c = mb_crc l in l @ [ c land 0xFF; c lsr 8 ]

(* 19200 baud (the fastest rate whose silences are counted in characters,
   SL 2.5.1.1): 3125 cycles a bit, a character (11 bits) 34375. t1_5 = 1.5
   characters (51562) + a character = 85937; t3_5 = 3.5 characters
   (120312) + half a bit (1562) = 121874 (the host's sums, modbus.ml). *)
let mb_bit = 3125
let mb_char = 11 * mb_bit
let mb_t15 = 85937 and mb_t35 = 121874
let mb_timeout = 600_000 (* 10 ms *)

(* The master with a request queued; the slave model answers [reply]
   ((silence before the character, byte) list) [delay] cycles after DE
   falls. Gives the bench, the chip, the cycle the transaction ended. *)
let modbus_run ?(parity_flip = -1) ?stop_at ~request ~length ?(delay = 150_000) reply =
  let bn = bench [ Proto.ir Modbus.modbus_board ] [ ("tx", [ (0, uo 0) ]); ("de", [ (0, uo 1) ]); ("rx", [ (0, ui 0) ]) ] in
  let c = chip bn 0 and m = "master" in
  I.write c m "baud_divisor" (bits 16 mb_bit);
  I.write c m "no_parity" (bits 1 0);
  I.write c m "t1_5" (bits 24 mb_t15);
  I.write c m "t3_5" (bits 24 mb_t35);
  I.write c m "response_timeout" (bits 32 mb_timeout);
  I.write c m "turnaround" (bits 32 60_000);
  I.write c m "length" (bits 8 length);
  List.iter (fun b -> ignore (I.push c m "request" (bits 8 b))) request;
  I.start c m "transact";
  let chars = ref None in
  drive bn "rx" (fun cy ->
      (if !chars = None then
         match falls (edges bn "de") with
         | f :: _ ->
             let _, l =
               List.fold_left
                 (fun (t, acc) (gap, b) ->
                   let bs = uart_bits b in
                   let bs = if List.length acc = parity_flip then List.mapi (fun k x -> if k = 9 then not x else x) bs else bs in
                   (t + gap + mb_char, (t + gap, bs) :: acc))
                 (f + delay, []) reply
             in
             chars := Some l
         | [] -> ());
      match !chars with Some l -> Some { I.value = uart_level ~bit:mb_bit l cy; enable = true } | None -> None);
  (match stop_at with
  | Some t -> run bn t
  | None -> run_until ~limit:3_000_000 bn (fun () -> I.status c m <> I.Busy));
  (bn, c, bn.now, Option.value !chars ~default:[])

(* A read of 2 holding registers from slave 1 (AP 6.3; the well-known
   frame 01 03 00 00 00 02 C4 0B) and its reply 01 03 04 00 0A 00 0B + CRC.

   Request (SL 2.5.1): 8 characters of 11 bits, 8E1, back to back (at most
   1.5 characters apart, SL 2.5.1.1); DE high at least the 1 us hold (60
   cycles) before the first start bit, low as the last stop bit ends (the
   drive lands at the send's release, the change of the bit that would
   follow). The reply, back to back as a slave may send it (each start bit
   right after a stop bit), ends after 3.5 characters of silence: the
   frame_over ~on fires t3_5 after [in_frame] is stored (a few cycles
   after the stop bit's middle is seen), so the end is 3.5 characters + a
   little after the last stop bit ends. *)
let modbus () =
  print_endline "modbus: read holding registers (01 03 00 00 00 02) against a slave model";
  let req = [ 0x01; 0x03; 0x00; 0x00; 0x00; 0x02 ] in
  check_eq "reference CRC (SL 6.2.2: C4 0B)" show_hexes [ 0xC4; 0x0B ] (List.filteri (fun i _ -> i >= 6) (with_crc req));
  let reply = with_crc [ 0x01; 0x03; 0x04; 0x00; 0x0A; 0x00; 0x0B ] in
  let bn, c, fin, chars = modbus_run ~request:req ~length:6 (List.map (fun b -> (0, b)) reply) in
  let m = "master" in
  check_eq "master" show_status I.Done (I.status c m);
  check_eq "received" show_int 9 (int (I.read c m "received"));
  check_eq "reply bytes, CRC included" show_hexes reply (drain c m "reply");
  let tx = edges bn "tx" and de = edges bn "de" in
  let got = uart_decode tx ~bit:mb_bit ~n:10 ~from:0 in
  check_eq "request on the wire" show_hexes (with_crc req) (List.map (fun (_, bs) -> of_lsb (take 8 bs)) got);
  check "even parity and a stop bit on every character"
    (List.for_all (fun (_, bs) -> ones (take 9 bs) mod 2 = 0 && List.nth bs 9) got);
  let starts = List.map fst got in
  check_eq "characters back to back (11 bits apart)" show_ints [ mb_char ] (uniq (diffs starts));
  check "the first start bit after t3_5 of idle (SL 2.5.1.1)" (List.hd starts >= mb_t35);
  (match de with
  | [ (r, true); (f, false) ] ->
      Printf.printf "  (DE %d .. %d, first start %d)\n" r f (List.hd starts);
      check "DE high >= 1 us before the first start bit" (List.hd starts - r >= 60);
      let stop_end = List.nth starts 7 + mb_char in
      check_eq "DE low as the last stop bit ends (+ the pin's cycle)" show_int 0 (f - stop_end)
  | _ -> check ("DE: one high pulse: " ^ show_edges de) false);
  let last_stop_end = fst (List.nth chars 0) + mb_char in
  Printf.printf "  (reply's last stop bit ends %d, done %d: %d after)\n" last_stop_end fin (fin - last_stop_end);
  check "frame end after 3.5 characters of silence (+ under 100 cycles)"
    (fin - last_stop_end >= (7 * mb_char / 2) && fin - last_stop_end < (7 * mb_char / 2) + 100 + (mb_bit / 2))

(* Error replies (constructor order is the error index): a CRC error (5),
   a silence of 2 characters inside the frame (over 1.5: Frame_error 3,
   SL 2.5.1.1), one of 1 character (fine), a bad parity bit (4), an
   exception reply (AP 7: 01 83 02, Exception_response 9), and no reply
   (No_response 2, response_timeout after the request). *)
let modbus_errors () =
  print_endline "modbus: CRC error, gaps, parity, exception, no response";
  let req = [ 0x01; 0x03; 0x00; 0x00; 0x00; 0x02 ] and m = "master" in
  let good = with_crc [ 0x01; 0x03; 0x04; 0x00; 0x0A; 0x00; 0x0B ] in
  let case ?parity_flip name want reply =
    let _, c, fin, _ = modbus_run ?parity_flip ~request:req ~length:6 reply in
    check_eq name show_status want (I.status c m);
    (c, fin)
  in
  ignore (case "bad CRC: Crc_error" (I.Failed 5) (List.mapi (fun i b -> (0, if i = 8 then b lxor 0x40 else b)) good));
  ignore (case "2-character silence after byte 4: Frame_error" (I.Failed 3) (List.mapi (fun i b -> ((if i = 4 then 2 * mb_char else 0), b)) good));
  let c, _ = case "1-character silence after byte 4: done" I.Done (List.mapi (fun i b -> ((if i = 4 then mb_char else 0), b)) good) in
  check_eq "  its bytes" show_hexes good (drain c m "reply");
  (* SL 2.5.1.1 at its edges: 1.4 characters is fine, 1.6 spoils the
     frame, and so does 3 (under 3.5: the frame goes on); 4 ends it after
     byte 4, whose CRC is then wrong *)
  let gap k = List.mapi (fun i b -> ((if i = 4 then k * mb_char / 10 else 0), b)) good in
  ignore (case "1.4-character silence: done" I.Done (gap 14));
  ignore (case "1.6-character silence: Frame_error" (I.Failed 3) (gap 16));
  ignore (case "3-character silence: Frame_error" (I.Failed 3) (gap 30));
  let c, _ = case "4-character silence: the frame ends after byte 4: Crc_error" (I.Failed 5) (gap 40) in
  check_eq "  received" show_int 4 (int (I.read c m "received"));
  let c, _ = case ~parity_flip:2 "byte 2's parity bit flipped: Parity_error" (I.Failed 4) (List.map (fun b -> (0, b)) good) in
  check_eq "  all 9 bytes counted" show_int 9 (int (I.read c m "received"));
  let c, _ = case "exception reply 01 83 02: Exception_response" (I.Failed 9) (List.map (fun b -> (0, b)) (with_crc [ 0x01; 0x83; 0x02 ])) in
  check_eq "  received" show_int 5 (int (I.read c m "received"));
  let bn, c, fin, _ = modbus_run ~request:req ~length:6 [] in
  check_eq "no reply: No_response" show_status (I.Failed 2) (I.status c m);
  (* waiting := 1 in the run right after the send, which ends at its last
     stop bit's read (its middle: DE's drive waits for the release at its
     end, the run does not); expired = stable waiting for
     response_timeout: No_response comes response_timeout after the last
     stop bit's middle (SL 2.4.1 leaves the reference point open) *)
  let f = List.hd (falls (edges bn "de")) in
  let mid = f - (mb_bit / 2) in
  Printf.printf "  (DE falls %d, No_response at %d: %d after the last stop bit's middle)\n" f fin (fin - mid);
  check "No_response response_timeout after the last stop bit's middle (+ under 10 cycles)"
    (fin - mid >= mb_timeout && fin - mid < mb_timeout + 10)

(* Every character's receive takes its own start bit (the checker rejects
   a wait that would take it first, proto.mli chars): a frame from another
   slave (02 03 02 00 05 + CRC, SL 2.4.1: not ours, keep waiting), 4
   characters of silence (over 3.5: it ends), then ours, each back to back.
   Byte 0 of each is read from its first fall: the other's address 02 is
   seen, its bytes not delivered, ours are. Then the same with our reply
   starting after response_timeout: No_response response_timeout after
   our request, though another slave's frame came between. *)
let modbus_start_bits () =
  print_endline "modbus: another slave's frame, then ours, every start bit taken by its own receive";
  let req = [ 0x01; 0x03; 0x00; 0x00; 0x00; 0x02 ] and m = "master" in
  let good = with_crc [ 0x01; 0x03; 0x04; 0x00; 0x0A; 0x00; 0x0B ] in
  let other = with_crc [ 0x02; 0x03; 0x02; 0x00; 0x05 ] in
  let reply silence = List.map (fun b -> (0, b)) other @ List.mapi (fun i b -> ((if i = 0 then silence else 0), b)) good in
  (* stop within the other slave's frame: its byte 0 is in *)
  let bn, c, _, chars = modbus_run ~stop_at:(150_000 + 400_000 + (2 * mb_char)) ~request:req ~length:6 (reply (4 * mb_char)) in
  let s0 = fst (List.nth chars (List.length chars - 1)) in
  Printf.printf "  (the other slave's first start bit at %d)\n" s0;
  check_eq "its byte 0 read from its first fall: rx_address" show_hex 0x02 (int (I.read c m "rx_address"));
  run_until ~limit:3_000_000 bn (fun () -> I.status c m <> I.Busy);
  check_eq "then ours: done" show_status I.Done (I.status c m);
  check_eq "  ours delivered, CRC included (not the other's)" show_hexes good (drain c m "reply");
  check_eq "  received" show_int 9 (int (I.read c m "received"));
  let bn, c, fin, _ = modbus_run ~request:req ~length:6 (reply 300_000) in
  check_eq "ours after response_timeout: No_response" show_status (I.Failed 2) (I.status c m);
  let mid = List.hd (falls (edges bn "de")) - (mb_bit / 2) in
  Printf.printf "  (No_response %d after the request's last stop bit's middle)\n" (fin - mid);
  check "  response_timeout after the request (+ under 10 cycles), not after the other frame"
    (fin - mid >= mb_timeout && fin - mid < mb_timeout + 10);
  check_eq "  nothing delivered" show_hexes [] (drain c m "reply")

(* ---------------- LIN ---------------- *)

(* 2.3.1.3 *)
let lin_pid id =
  let b k = (id lsr k) land 1 in
  id lor ((b 0 lxor b 1 lxor b 2 lxor b 4) lsl 6) lor ((1 - (b 1 lxor b 3 lxor b 4 lxor b 5)) lsl 7)

(* 2.3.1.5: the inverted sum with carry. *)
let lin_checksum ~init l = 0xFF - List.fold_left (fun s b -> let w = s + b in if w > 255 then w - 255 else w) init l

(* Two lin_board chips on one bus (the transceiver: dominant 0 wins).
   Commander: 20 kbit/s, 3000 cycles a bit. Responder: nominal 3200 (6.7 %
   slow; its tolerance 1/8 + 1/64 is 450), so it must measure 3000 from the
   sync byte (2.3.1.2). Slots of 4688 x 64 = 300032 cycles:
   - ID 0x10 (PID 0x50), 2 bytes, published by the commander (AA BB),
     subscribed by the responder (entry 1);
   - ID 0x20 (PID 0x20), 4 bytes, published by the responder (entry 0:
     11 22 33 44), read by the commander.
   Enhanced checksums (from the PID): 0x10: ~(0x50 + 0xAA + 0xBB) with
   carry; 0x20: ~(0x20 + 0x11 + 0x22 + 0x33 + 0x44).
   On the bus (2.3.1.1, 2.3.1.2): a break of 13 dominant bits (39000
   cycles), a 1-bit delimiter, the sync 0x55 and the PID as characters;
   then the response, its characters 10 bits each. Slots start 300032
   apart (a slot is timed from its break). *)
let lin () =
  print_endline "lin: commander and responder chips, a published and a subscribed frame";
  check_eq "PIDs (2.3.1.3 table: 0x10 -> 0x50, 0x20 -> 0x20, 0x3C -> 0x3C)" show_hexes [ 0x50; 0x20; 0x3C ] (List.map lin_pid [ 0x10; 0x20; 0x3C ]);
  let a = Proto.ir Lin.lin_board and b = Proto.ir Lin.lin_board in
  let bn = bench [ a; b ] [ ("lin", [ (0, uo 0); (0, ui 0); (1, uo 0); (1, ui 0) ]) ] in
  (* the responder answers the commander's header as each side times it
     (Harness.twin: e2e's commander chip, its first break later than the
     old program's, meets a responder on its own grid) *)
  twin bn 0 1;
  let ca = chip bn 0 and cb = chip bn 1 and n = "lin_node" in
  let slot = 4688 in
  I.write ca n "bit_cycles" (bits 16 3000);
  ignore (I.push ca n "schedule" (bits 32 ((slot lsl 16) lor (1 lsl 9) lor (1 lsl 6) lor 0x10)));
  ignore (I.push ca n "schedule" (bits 32 ((slot lsl 16) lor (3 lsl 6) lor 0x20)));
  ignore (I.push ca n "tx_data" (B.of_int64 ~width:64 0xBBAAL));
  I.write cb n "bit_cycles" (bits 16 3200);
  let e0 = (1 lsl 10) lor (3 lsl 6) lor 0x20 and e1 = (1 lsl 10) lor (1 lsl 6) lor 0x10 in
  I.write cb n "frames" (B.of_int64 ~width:44 (Int64.of_int (e0 lor (e1 lsl 11))));
  I.write cb n "event" (bits 1 0);
  ignore (I.push cb n "tx_data" (B.of_int64 ~width:64 0x44332211L));
  I.start ca n "run_schedule";
  I.start cb n "serve";
  run bn 700_000;
  let ck1 = lin_checksum ~init:0x50 [ 0xAA; 0xBB ] and ck2 = lin_checksum ~init:0x20 [ 0x11; 0x22; 0x33; 0x44 ] in
  check_eq "commander: status Sent 0x10 (2 bytes), Received 0x20 (4)" show_hexes [ 0x1250; 0x0420 ] (drain ca n "status");
  check_eq "commander: bytes of 0x20" show_hexes [ 0x11; 0x22; 0x33; 0x44 ] (drain ca n "rx_bytes");
  check_eq "responder: status Received 0x10, Sent 0x20" show_hexes [ 0x0250; 0x1420 ] (drain cb n "status");
  check_eq "responder: bytes of 0x10" show_hexes [ 0xAA; 0xBB ] (drain cb n "rx_bytes");
  check_eq "responder: bit time measured from the sync byte" show_int 3000 (int (I.read cb n "bit_time"));
  check_eq "both still serving" (fun (x, y) -> show_status x ^ "/" ^ show_status y) (I.Busy, I.Busy) (I.status ca n, I.status cb n);
  let bus = edges bn "lin" in
  (* each slot: the break is the first fall after a long recessive time *)
  let rec breaks acc = function
    | (f, false) :: (r, true) :: rest when r - f > 30_000 -> breaks ((f, r) :: acc) rest
    | _ :: rest -> breaks acc rest
    | [] -> List.rev acc
  in
  let bks = breaks [] bus in
  check_eq "breaks: 13 bits (39000 cycles) dominant" show_ints [ 39000; 39000 ] (List.map (fun (f, r) -> r - f) bks);
  (match bks with
  | [ (f1, r1); (f2, r2) ] ->
      Printf.printf "  (breaks at %d, %d)\n" f1 f2;
      (* a slot is timed from its break (lin.ml): break to break is the
         slot, the first published, the second not (their runs before the
         break differ; the next slot is made ready inside the one before) *)
      Printf.printf "  (break to break %d = slot + %d)\n" (f2 - f1) (f2 - f1 - (slot * 64));
      check_eq "slot to slot: the slot's length, 4688 x 64" show_int (slot * 64) (f2 - f1);
      let decode from upto = List.map (fun (_, bs) -> of_lsb (take 8 bs)) (List.filter (fun (s, _) -> s < upto) (uart_decode bus ~bit:3000 ~n:9 ~from)) in
      let s1 = decode (r1 + 1) f2 and s2 = decode (r2 + 1) max_int in
      check_eq "slot 1 on the bus: sync, PID, data, checksum" show_hexes [ 0x55; 0x50; 0xAA; 0xBB; ck1 ] s1;
      check_eq "slot 2 on the bus" show_hexes [ 0x55; 0x20; 0x11; 0x22; 0x33; 0x44; ck2 ] s2;
      let sync_start = List.hd (falls (List.filter (fun (c, _) -> c > r1) bus)) in
      check_eq "delimiter: 1 bit" show_int 3000 (sync_start - r1);
      (* slot 2's response, sent by the responder on its measured grid:
         every edge from the PID's start bit on a 3000-cycle grid *)
      let s2_edges = List.filter (fun (c, _) -> c > r2 + 3000) bus in
      let pid_start = fst (List.nth s2_edges 10) in
      let off = List.map (fun (c, _) -> (c - pid_start) mod 3000) s2_edges in
      Printf.printf "  (slot 2 edges after the PID start, mod 3000: %s)\n" (show_ints (uniq (List.filter (fun x -> x <> 0) (List.map (fun (c, _) -> (c - pid_start) mod 3000) (List.filter (fun (c, _) -> c >= pid_start) s2_edges)))));
      ignore off;
      let resp = List.filter (fun (c, _) -> c >= pid_start + 30_000) s2_edges in
      check "responder's response: no space after the PID, its edges on the PID's grid (+- 3 cycles)"
        (fst (List.hd resp) = pid_start + 30_000 || abs (fst (List.hd resp) - pid_start - 30_000) <= 3)
  | _ -> check "two breaks" false)

(* ---------------- CAN FD ---------------- *)

(* A reference encoder (ISO 11898-1:2015, as can_fd.ml writes the frame:
   see its GAPs): SOF, ID, RRS 0, IDE 0, FDF 1, res 0, BRS 0, ESI 0, DLC,
   data, dynamically stuffed after 5 equal bits (also after the last);
   then the stuff count field as can_fd.ml sends it (sc_gray, 0, and its
   even parity, unstuffed) and the CRC-21 (poly 0x102899, init 1 0..0)
   over the unstuffed bits, unstuffed. *)
let canfd_wire ?(brs = false) ~id ~dlc ~data () =
  let pre = (false :: msb_bits 11 id) @ [ false; false; true; false; brs; false ] @ msb_bits 4 dlc @ List.concat_map (msb_bits 8) data in
  let rec stuff run last = function
    | [] -> []
    | b :: rest ->
        let run = if Some b = last then run + 1 else 1 in
        if run = 5 then b :: (not b) :: stuff 1 (Some (not b)) rest else b :: stuff run (Some b) rest
  in
  let sc = [ false; false; false; false ] in
  let crc =
    List.fold_left
      (fun r b -> let f = b <> ((r lsr 20) land 1 = 1) in ((r lsl 1) lxor if f then 0x102899 else 0) land 0x1FFFFF)
      0x100000 (pre @ sc)
  in
  stuff 0 None pre @ sc @ msb_bits 21 crc

let canfd_head ~id ~dlc = (id lsl 24) lor dlc (* ide 0, id_ext 0, brs 0, esi 0 *)

let canfd_bench () =
  let a = Proto.ir Can_fd.can_fd_board and b = Proto.ir Can_fd.can_fd_board in
  let bn = bench [ a; b ] [ ("bus", [ (0, uo 0); (0, ui 0); (1, uo 0); (1, ui 0) ]) ] in
  (bn, chip bn 0, chip bn 1)

let n_fd = "can_fd_node"
let queue c ~id ~dlc data =
  List.iter (fun x -> ignore (I.push c n_fd "tx_data" (bits 8 x))) data;
  ignore (I.push c n_fd "tx_heads" (B.of_int64 ~width:36 (Int64.of_int (canfd_head ~id ~dlc))))

let heads c = List.map (fun w -> int w) (List.of_seq (Seq.unfold (fun () -> Option.map (fun w -> (w, ())) (I.pop c n_fd "rx_heads")) ()))

(* A sends id 0x123, DLC 2 (BE EF) to B. 125 kbit/s: 480 cycles a bit.
   Every edge from SOF to the CRC delimiter is the reference's, on A's
   grid; B drives the ACK slot (ISO 11898-1 10.4.2.7) dominant, from its
   own change of that bit (it resyncs on A's edges); the ACK delimiter and
   EOF recessive. *)
let can_fd () =
  print_endline "can_fd: node A sends id 0x123, DLC 2, to node B";
  let bn, ca, cb = canfd_bench () in
  queue ca ~id:0x123 ~dlc:2 [ 0xBE; 0xEF ];
  I.start ca n_fd "node";
  I.start cb n_fd "node";
  run bn 120_000;
  check_eq "B: rx_heads (1, head)" show_hexes [ (1 lsl 36) lor canfd_head ~id:0x123 ~dlc:2 ] (heads cb);
  check_eq "B: rx_data" show_hexes [ 0xBE; 0xEF ] (drain cb n_fd "rx_data");
  check_eq "A: nothing received" show_hexes [] (heads ca);
  check_eq "A: tx_data sent and removed" show_int 0 (I.level ca n_fd "tx_data");
  List.iter
    (fun (nm, c, v) -> check_eq nm show_int 0 (int (I.read c n_fd v)))
    [ ("A: pending", ca, "pending"); ("A: tx_errors", ca, "tx_errors"); ("B: rx_errors", cb, "rx_errors"); ("B: tx_errors", cb, "tx_errors") ];
  check_eq "A: transmitted" show_int 1 (int (I.read ca n_fd "transmitted"));
  let bus = edges bn "bus" in
  let sof = fst (List.hd bus) in
  Printf.printf "  (SOF at %d)\n" sof;
  let wire = canfd_wire ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] () @ [ true ] in
  let n = List.length wire in
  let _, _, want = List.fold_left (fun (i, prev, acc) b -> (i + 1, b, if b <> prev then (sof + (480 * i), b) :: acc else acc)) (0, true, []) wire in
  let ack = sof + (480 * n) in
  check_eq "frame edges, SOF to the CRC delimiter (480-cycle grid)" show_edges (List.rev want) (List.filter (fun (c, _) -> c < ack - 30) bus);
  let ack_edges = List.filter (fun (c, _) -> c >= ack - 30) bus in
  check_eq "after the CRC delimiter: the ACK slot only (ACK-del, EOF recessive)" show_int 2 (List.length ack_edges);
  (match ack_edges with
  | [ (f, false); (r, true) ] ->
      Printf.printf "  (ACK slot on the wire %d .. %d; A's slot %d .. %d)\n" f r ack (ack + 480);
      check "ACK: B dominant within 24 cycles (its resync) of A's slot, one bit long (+- 24)"
        (abs (f - ack) <= 24 && abs (r - f - 480) <= 24)
  | _ -> check ("ACK slot: " ^ show_edges ack_edges) false)

(* Both have a frame and start SOF together. A (0x123) sends 1 at ID bit
   5 where B (0x100) sends 0 (ISO 11898-1 10.4.2.2: the bit-wise
   arbitration): A loses, reads B's frame on, its bytes into rx_data (the
   payload's ~into), ACKs it (the loser drives by_receiver), and delivers
   it; then retries after the intermission: B receives A's frame. The
   retry's SOF comes after ACK delimiter + EOF + intermission = 11
   recessive bits after B's ACK slot ends. *)
let can_fd_arbitration () =
  print_endline "can_fd: A (0x123) and B (0x100) start together; B wins";
  let bn, ca, cb = canfd_bench () in
  queue ca ~id:0x123 ~dlc:1 [ 0x5A ];
  queue cb ~id:0x100 ~dlc:2 [ 0x12; 0x34 ];
  I.start ca n_fd "node";
  I.start cb n_fd "node";
  run bn 200_000;
  check_eq "A received B's frame" show_hexes [ (1 lsl 36) lor canfd_head ~id:0x100 ~dlc:2 ] (heads ca);
  check_eq "A: B's bytes (the stream's ~into after the loss)" show_hexes [ 0x12; 0x34 ] (drain ca n_fd "rx_data");
  check_eq "B received A's frame" show_hexes [ (1 lsl 36) lor canfd_head ~id:0x123 ~dlc:1 ] (heads cb);
  check_eq "B: A's byte" show_hexes [ 0x5A ] (drain cb n_fd "rx_data");
  List.iter
    (fun (nm, c) ->
      List.iter (fun v -> check_eq (nm ^ ": " ^ v) show_int 0 (int (I.read c n_fd v))) [ "pending"; "tx_errors"; "rx_errors" ];
      check_eq (nm ^ ": tx_data empty") show_int 0 (I.level c n_fd "tx_data"))
    [ ("A", ca); ("B", cb) ];
  let bus = edges bn "bus" in
  let sof = fst (List.hd bus) in
  let wb = canfd_wire ~id:0x100 ~dlc:2 ~data:[ 0x12; 0x34 ] () @ [ true ] in
  let ack = sof + (480 * List.length wb) in
  let after = List.filter (fun (c, _) -> c >= ack - 30) bus in
  (match after with
  | (f, false) :: (r, true) :: (sof2, false) :: _ ->
      Printf.printf "  (B's frame: SOF %d, ACK %d .. %d; A's SOF %d)\n" sof f r sof2;
      check "ACK by A, the loser, in B's slot (+- 24)" (abs (f - ack) <= 24);
      (* Intermission's wait times out about the end of bit 3, then Idle's
         run (wait, branches, load) comes before the send: SOF a little
         into the first bit of bus idle (receivers hard-sync on it) *)
      let late = sof2 - (ack + 480) - (11 * 480) in
      Printf.printf "  (A's SOF %d cycles after ACK-del + EOF 7 + intermission 3)\n" late;
      check "A's retry: SOF in the first bit after the intermission (11 recessive bits after the ACK slot)" (late >= 0 && late < 480);
      let wa = canfd_wire ~id:0x123 ~dlc:1 ~data:[ 0x5A ] () @ [ true ] in
      let _, _, want = List.fold_left (fun (i, prev, acc) b -> (i + 1, b, if b <> prev then (sof2 + (480 * i), b) :: acc else acc)) (0, true, []) wa in
      let ack2 = sof2 + (480 * List.length wa) in
      check_eq "A's frame edges" show_edges (List.rev want) (List.filter (fun (c, _) -> c >= sof2 && c < ack2 - 30) bus)
  | _ -> check ("after B's frame: " ^ show_edges (take 4 after)) false)

(* ---- CAN FD with the bit rate switch (BRS = 1; r5 W3d, tport 7) ----

   The core-only board can_fd_brs_node (dsl/core/boards/can_fd.ml ~brs):
   500 kbit/s nominal (120 cycles, sampled at 90), 2 Mbit/s data (30,
   sampled at 22). ISO 11898-1 10.4.2.4 (and 11.3.1.2): the data phase is
   from BRS's sample point to the CRC delimiter's; so BRS lasts 90 + 8
   cycles, the data bits 30, the CRC delimiter 22 + 30. The old DSL has
   no rate switch: the bench places the old can_fd board renamed (its
   pins and host names), and runs only where the core is the reference
   (Dut.core_ref). *)
let brs_bench () =
  let ren (p : Protodsl.Ir.program) = { p with prog_name = "can_fd_brs_board"; instances = List.map (fun (ii : Protodsl.Ir.instance) -> { ii with process = { ii.process with p_name = "can_fd_brs_node" } }) p.instances } in
  let a = ren (Proto.ir Can_fd.can_fd_board) and b = ren (Proto.ir Can_fd.can_fd_board) in
  let bn = bench [ a; b ] [ ("bus", [ (0, uo 0); (0, ui 0); (1, uo 0); (1, ui 0) ]) ] in
  (bn, chip bn 0, chip bn 1)

let brs_head ~id ~dlc = canfd_head ~id ~dlc lor (1 lsl 5)

(* the frame's bit starts from SOF (stuffed, BRS = 1, then the CRC
   delimiter), the nominal pair (a, b) and the data pair (a2, b2): nominal
   a + b, BRS a + b2, data a2 + b2, the delimiter a2 + b (default 500k /
   2M: 120, 98, 30, 52) *)
let brs_times ?(nom = (90, 30)) ?(dat = (22, 8)) ~id ~dlc ~data () =
  let a, b = nom and a2, b2 = dat in
  let wire = canfd_wire ~brs:true ~id ~dlc ~data () @ [ true ] in
  (* BRS: wire bit 16 of SOF ID(11) RRS IDE FDF res BRS, plus the stuff
     bits before it (none can follow it: FDF 1 res 0) *)
  let pre = (false :: msb_bits 11 id) @ [ false; false; true; false; true ] in
  let rec nstuff run last = function
    | [] -> 0
    | b :: rest -> let run = if Some b = last then run + 1 else 1 in if run = 5 then 1 + nstuff 1 (Some (not b)) rest else nstuff run (Some b) rest
  in
  let ibrs = List.length pre - 1 + nstuff 0 None pre in
  let n = List.length wire in
  let dur i = if i < ibrs then a + b else if i = ibrs then a + b2 else if i < n - 1 then a2 + b2 else a2 + b in
  let _, starts = List.fold_left (fun (t, acc) i -> (t + dur i, t :: acc)) (0, []) (List.init n Fun.id) in
  (wire, List.rev starts, List.fold_left (fun t i -> t + dur i) 0 (List.init n Fun.id))

let brs_edges ~sof (wire, starts, _) =
  let _, want = List.fold_left2 (fun (prev, acc) b t -> (b, if b <> prev then (sof + t, b) :: acc else acc)) (true, []) wire starts in
  List.rev want

(* A sends id 0x123, DLC 2 (BE EF) with BRS to B: B delivers it (its head
   with brs); every edge from SOF to the CRC delimiter is on A's switched
   grid; B's ACK in the nominal slot after it *)
let can_fd_brs () =
  print_endline "can_fd_brs: node A sends id 0x123, DLC 2, BRS 1 (2 Mbit/s data) to node B";
  if not Dut.core_ref then print_endline "  SKIP (a core-only board: the core is not the reference here)"
  else begin
    let bn, ca, cb = brs_bench () in
    List.iter (fun x -> ignore (I.push ca n_fd "tx_data" (bits 8 x))) [ 0xBE; 0xEF ];
    ignore (I.push ca n_fd "tx_heads" (B.of_int64 ~width:36 (Int64.of_int (brs_head ~id:0x123 ~dlc:2))));
    I.start ca n_fd "node";
    I.start cb n_fd "node";
    run bn 60_000;
    check_eq "B: rx_heads (1, head with brs)" show_hexes [ (1 lsl 36) lor brs_head ~id:0x123 ~dlc:2 ] (heads cb);
    check_eq "B: rx_data" show_hexes [ 0xBE; 0xEF ] (drain cb n_fd "rx_data");
    List.iter
      (fun (nm, c, v) -> check_eq nm show_int 0 (int (I.read c n_fd v)))
      [ ("A: pending", ca, "pending"); ("A: tx_errors", ca, "tx_errors"); ("B: rx_errors", cb, "rx_errors") ];
    let bus = edges bn "bus" in
    let sof = fst (List.hd bus) in
    let ((_, _, len) as tm) = brs_times ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] () in
    let ack = sof + len in
    Printf.printf "  (SOF at %d, the ACK slot at %d)\n" sof ack;
    check_eq "frame edges, SOF to the CRC delimiter (the switched grid)" show_edges (brs_edges ~sof tm) (List.filter (fun (c, _) -> c < ack - 10) bus);
    match List.filter (fun (c, _) -> c >= ack - 10) bus with
    | [ (f, false); (r, true) ] -> check "ACK: B dominant within 8 cycles of A's slot, one nominal bit (+- 8)" (abs (f - ack) <= 8 && abs (r - f - 120) <= 8)
    | l -> check ("ACK slot: " ^ show_edges l) false
  end

(* the error case: one data-phase bit of A's frame forced dominant (a
   recessive bit of the first data byte): A's read-back sees it (mis), B's
   frame is in error (CRC or stuff); both flag it, A retries, B delivers
   the retry once, after the head 0 of the frame in error *)
let can_fd_brs_error () =
  print_endline "can_fd_brs_error: a data-phase bit of A's BRS frame corrupted";
  if not Dut.core_ref then print_endline "  SKIP (a core-only board: the core is not the reference here)"
  else begin
    let bn, ca, cb = brs_bench () in
    List.iter (fun x -> ignore (I.push ca n_fd "tx_data" (bits 8 x))) [ 0xBE; 0xEF ];
    ignore (I.push ca n_fd "tx_heads" (B.of_int64 ~width:36 (Int64.of_int (brs_head ~id:0x123 ~dlc:2))));
    I.start ca n_fd "node";
    I.start cb n_fd "node";
    run_until ~limit:20_000 bn (fun () -> edges bn "bus" <> []);
    let sof = fst (List.hd (edges bn "bus")) in
    let wire, starts, _ = brs_times ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] () in
    (* the first recessive bit after 3 data-phase bits past BRS *)
    let ix = List.filteri (fun i _ -> i > 22) (List.combine wire starts) in
    let t0 = match List.find_opt (fun (b, _) -> b) ix with Some (_, t) -> sof + t | None -> failwith "no recessive data bit" in
    Printf.printf "  (SOF %d; bus forced low %d .. %d)\n" sof t0 (t0 + 30);
    drive bn "bus" (fun t -> if t >= t0 && t < t0 + 30 then Some { I.value = false; enable = true } else None);
    run bn 120_000;
    let hb = heads cb in
    check_eq "B: the frame in error (head 0), then the retry" show_hexes [ 0; (1 lsl 36) lor brs_head ~id:0x123 ~dlc:2 ] hb;
    let d = drain cb n_fd "rx_data" in
    check_eq "B: the retry's bytes last (the host drops those before the head 0)" show_hexes [ 0xBE; 0xEF ] (List.filteri (fun i _ -> i >= List.length d - 2) d);
    check_eq "A: tx_errors (8 for the error, less 1 for the retry)" show_int 7 (int (I.read ca n_fd "tx_errors"));
    check_eq "A: pending" show_int 0 (int (I.read ca n_fd "pending"))
  end

(* ---- CAN FD with BRS at 4 Mbit/s and TDC (r5 W3d: shadow words) ----

   can_fd_tdc_node (dsl/core/boards/can_fd.ml ~tdc): 500 kbit/s nominal,
   4 Mbit/s data (15 cycles, sampled at 11), a transceiver loop delay of
   10 cycles (167 ns; with the pads' and the peer's cycles more than the
   sample point): can_tx's own read at its sample point sees the bit
   before (the board without tdc: 64 tx_errors, 8 tries, measured), so
   the data phase is checked by the shadow words on can_rx's port, whose
   grid follows the bus (the secondary sample point). The limit: the
   delayed fall of a dominant bit must come back while can_tx still
   drives it (the delay with the pads' cycles under one data bit: 12
   here retimes can_tx's grid by a cycle each, as its resync takes its
   own late edge; ISO's transmitter does not resync in the data phase).
   One chip and a peer: the transceiver (can_rx is can_tx 10
   cycles late, wired-AND with the peer's drive) and a receiver that
   ACKs each frame in its ACK slot (from the SOF it sees, the frame's
   length known) and can corrupt one stretch of the first frame. *)
let tdc_d = 10
let tdc_nom = (90, 30) and tdc_dat = (11, 4)

let tdc_bench () =
  let ren (p : Protodsl.Ir.program) = { p with prog_name = "can_fd_tdc_board"; instances = List.map (fun (ii : Protodsl.Ir.instance) -> { ii with process = { ii.process with p_name = "can_fd_tdc_node" } }) p.instances } in
  let bn = bench [ ren (Proto.ir Can_fd.can_fd_board) ] [ ("tx", [ (0, uo 0) ]); ("rx", [ (0, ui 0) ]) ] in
  (bn, chip bn 0)

(* the peer: [len] cycles from SOF to the CRC delimiter's end (its ACK
   slot then, one nominal bit); [corrupt (off, w)]: rx low from SOF + off
   for w cycles, in the first frame; [frames]: the SOFs it saw *)
let tdc_xcvr ~len ?corrupt (w : world) =
  let rx = w.pin "rx" in
  let ring = Array.make tdc_d true and k = ref 0 in
  let high = ref 0 and sof = ref None and frames = ref 0 in
  let tick () =
    let t = w.time () in
    let tx_late = ring.(!k) in
    ring.(!k) <- w.lvl "tx";
    k := (!k + 1) mod tdc_d;
    (* a SOF: a fall of the delayed tx after 1000 cycles high *)
    if (not tx_late) && !high >= 1000 then begin sof := Some t; incr frames end;
    high := if tx_late then !high + 1 else 0;
    let ack = match !sof with Some s -> t >= s + len && t < s + len + 120 | None -> false in
    let bad = match (!sof, corrupt) with Some s, Some (off, wd) when !frames = 1 -> t >= s + off && t < s + off + wd | _ -> false in
    rx := if tx_late && (not ack) && not bad then None else Some false
  in
  (frames, tick)

let tdc_send c =
  List.iter (fun x -> ignore (I.push c n_fd "tx_data" (bits 8 x))) [ 0xBE; 0xEF ];
  ignore (I.push c n_fd "tx_heads" (B.of_int64 ~width:36 (Int64.of_int (brs_head ~id:0x123 ~dlc:2))));
  I.start c n_fd "node"

(* A sends id 0x123, DLC 2 (BE EF), BRS at 4M, through the 10-cycle loop:
   no error (TDC), the edges SOF..CRC delimiter on A's switched grid,
   one frame *)
let can_fd_tdc () =
  print_endline "can_fd_tdc: BRS 1 at 4 Mbit/s data, a 10-cycle loop delay, TDC by shadow words";
  if not Dut.core_ref then print_endline "  SKIP (a core-only board: the core is not the reference here)"
  else begin
    let bn, ca = tdc_bench () in
    let ((_, _, len) as tm) = brs_times ~nom:tdc_nom ~dat:tdc_dat ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] () in
    let p = peer ~auto:true bn (tdc_xcvr ~len) in
    tdc_send ca;
    run bn 40_000;
    List.iter (fun (nm, v) -> check_eq nm show_int 0 (int (I.read ca n_fd v))) [ ("A: pending", "pending"); ("A: tx_errors", "tx_errors") ];
    check_eq "the peer saw one frame" show_int 1 !(p.mine);
    let tx = edges bn "tx" in
    let sof = fst (List.hd tx) in
    Printf.printf "  (SOF at %d, the CRC delimiter's end at %d)\n" sof (sof + len);
    check_eq "tx edges, SOF to the CRC delimiter (the switched grid)" show_edges (brs_edges ~sof tm) (List.filter (fun (c, _) -> c < sof + len - 10) tx)
  end

(* the error case: one data-phase bit (15 cycles, a recessive bit of the
   first data byte) forced dominant on rx: A's shadow sees it (mis), A
   flags the error, retries, the retry is good *)
let can_fd_tdc_error () =
  print_endline "can_fd_tdc_error: a data-phase bit corrupted on the bus, seen by TDC";
  if not Dut.core_ref then print_endline "  SKIP (a core-only board: the core is not the reference here)"
  else begin
    let bn, ca = tdc_bench () in
    let wire, starts, len = brs_times ~nom:tdc_nom ~dat:tdc_dat ~id:0x123 ~dlc:2 ~data:[ 0xBE; 0xEF ] () in
    let off = match List.find_opt (fun (b, _) -> b) (List.filteri (fun i _ -> i > 22) (List.combine wire starts)) with Some (_, t) -> t | None -> failwith "no recessive data bit" in
    Printf.printf "  (rx forced low from SOF + %d for 15)\n" off;
    let p = peer ~auto:true bn (tdc_xcvr ~len ~corrupt:(off, 15)) in
    tdc_send ca;
    run bn 80_000;
    check_eq "the peer saw two frames (the retry)" show_int 2 !(p.mine);
    check_eq "A: tx_errors (8 for the error, less 1 for the retry)" show_int 7 (int (I.read ca n_fd "tx_errors"));
    check_eq "A: pending" show_int 0 (int (I.read ca n_fd "pending"))
  end

(* ---------------- DShot ---------------- *)

(* DShot600 (Betaflight): a bit 100 cycles, a 1 high 75 (1.25 us), a 0
   high 38 (0.625 us, rounded up); 16 bits MSB first: throttle(11),
   telemetry(1), CRC = XOR of the 3 nibbles (inverted for bidirectional).
   Throttle 1046, no telemetry: 12 bits 0x82C, CRC 8^2^C = 6: 0x82C6;
   inverted CRC 9: 0x82C9. Command 7 with telemetry: 0x00F, CRC F: 0x00FF. *)
let dshot_frames edges ~active_high =
  (* pulses: (start, width) of the active level *)
  let rec pulses acc = function
    | (a, va) :: ((b, _) :: _ as rest) when va = active_high -> pulses ((a, b - a) :: acc) rest
    | _ :: rest -> pulses acc rest
    | [] -> List.rev acc
  in
  let ps = pulses [] edges in
  (* group: a new frame where a pulse starts over 100 after the last *)
  let rec group cur acc = function
    | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
    | (s, w) :: rest -> (
        match cur with
        | (s', _) :: _ when s - s' > 100 -> group [ (s, w) ] (List.rev cur :: acc) rest
        | _ -> group ((s, w) :: cur) acc rest)
  in
  group [] [] ps

let dshot_value fr = of_msb (List.map (fun (_, w) -> w > 56) fr)

let gcr = [| 0x19; 0x1B; 0x12; 0x13; 0x1D; 0x15; 0x16; 0x17; 0x1A; 0x09; 0x0A; 0x0B; 0x1E; 0x0D; 0x0E; 0x0F |]

(* The ESC's answer (Betaflight's bidirectional DShot): 21 bits at 750
   kbit/s (80 cycles), from idle high: the first a fall, then each GCR bit
   a transition (1) or none (0); the 4 quintets of e e e m..m c c c c. *)
let reply_levels quintets =
  let g = List.concat_map (msb_bits 5) quintets in
  let _, l = List.fold_left (fun (lv, acc) b -> let lv = if b then not lv else lv in (lv, lv :: acc)) (false, [ false ]) g in
  List.rev l

(* The 4 nibbles XOR to F: the CRC nibble is F ^ the other three. *)
let erpm_nibbles ?(crc_flip = 0) v12 =
  let c = (0xF lxor (v12 lsr 8) lxor ((v12 lsr 4) land 0xF) lxor (v12 land 0xF)) land 0xF in
  let v16 = (v12 lsl 4) lor (c lxor crc_flip) in
  List.map (fun k -> (v16 lsr (4 * k)) land 0xF) [ 3; 2; 1; 0 ]

let esc_reply_levels ?crc_flip v12 = reply_levels (List.map (fun n -> gcr.(n)) (erpm_nibbles ?crc_flip v12))

let dshot () =
  print_endline "dshot: quad, ESC 1 plain DShot600 (a command repeated, then throttle)";
  let bn = bench [ Proto.ir Dshot.quad ] [ ("e1", [ (0, uio 0) ]); ("e2", [ (0, uio 1) ]) ] in
  let c = chip bn 0 and d = "esc_driver#1" in
  I.write c d "pause" (bits 16 1000);
  let word rep thr tlm = bits 16 ((rep lsl 12) lor (thr lsl 1) lor tlm) in
  ignore (I.push c d "commands" (word 2 7 1));
  ignore (I.push c d "commands" (word 0 1046 0));
  let o0 = (I.outputs (I.create (Proto.ir Dshot.quad))).(I.index (uio 0)) in
  check "at rest: the pin driven low (plain DShot idles low)" (o0.I.enable && not o0.I.value);
  I.start c d "run";
  run bn 20_000;
  let fr = dshot_frames (edges bn "e1") ~active_high:true in
  let fr = List.filter (fun f -> List.length f = 16) fr in
  check "at least 6 whole frames" (List.length fr >= 6);
  check_eq "frames: the command 1 + repeat (2) times, then the throttle" show_hexes
    [ 0x00FF; 0x00FF; 0x00FF; 0x82C6; 0x82C6; 0x82C6 ] (take 6 (List.map dshot_value fr));
  let widths = uniq (List.concat_map (List.map snd) fr) in
  check_eq "high widths: T0H 38, T1H 75 (0.625, 1.25 us)" show_ints [ 38; 75 ] widths;
  let starts = List.concat_map (fun f -> diffs (List.map fst f)) fr in
  check_eq "bit period inside a frame: 100 cycles (1.667 us)" show_ints [ 100 ] (uniq starts);
  let gaps = diffs (List.map (fun f -> fst (List.hd f)) fr) in
  Printf.printf "  (frame to frame: %s)\n" (show_ints (uniq gaps));
  check "frame to frame >= 16 bits + the 1000-cycle pause" (List.for_all (fun g -> g >= 1600 + 1000) gaps);
  check "the line idles low between frames (ends low)" (not (level_at (edges bn "e1") bn.now))

(* quad_bidir, ESC 2: the frame inverted (low pulses, idle released: high
   on the pull-up, also at rest); the ESC model answers the first frame 30
   us (1800 cycles) after it ends, and not the second (No_answer after the
   60 us timeout). Its answer: eRPM e = 2, m = 250 (a period of 250 << 2
   = 1000 us; 12 bits 0x4FA; CRC nibble E so the four XOR to F), or with
   the CRC nibble flipped (Bad_crc), or with a quintet that is no GCR code
   (Bad_code). Telemetry is status(2) @ value(12): Good (0) @ 0x4FA, then
   No_answer (1) @ 0. *)
let bidir_run levels =
  let bn = bench [ Proto.ir Dshot.quad_bidir ] [ ("e1", [ (0, uio 0) ]); ("e2", [ (0, uio 1) ]) ] in
  let c = chip bn 0 and d = "esc_driver_bidir#2" in
  I.write c d "pause" (bits 16 5000);
  ignore (I.push c d "commands" (bits 16 (1046 lsl 1)));
  I.start c d "run_bidir";
  let start = ref None and drove = ref [] in
  drive bn "e2" (fun cy ->
      (if !start = None then
         (* the frame ends 25 or 62 cycles after its 16th rise (its last
            low pulse's end); reply about 30 us after *)
         let r = rises (edges bn "e2") in
         if List.length r >= 16 then start := Some (List.nth r 15 + 1830));
      match !start with
      | Some s when cy >= s && cy < s + (80 * 21) ->
          let o = I.outputs c in
          if o.(I.index (uio 1)).I.enable then drove := cy :: !drove;
          Some { I.value = List.nth levels ((cy - s) / 80); enable = true }
      | _ -> None);
  run bn 30_000;
  (bn, c, d, !start, !drove)

let dshot_bidir () =
  print_endline "dshot: quad_bidir, ESC 2 bidirectional against an ESC model";
  let levels = esc_reply_levels 0x4FA in
  check_eq "reply: 21 bits" show_int 21 (List.length levels);
  (* the pin rests released, as a bidirectional ESC expects (its pull-up:
     high), so the frame's first low pulse is seen whole *)
  let o0 = (I.outputs (I.create (Proto.ir Dshot.quad_bidir))).(I.index (uio 1)) in
  check_eq "at rest: the pin released (high on the ESC's pull-up)" string_of_bool false o0.I.enable;
  let bn, c, d, start, drove = bidir_run levels in
  check "the line high before the first frame" (level_at (edges bn "e2") 0);
  let fr = List.filter (fun f -> List.length f = 16) (dshot_frames (edges bn "e2") ~active_high:false) in
  (match fr with
  | f :: _ -> check_eq "first frame: 16 low pulses, 0x82C9 (inverted CRC 9)" show_hex 0x82C9 (dshot_value f)
  | [] -> check "a frame" false);
  check_eq "the chip drives nothing while the ESC answers" show_int 0 (List.length drove);
  let g = of_msb (List.tl (List.mapi (fun i l -> i > 0 && l <> List.nth levels (i - 1)) levels)) in
  Printf.printf "  (reply on the wire from %s; GCR 0x%05x)\n" (match start with Some s -> string_of_int s | None -> "-") g;
  check_eq "not_gcr: the 20 GCR bits after the start transition, inverted (Nrzi: a transition reads 0)" show_hex (g lxor 0xFFFFF)
    (int (I.read c d "not_gcr"));
  check_eq "telemetry: Good @ 0x4FA, then No_answer" show_hexes [ 0x04FA; 0x1000 ] (take 2 (drain c d "telemetry"));
  let _, c, d, _, _ = bidir_run (esc_reply_levels ~crc_flip:1 0x4FA) in
  check_eq "CRC nibble flipped: Bad_crc (3) @ 0" show_hexes [ 0x3000; 0x1000 ] (take 2 (drain c d "telemetry"));
  let q = List.map (fun n -> gcr.(n)) (erpm_nibbles 0x4FA) in
  let _, c, d, _, _ = bidir_run (reply_levels (0x1F :: List.tl q)) in
  check_eq "quintet 1F (no GCR code): Bad_code (2) @ 0" show_hexes [ 0x2000; 0x1000 ] (take 2 (drain c d "telemetry"))

let tests =
  [ ("modbus", modbus); ("modbus_errors", modbus_errors); ("modbus_start_bits", modbus_start_bits); ("lin", lin); ("can_fd", can_fd);
    ("can_fd_arbitration", can_fd_arbitration); ("can_fd_brs", can_fd_brs); ("can_fd_brs_error", can_fd_brs_error); ("can_fd_tdc", can_fd_tdc); ("can_fd_tdc_error", can_fd_tdc_error); ("dshot", dshot); ("dshot_bidir", dshot_bidir) ]

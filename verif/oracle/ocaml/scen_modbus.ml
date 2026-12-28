(* Modbus RTU master (dsl/fanout/modbus.ml) against a slave model: a random
   well-formed request (functions 1-6, 15, 16) at a random baud rate, 8E1 or
   8N2, and a reply from the model after a random delay, with one injected
   fault or none: a bad CRC, a flipped parity bit, a 2-character gap
   inside the frame, an exception reply, a wrong function, another slave's
   frame first, no reply; or a broadcast. The Python side decodes both
   wires with sigrok's uart and modbus decoders. *)
open Protodsl
open Harness
module I = Interp

let crc16 l =
  List.fold_left
    (fun c b ->
      let c = ref (c lxor b) in
      for _ = 1 to 8 do
        c := if !c land 1 = 1 then (!c lsr 1) lxor 0xA001 else !c lsr 1
      done;
      !c)
    0xFFFF l

let with_crc l = let c = crc16 l in l @ [ c land 0xFF; c lsr 8 ]
let lsb n v = List.init n (fun i -> (v lsr i) land 1 = 1)

let char_bits ~parity ~flip b =
  let d = lsb 8 b in
  let p = List.length (List.filter Fun.id d) mod 2 = 1 in
  (false :: d) @ (if parity then [ p <> flip ] else [ true ]) @ [ true ]

let u16 v = [ v lsr 8; v land 0xFF ]

let request st addr =
  let fn = Scen.pick st [ 1; 2; 3; 4; 5; 6; 15; 16 ] in
  let a = Random.State.int st 0x10000 in
  let body =
    match fn with
    | 1 | 2 -> u16 a @ u16 (Scen.int_in st 1 2000)
    | 3 | 4 -> u16 a @ u16 (Scen.int_in st 1 125)
    | 5 -> u16 a @ u16 (Scen.pick st [ 0xFF00; 0 ])
    | 6 -> u16 a @ u16 (Random.State.int st 0x10000)
    | 15 -> let n = Scen.int_in st 1 40 in let nb = (n + 7) / 8 in u16 a @ u16 n @ [ nb ] @ Scen.bytes st nb
    | _ -> let n = Scen.int_in st 1 20 in u16 a @ u16 n @ [ 2 * n ] @ Scen.bytes st (2 * n)
  in
  (fn, addr :: fn :: body)

(* a normal reply to [fn] *)
let reply_body st fn req =
  match fn with
  | 1 | 2 -> let n = (List.nth req 4 lsl 8) lor List.nth req 5 in let nb = (n + 7) / 8 in nb :: Scen.bytes st nb
  | 3 | 4 -> let n = (List.nth req 4 lsl 8) lor List.nth req 5 in (2 * n) :: Scen.bytes st (2 * n)
  | 5 | 6 -> List.filteri (fun i _ -> i >= 2 && i < 6) req
  | _ -> List.filteri (fun i _ -> i >= 2 && i < 6) req

let modbus st =
  (* 9600 / 19200 baud 1 case in 6: their timeouts take millions of cycles *)
  let bit = if Random.State.int st 6 = 0 then Scen.pick st [ 6250; 3125 ] else Scen.pick st [ 1563; 1042; 521; 260 ] in
  let parity = Random.State.int st 4 > 0 in
  let ch = 11 * bit in
  let t1_5 = (if bit >= 3125 then ch * 3 / 2 else 45_000) + ch in
  let t3_5 = (if bit >= 3125 then ch * 7 / 2 else 105_000) + (bit / 2) in
  let timeout = (8 * t3_5) + (60 * ch) in
  let inject =
    Scen.pick st [ "none"; "none"; "none"; "crc"; "parity"; "gap"; "exception"; "wrong_fn"; "other_first"; "no_reply"; "broadcast" ]
  in
  let addr = if inject = "broadcast" then 0 else Scen.int_in st 1 247 in
  let fn, req = request st addr in
  let good = with_crc (addr :: fn :: reply_body st fn req) in
  let ours =
    match inject with
    | "crc" -> let k = Random.State.int st (List.length good) in List.mapi (fun i b -> if i = k then b lxor (1 lsl Random.State.int st 8) else b) good
    | "exception" -> with_crc [ addr; fn lor 0x80; Scen.int_in st 1 4 ]
    | "wrong_fn" -> with_crc (addr :: (if fn = 3 then 4 else 3) :: reply_body st fn req)
    | _ -> good
  in
  let flip = if inject = "parity" && parity then Random.State.int st (List.length ours) else -1 in
  let gap_at = if inject = "gap" then Scen.int_in st 1 (List.length ours - 1) else -1 in
  let other = with_crc ((if addr = 247 then 1 else addr + 1) :: 3 :: [ 2; Random.State.int st 256; Random.State.int st 256 ]) in
  (* (silence before, byte, parity flip) *)
  let chars =
    (if inject = "other_first" then List.map (fun b -> (0, b, false)) other else [])
    @ List.mapi
        (fun i b ->
          (* over 1.5 characters (750 us above 19200 baud, SL 2.5.1.1), under 3.5 (1750 us) *)
          let g = if i = gap_at then (if bit >= 3125 then 2 * ch else 60_000) else if i > 0 && Random.State.int st 6 = 0 then Random.State.int st (ch / 2) else 0 in
          let g = if i = 0 && inject = "other_first" then t3_5 + ch + Random.State.int st ch else g in
          (g, b, i = flip))
        ours
  in
  let chars = if inject = "no_reply" || inject = "broadcast" then [] else chars in
  let delay = Scen.int_in st (t3_5 / 2) (timeout / 3) in
  Tap.notef "inject" "%s" (if inject = "parity" && not parity then "none" else inject);
  Tap.notef "bit" "%d" bit;
  Tap.notef "parity" "%b" parity;
  Tap.notef "slave_bytes" "%s" (String.concat " " (List.map (fun (_, b, _) -> string_of_int b) chars));
  Tap.notef "fn" "%d" fn;
  let bn = bench [ Proto.ir Modbus.modbus_board ] [ ("tx", [ (0, Proto.uo 0) ]); ("de", [ (0, Proto.uo 1) ]); ("rx", [ (0, Proto.ui 0) ]) ] in
  let c = chip bn 0 and m = "master" in
  I.write c m "baud_divisor" (bits 16 bit);
  I.write c m "no_parity" (bits 1 (Bool.to_int (not parity)));
  I.write c m "t1_5" (bits 24 t1_5);
  I.write c m "t3_5" (bits 24 t3_5);
  I.write c m "response_timeout" (bits 32 timeout);
  I.write c m "turnaround" (bits 32 (2 * t3_5));
  I.write c m "length" (bits 8 (List.length req));
  List.iter (fun b -> ignore (I.push c m "request" (bits 8 b))) req;
  I.start c m "transact";
  let wave = ref None in
  drive bn "rx" (fun cy ->
      (if !wave = None then
         match List.filter (fun (_, v) -> not v) (edges bn "de") with
         | (f, _) :: _ ->
             let _, l =
               List.fold_left
                 (fun (t, acc) (g, b, fl) -> (t + g + ch, (t + g, char_bits ~parity ~flip:fl b) :: acc))
                 (f + delay, []) chars
             in
             wave := Some l
         | [] -> ());
      match !wave with
      | Some l -> (
          match List.find_opt (fun (s, bs) -> cy >= s && cy < s + (bit * List.length bs)) l with
          | Some (s, bs) -> Some { I.value = List.nth bs ((cy - s) / bit); enable = true }
          | None -> None)
      | None -> None);
  (try run_until ~limit:(20 * (timeout + (List.length chars * ch) + (300 * ch))) bn (fun () -> I.status c m <> I.Busy)
   with Failure _ -> ());
  run bn (4 * ch);
  Tap.note "status" (show_status (I.status c m));
  ignore (I.read c m "received");
  ignore (drain c m "reply")

let () = Scen.register "modbus" modbus

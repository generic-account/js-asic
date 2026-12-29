(* PECI: the originator against a behavioural client (CPU at 0x30) on the
   PECI wire, which here is the complement of the chip's net (peci.ml:
   the inverting open-drain shifter): the client drives PECI high by
   pulling the chip net low. The client decodes bits by the high time
   against tBIT (rise to rise), takes tBIT-A from the ATN, stretches the
   MTN's high to its own slowest quarter [client_q] (the negotiation),
   answers Ping, GetTemp (0x01) and WrPkgConfig (0xA5, with AW FCS),
   driving the FCS and read bits: on each rising edge of a client bit it
   holds the bus high to 3/4 tBIT-M for a 1.
   Checked: the replies, the FCS errors, and on the wire: ATN two '0's,
   every originator bit's high 1/4 or 3/4 of its tBIT (within 0.2..0.4 /
   0.6..0.8), tBIT-A = 4q, tBIT-M = 4 x the MTN's high time, every rise
   on its bit grid. *)
open Protodsl
open Dut
open Harness
module I = Interp

let uio = Proto.uio
let p = "peci_originator"

let crc8 l =
  List.fold_left
    (fun c v ->
      let r = ref (c lxor v) in
      for _ = 1 to 8 do r := if !r land 0x80 <> 0 then ((!r lsl 1) lxor 0x07) land 0xFF else (!r lsl 1) land 0xFF done;
      !r)
    0 l

type client = {
  client_q : int; (* the client's slowest quarter, cycles: it stretches the MTN to it *)
  temp : int;
  mutable prev : bool; (* PECI level in the cycle before *)
  mutable rises : int list; (* newest first *)
  mutable bits : int list; (* decoded originator bits, newest first *)
  mutable nbit : int;
  mutable hold_until : int;
  mutable tbit_a : int;
  mutable tbit_m : int;
  mutable mtn_rise : int;
  mutable highs : (int * int * int) list; (* bit index, high, tbit at it *)
  mutable resp : int list; (* bits to drive (MSB first), at bit [resp_at] on *)
  mutable resp_at : int;
  mutable wl : int;
  mutable rl : int;
  mutable msg : int list;
  mutable bad_aw : bool;
  mutable log : string list;
}

let client ?(client_q = 0) temp =
  { client_q; temp; prev = false; rises = []; bits = []; nbit = 0; hold_until = -1; tbit_a = 0; tbit_m = 0; mtn_rise = 0; highs = []; resp = []; resp_at = max_int; wl = 0; rl = 0; msg = []; bad_aw = false; log = [] }

let byte_bits v = List.init 8 (fun k -> (v lsr (7 - k)) land 1)
let of_bits l = List.fold_left (fun a b -> (a lsl 1) lor b) 0 l

(* bit layout: 0-1 ATN, 2-9 address, 10 MTN, 11-18 WL, 19-26 RL, then
   wl bytes, the write FCS (client), rl bytes (client), the read FCS (client) *)
let wr_start = 27

let decide c =
  (* after the RL byte: the reply, as bits from the write FCS on *)
  let bytes = List.rev c.msg in
  let get k = List.nth bytes k in
  let wl = get 1 and rl = get 2 in
  c.wl <- wl;
  c.rl <- rl;
  c.resp_at <- wr_start + (8 * wl)

let reply c =
  (* when the write bytes are in *)
  let bytes = List.rev c.msg in
  let hdr = List.filteri (fun i _ -> i < 3 + c.wl) bytes in
  let wdata = List.filteri (fun i _ -> i >= 3) hdr in
  let fcs = crc8 hdr in
  let aw_ok =
    match wdata with
    | 0xA5 :: _ ->
        let n = List.length hdr in
        let aw = List.nth hdr (n - 1) in
        aw = crc8 (List.filteri (fun i _ -> i < n - 1) hdr) lxor 0x80
    | _ -> true
  in
  c.bad_aw <- not aw_ok;
  let wfcs = if aw_ok then fcs else fcs lxor 0xFF (* abort: a bad FCS *) in
  let data =
    match wdata with
    | [ 0x01 ] -> [ c.temp land 0xFF; c.temp lsr 8 ] (* GetTemp: LSB first *)
    | 0xA5 :: _ -> [ 0x40 ] (* WrPkgConfig: completion code *)
    | _ -> List.init c.rl (fun _ -> 0)
  in
  let data = List.filteri (fun i _ -> i < c.rl) data in
  c.log <- Printf.sprintf "msg %s" (String.concat " " (List.map (Printf.sprintf "%02X") hdr)) :: c.log;
  c.resp <- List.concat_map byte_bits ((wfcs :: data) @ if c.rl > 0 then [ crc8 data ] else [])

(* one cycle: [lv] is the PECI level in cycle t - 1 (the chip net's complement) *)
let tick c t lv =
  if lv && not c.prev then begin
    (* a rising edge: bit [nbit] starts at t - 1 *)
    let r = t - 1 in
    c.rises <- r :: c.rises;
    let k = c.nbit in
    if k = 1 then ();
    if k = 2 then c.tbit_a <- r - List.nth c.rises 1;
    if k = 10 then (c.mtn_rise <- r; if c.client_q > 0 then c.hold_until <- r + c.client_q);
    if k = 11 then c.tbit_m <- r - c.mtn_rise;
    if k >= c.resp_at then begin
      match c.resp with
      | b :: rest ->
          c.resp <- rest;
          if b = 1 then c.hold_until <- r + (3 * c.tbit_m / 4)
      | [] -> ()
    end;
    c.nbit <- k + 1
  end;
  if (not lv) && c.prev && c.rises <> [] then begin
    (* a falling edge: decode the originator's bit (not the MTN, not the client's) *)
    let k = c.nbit - 1 in
    let r = List.hd c.rises in
    let high = t - 1 - r in
    let tb = if k < 10 then (if c.tbit_a > 0 then c.tbit_a else 4 * high) else c.tbit_m in
    if k <> 10 && k < c.resp_at then begin
      c.highs <- (k, high, tb) :: c.highs;
      let bit = if 2 * high > tb then 1 else 0 in
      c.bits <- bit :: c.bits;
      if k >= 2 then begin
        let mine = List.length c.bits in
        if mine > 0 && mine mod 8 = 0 && k <> 1 then begin
          let v = of_bits (List.rev (List.filteri (fun i _ -> i < 8) c.bits)) in
          c.msg <- v :: c.msg;
          if List.length c.msg = 3 then decide c;
          if List.length c.msg = 3 + c.wl then reply c
        end
      end;
      if k = 1 then c.bits <- [] (* the ATN bits are not data *)
      else if k = 0 then ()
    end
  end;
  c.prev <- lv;
  t < c.hold_until

let setup ?client_q temp =
  let bn = bench [ Proto.ir Peci.peci_board ] [ ("peci", [ (0, uio 0) ]) ] in
  let cl = client ?client_q temp in
  drive bn "peci" (fun t ->
      let net = match bn.last.(net bn "peci") with Some v -> v | None -> true in
      if tick cl t (not net) then Some { I.value = false; enable = true } else None);
  (bn, cl)

let message bn c ~q ~addr ~wl ~rl ?(aw = 0) wr =
  I.write c p "addr" (bits 8 addr);
  I.write c p "wl" (bits 8 wl);
  I.write c p "rl" (bits 8 rl);
  I.write c p "q" (bits 16 q);
  I.write c p "aw" (bits 1 aw);
  List.iter (fun v -> ignore (I.push c p "wr" (bits 8 v))) wr;
  I.start c p "message";
  run_until ~limit:3_000_000 bn (fun () -> I.status c p <> I.Busy);
  run bn 50;
  if Sys.getenv_opt "PECI_DEBUG" <> None then
    Printf.printf "  [th %d qm %d q3 %d rises %s]\n" (int (I.read c p "th")) (int (I.read c p "qm")) (int (I.read c p "q3"))
      (show_ints (List.filteri (fun i _ -> i < 16) (List.map (fun (t, _) -> t) (edges bn "peci"))));
  I.status c p

let check_wire name cl ~q =
  let hs = List.rev cl.highs in
  let bad = List.filter (fun (_, h, tb) -> let r = float h /. float tb in not ((r >= 0.2 && r <= 0.4) || (r >= 0.6 && r <= 0.8))) hs in
  check (Printf.sprintf "%s: every originator bit high 0.2..0.4 or 0.6..0.8 tBIT (%d bits)%s" name (List.length hs)
           (match bad with (k, h, tb) :: _ -> Printf.sprintf "; bit %d high %d of %d" k h tb | [] -> ""))
    (bad = [] && hs <> []);
  check_eq (name ^ ": ATN: two '0' bits") show_ints [ q; q ] (List.map (fun (_, h, _) -> h) (List.filter (fun (k, _, _) -> k < 2) hs));
  check_eq (name ^ ": tBIT-A = 4 q") show_int (4 * q) cl.tbit_a;
  (* every rise on its grid: rises of bits 11.. are tBIT-M apart *)
  let rs = List.rev cl.rises in
  let after = List.filteri (fun i _ -> i >= 11) rs in
  let d = List.sort_uniq compare (List.map2 (fun a b -> b - a) (List.filteri (fun i _ -> i < List.length after - 1) after) (List.tl after)) in
  check_eq (name ^ ": message bits tBIT-M apart") show_ints [ cl.tbit_m ] d

(* the fastest quarter that runs: PECI_Q (default 52: tBIT 208 cycles = 3.47 us; 8 is the fastest the line allows, but the runs between bytes need ~40 cycles of a quarter) *)
let qf = match Sys.getenv_opt "PECI_Q" with Some s -> int_of_string s | None -> 52

let run () =
  Printf.printf "peci (1): Ping, GetTemp, at tBIT %d cycles\n" (4 * qf);
  let bn, cl = setup 0x1234 in
  let c = chip bn 0 in
  let st = message bn c ~q:qf ~addr:0x30 ~wl:0 ~rl:0 [] in
  check_eq "Ping: done" (fun s -> s) "done" (show_status st);
  check_eq "Ping: write FCS = crc8(30 00 00)" show_hex (crc8 [ 0x30; 0; 0 ]) (int (I.read c p "fcs_w"));
  check_wire "Ping" cl ~q:qf;
  let bn, cl = setup 0x1234 in
  let c = chip bn 0 in
  let st = message bn c ~q:qf ~addr:0x30 ~wl:1 ~rl:2 [ 0x01 ] in
  check_eq "GetTemp: done" (fun s -> s) "done" (show_status st);
  check_eq "GetTemp: 34 12 (LSB first)" show_hexes [ 0x34; 0x12 ] (drain c p "rd");
  check_eq "GetTemp: tBIT-M = 4 q" show_int (4 * qf) (int (I.read c p "tbit_m"));
  check_wire "GetTemp" cl ~q:qf;
  print_endline "peci (2): the client stretches the MTN to a 100-cycle quarter (tBIT-M 400)";
  let bn, cl = setup ~client_q:100 0xFF80 in
  let c = chip bn 0 in
  let st = message bn c ~q:qf ~addr:0x30 ~wl:1 ~rl:2 [ 0x01 ] in
  check_eq "GetTemp slowed: done" (fun s -> s) "done" (show_status st);
  check_eq "GetTemp slowed: 80 FF" show_hexes [ 0x80; 0xFF ] (drain c p "rd");
  check_eq "negotiated tBIT-M (result) = 400" show_int 400 (int (I.read c p "tbit_m"));
  check_eq "client saw tBIT-M = 400" show_int 400 cl.tbit_m;
  check_wire "slowed" cl ~q:qf;
  print_endline "peci (3): WrPkgConfig with AW FCS, at the same rate";
  let wr = [ 0xA5; 0x00; 0x02; 0x10; 0x00; 0xEF; 0xBE; 0xAD; 0xDE ] in
  let bn, cl = setup 0 in
  let c = chip bn 0 in
  let st = message bn c ~q:qf ~addr:0x30 ~wl:10 ~rl:1 ~aw:1 wr in
  check_eq "WrPkgConfig: done" (fun s -> s) "done" (show_status st);
  check_eq "WrPkgConfig: completion 40" show_hexes [ 0x40 ] (drain c p "rd");
  check "client: AW FCS good" (not cl.bad_aw);
  let aw = crc8 ([ 0x30; 10; 1 ] @ wr) lxor 0x80 in
  check_eq "client got the message with AW FCS = crc8 ^ 0x80" show_ints [ 0x30; 10; 1 ] (List.filteri (fun i _ -> i < 3) (List.rev cl.msg));
  check_eq "AW FCS byte on the wire" show_hex aw (List.hd cl.msg);
  check_wire "WrPkgConfig" cl ~q:qf;
  print_endline "peci (4): a bad AW FCS (aw 0, the host sends a wrong one): the client aborts the FCS";
  let bn, _ = setup 0 in
  let c = chip bn 0 in
  let st = message bn c ~q:qf ~addr:0x30 ~wl:10 ~rl:1 (wr @ [ 0x00 ]) in
  check_eq "failed Bad_write_fcs (0)" (fun s -> s) "failed 0" (show_status st)

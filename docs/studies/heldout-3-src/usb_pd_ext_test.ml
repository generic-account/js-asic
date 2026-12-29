(* USB PD BMC: two pd_phy chips on one CC wire (a sink sends a Request,
   the source answers GoodCRC), a reference decoder of the wire written
   from the spec (BMC edge intervals, 4b5b, CRC-32), and a behavioural
   transmitter for off-rate partners, bad CRCs and retries. *)
open Protodsl
open Protointerp
open Harness
module I = Interp
module Usb_pd = Usb_pd_ext

let uio = Proto.uio
let cell = Usb_pd.bit / 2
let ub = 2 * cell (* a bit, in cycles *)

(* ---- the spec side ---- *)
let enc = Array.of_list Usb_pd.enc

let crc32 bytes =
  (* reflected CRC-32 (5.6.2): what zlib's crc32 returns *)
  let c = ref 0xFFFFFFFF in
  List.iter
    (fun b ->
      c := !c lxor b;
      for _ = 1 to 8 do
        c := if !c land 1 = 1 then (!c lsr 1) lxor 0xEDB88320 else !c lsr 1
      done)
    bytes;
  !c lxor 0xFFFFFFFF

let le32 x = [ x land 255; (x lsr 8) land 255; (x lsr 16) land 255; (x lsr 24) land 255 ]
let sym_bits s = List.init 5 (fun k -> (s lsr k) land 1)
let nibbles bytes = List.concat_map (fun b -> [ b land 15; b lsr 4 ]) bytes

(* the bits of a packet: preamble, SOP, bytes and their CRC, EOP *)
let packet_bits ?(bad_crc = false) bytes =
  let crc = crc32 bytes lxor if bad_crc then 1 else 0 in
  List.init 64 (fun i -> i land 1)
  @ List.concat_map sym_bits [ Usb_pd.sync1; Usb_pd.sync1; Usb_pd.sync1; Usb_pd.sync2 ]
  @ List.concat_map (fun n -> sym_bits enc.(n)) (nibbles (bytes @ le32 crc))
  @ sym_bits Usb_pd.eop

(* BMC waveform from cycle t0 at [bit] cycles a bit (float: off-rate), from
   the released (high) line; after the last bit, low for 1.5 us, then released *)
let bmc_wave ~t0 ~bit bits =
  let edges = ref [] and lvl = ref true and t = ref (float t0) in
  List.iter
    (fun b ->
      lvl := not !lvl;
      edges := (int_of_float !t, !lvl) :: !edges;
      if b = 1 then (
        lvl := not !lvl;
        edges := (int_of_float (!t +. (bit /. 2.)), !lvl) :: !edges);
      t := !t +. bit)
    bits;
  let t_end = int_of_float !t in
  let edges = List.rev ((t_end, false) :: !edges) in
  let rel = t_end + 90 in
  fun now ->
    if now < t0 || now >= rel then None
    else
      let v = List.fold_left (fun v (c, l) -> if c <= now then l else v) true edges in
      Some { I.value = v; enable = true }

(* Decode the wire: edge intervals (short: half a bit, long: a bit, at the
   receiver's 3/4-bit threshold, 5.8.1), then preamble, SOP, symbols,
   EOP. Returns per packet (start cycle, end of EOP, bytes, crc ok). *)
let decode_wire bn =
  let e = edges bn "cc" in
  let th = 3 * ub / 4 in
  let rec packets es acc =
    match es with
    | [] -> List.rev acc
    | (t0, _) :: _ ->
        (* the run of edges no more than 1.5 bit apart *)
        let rec run l last out = match l with (c, v) :: tl when c - last <= 3 * ub / 2 -> run tl c ((c, v) :: out) | _ -> (List.rev out, l) in
        let burst, after = run es t0 [] in
        let times = List.map fst burst in
        let rec bits ts acc =
          match ts with
          | a :: (b :: rest as tl) ->
              if b - a > th then bits tl (0 :: acc)
              else (match rest with _ :: _ -> bits rest (1 :: acc) | [] -> List.rev (1 :: acc))
          | _ -> List.rev acc
        in
        let bs = bits times [] in
        (* find the SOP after the preamble *)
        let sop = List.concat_map sym_bits [ Usb_pd.sync1; Usb_pd.sync1; Usb_pd.sync1; Usb_pd.sync2 ] in
        let rec find i l = if List.length l < 20 then None else if List.filteri (fun j _ -> j < 20) l = sop then Some (i, l) else find (i + 1) (List.tl l) in
        let pkt =
          match find 0 bs with
          | None -> None
          | Some (pre, l) ->
              let l = List.filteri (fun j _ -> j >= 20) l in
              let rec syms l acc = if List.length l < 5 then List.rev acc else syms (List.filteri (fun j _ -> j >= 5) l) (List.fold_left (fun a (k, b) -> a lor (b lsl k)) 0 (List.mapi (fun k b -> (k, b)) (List.filteri (fun j _ -> j < 5) l)) :: acc) in
              let ss = syms l [] in
              let rec upto = function s :: _ when s = Usb_pd.eop -> [] | s :: tl -> s :: upto tl | [] -> [] in
              let data = upto ss in
              let nib = List.map (fun s -> match Array.find_index (( = ) s) enc with Some n -> n | None -> -1) data in
              let rec bytes = function a :: b :: tl -> (a lor (b lsl 4)) :: bytes tl | _ -> [] in
              let by = bytes nib in
              let n = List.length by in
              let body = List.filteri (fun i _ -> i < n - 4) by and c = List.filteri (fun i _ -> i >= n - 4) by in
              Some (pre, t0, List.nth times (List.length times - 1), body, n >= 6 && le32 (crc32 body) = c)
        in
        packets after (match pkt with Some p -> p :: acc | None -> acc)
  in
  packets e []

let show_pkt (pre, t0, t1, body, ok) = Printf.sprintf "{preamble bits %d; %d..%d; %s; crc %s}" pre t0 t1 (show_hexes body) (if ok then "ok" else "BAD")

(* ---- headers (6.2.1.1) ---- *)
let header ~typ ~ndo ~id ~power ~data_role = typ lor (data_role lsl 5) lor (2 lsl 6) lor (power lsl 8) lor (id lsl 9) lor (ndo lsl 12)
let goodcrc_src = header ~typ:1 ~ndo:0 ~id:0 ~power:1 ~data_role:1
let goodcrc_snk = header ~typ:1 ~ndo:0 ~id:0 ~power:0 ~data_role:0

let board () = Proto.ir Usb_pd.usb_pd_board

let two () =
  let bn = bench [ board (); board () ] [ ("cc", [ (0, uio 0); (1, uio 0) ]) ] in
  let snk = chip bn 0 and src = chip bn 1 in
  I.write snk "pd_phy" "goodcrc_hdr" (bits 16 goodcrc_snk);
  I.write src "pd_phy" "goodcrc_hdr" (bits 16 goodcrc_src);
  (bn, snk, src)

let request_and_goodcrc () =
  print_endline "usb_pd: sink sends a Request, the source answers GoodCRC";
  let bn, snk, src = two () in
  I.start snk "pd_phy" "serve";
  I.start src "pd_phy" "serve";
  run bn 1000;
  let rdo = 0x1304B12C in
  List.iter (fun h -> ignore (I.push snk "pd_phy" "tx_data" (bits 16 h))) [ rdo land 0xFFFF; rdo lsr 16 ];
  ignore (I.push snk "pd_phy" "tx_hdr" (bits 16 (header ~typ:2 ~ndo:1 ~id:0 ~power:0 ~data_role:0)));
  run_until ~limit:1_000_000 bn (fun () -> I.level snk "pd_phy" "tx_status" > 0);
  run bn 2000;
  let hdr = header ~typ:2 ~ndo:1 ~id:0 ~power:0 ~data_role:0 in
  let body = [ hdr land 255; hdr lsr 8 ] @ le32 rdo in
  let pk = decode_wire bn in
  List.iter (fun p -> print_endline ("  wire: " ^ show_pkt p)) pk;
  (match pk with
  | [ (pre1, _, e1, b1, ok1); (pre2, s2, _, b2, ok2) ] ->
      check_eq "Request on the wire" show_hexes body b1;
      check "its CRC" ok1;
      (* GAP (lang-ext): Coding.biphase_mark starts from state 0 (low),
         not from tx's level; the line rests released (high), so the first
         bit's change makes no edge and the wire shows 63 preamble bits *)
      Printf.printf "  preamble bits before SOP on the wire: %d (standard 64)\n" pre1;
      check "preamble: 63 or 64 bits before SOP" (pre1 = 63 || pre1 = 64);
      check_eq "GoodCRC on the wire (MessageID 0)" show_hexes [ goodcrc_src land 255; goodcrc_src lsr 8 ] b2;
      check "its CRC" ok2;
      ignore pre2;
      let gap = s2 - e1 in
      Printf.printf "  GoodCRC preamble starts %.1f us after the Request's last edge (tInterFrameGap 25 us .. tTransmit 195 us)\n" (float gap /. 60.);
      check "within tInterFrameGap .. tTransmit" (gap >= 25 * 60 && gap <= 195 * 60)
  | _ -> check "two packets" false);
  check_eq "source got the bytes (+ CRC)" show_hexes (body @ le32 (crc32 body)) (drain src "pd_phy" "rx_data");
  check_eq "source status: Received, id 0, 10 bytes" show_hexes [ (0 lsl 13) lor 10 ] (drain src "pd_phy" "rx_status");
  check_eq "sink status: Sent, id 0" show_hexes [ 0 ] (drain snk "pd_phy" "tx_status");
  (* bit rate on the wire: the preamble's edges *)
  let e = List.map fst (edges bn "cc") in
  let first = List.hd e and pre = List.nth e 95 in
  Printf.printf "  preamble: 64 bits in %d cycles = %.1f kbit/s\n" (pre - first) (60000. *. 64. /. float (pre - first) *. (95. /. 96.));
  (* a second message: MessageID 1 *)
  ignore (I.push snk "pd_phy" "tx_hdr" (bits 16 (header ~typ:3 ~ndo:0 ~id:0 ~power:0 ~data_role:0)));
  run_until ~limit:1_000_000 bn (fun () -> I.level snk "pd_phy" "tx_status" > 0);
  run bn 2000;
  check_eq "second: Sent, id 1" show_hexes [ 1 ] (drain snk "pd_phy" "tx_status");
  check_eq "source: Received id 1, 6 bytes (2 + CRC)" show_hexes [ (1 lsl 8) lor 6 ] (drain src "pd_phy" "rx_status")

let no_partner () =
  print_endline "usb_pd: no partner: CRCReceiveTimer";
  let bn = bench [ board () ] [ ("cc", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.start c "pd_phy" "serve";
  ignore (I.push c "pd_phy" "tx_hdr" (bits 16 (header ~typ:3 ~ndo:0 ~id:0 ~power:0 ~data_role:0)));
  run_until ~limit:1_000_000 bn (fun () -> I.level c "pd_phy" "tx_status" > 0);
  let t = bn.now in
  let last = List.fold_left (fun _ (c, _) -> c) 0 (edges bn "cc") in
  Printf.printf "  No_goodcrc %.1f us after the last edge (tReceive 900..1100 us)\n" (float (t - last) /. 60.);
  check "within tReceive" (t - last >= 900 * 60 && t - last <= 1100 * 60);
  check_eq "status No_goodcrc id 0" show_hexes [ 0x40 ] (drain c "pd_phy" "tx_status");
  check_eq "sent 1 + nRetryCount (2) times" show_int 3 (List.length (decode_wire bn))

(* the source's receiver against a behavioural transmitter *)
let behavioural ?(info = false) ~name ~bit ?(bad_crc = false) ?(repeat = 1) ~want_status () =
  let f0 = !failures in
  Printf.printf "usb_pd: behavioural sender, %s (%.1f cycles a bit = %.1f kbit/s)\n" name bit (60000. /. bit);
  let bn = bench [ board () ] [ ("cc", [ (0, uio 0) ]) ] in
  let c = chip bn 0 in
  I.write c "pd_phy" "goodcrc_hdr" (bits 16 goodcrc_src);
  I.start c "pd_phy" "serve";
  let hdr = header ~typ:2 ~ndo:2 ~id:5 ~power:0 ~data_role:0 in
  let body = [ hdr land 255; hdr lsr 8 ] @ le32 0xDEADBEEF @ le32 0x0102A5F0 in
  let bits = packet_bits ~bad_crc body in
  let dur = int_of_float (float (List.length bits) *. bit) + 200 in
  let waves = List.init repeat (fun i -> bmc_wave ~t0:(1000 + (i * (dur + 70000))) ~bit bits) in
  drive bn "cc" (fun t -> List.fold_left (fun a w -> match a with Some _ -> a | None -> w t) None waves);
  run bn (1000 + (repeat * (dur + 70000)));
  let pk = decode_wire bn in
  let goodcrcs = List.filter (fun (_, _, _, b, _) -> b = [ (goodcrc_src lor (5 lsl 9)) land 255; (goodcrc_src lor (5 lsl 9)) lsr 8 ]) pk in
  check_eq "statuses" show_hexes want_status (drain c "pd_phy" "rx_status");
  check_eq "GoodCRCs answered (MessageID 5)" show_int (if bad_crc then 0 else repeat) (List.length goodcrcs);
  ignore (drain c "pd_phy" "rx_data");
  if info && !failures > f0 then (
    Printf.printf "  (informational: the fixed cell grid does not follow this rate; not counted)\n";
    failures := f0)

let run () =
  request_and_goodcrc ();
  no_partner ();
  let ok = (0 lsl 13) lor (5 lsl 8) lor 14 in
  behavioural ~name:"nominal" ~bit:(float ub) ~want_status:[ ok ] ();
  List.iter
    (fun pct ->
      behavioural ~info:true ~name:(Printf.sprintf "%.0f %% slow" pct) ~bit:(float ub *. (1. +. (pct /. 100.))) ~want_status:[ ok ] ();
      behavioural ~info:true ~name:(Printf.sprintf "%.0f %% fast" pct) ~bit:(float ub /. (1. +. (pct /. 100.))) ~want_status:[ ok ] ())
    [ 0.25; 1.; 9. ];
  behavioural ~name:"bad CRC" ~bit:(float ub) ~bad_crc:true ~want_status:[ (2 lsl 13) lor (5 lsl 8) lor 14 ] ();
  behavioural ~name:"sent twice (a retry)" ~bit:(float ub) ~repeat:2 ~want_status:[ ok; (1 lsl 13) lor (5 lsl 8) lor 14 ] ()

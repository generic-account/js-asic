(* usb_fs_board (dsl/fanout/usb_fs.ml) enumerated by a USB 2.0
   full-speed host, with a model of the firmware on the MCU side of the
   chip. Written from the USB 2.0 specification (chapters 7, 8, 9), not
   from the chip: it is the reference the chip's port hardware is judged
   against.

   Host: its bit time is 5 chip cycles (12 Mbit/s at 60 MHz) times 1 + d,
   d in {0, +0.25%, -0.25%} (7.1.11: 12 Mb/s +-0.25%), on a fractional
   grid, so the device has to resync on the host's edges. Its receiver
   finds SOP, counts bits between transitions against its own bit time
   (a DPLL that resyncs on every edge), NRZI-decodes, destuffs and checks
   SYNC, PID, CRC16 and EOP; it checks the device's turnaround, EOP width,
   bit grid, and that it releases the bus.

   Firmware: polls the chip's events / out_bytes FIFOs, parses SETUP
   packets, queues ep0_in packets and sets the address by a command after
   the SET_ADDRESS status stage. Both are reactive: the host waits for the
   answer or the timeout and retries an IN the device NAKs; the firmware
   answers at its next poll, so the same file runs where the FIFOs have
   SPI latency. *)
open Protodsl
open Dut
open Harness
module I = Interp
module B = Hardcaml.Bits

let nominal = 5. (* cycles a bit at 12 Mbit/s, 60 MHz *)
let ns cycles = float cycles *. 50. /. 3.

(* ---------------- Line, bits, packets ---------------- *)

(* 7.1.5.1, 7.1.7.1 at full speed (the device's 1.5k pull-up on D+): J =
   D+ high, D- low; K = D+ low, D- high; SE0 = both low. *)
type line = J | K | SE0 | SE1

let line_of dp dm = match (dp, dm) with true, false -> J | false, true -> K | false, false -> SE0 | true, true -> SE1
let pins_of = function J -> (true, false) | K -> (false, true) | SE0 -> (false, false) | SE1 -> (true, true)
let lsb w v = List.init w (fun i -> (v lsr i) land 1 = 1)
let msb w v = List.init w (fun i -> (v lsr (w - 1 - i)) land 1 = 1)
let rec take n = function x :: r when n > 0 -> x :: take (n - 1) r | _ -> []
let rec drop n = function _ :: r when n > 0 -> drop (n - 1) r | l -> l
let rec bytes_of = function [] -> [] | l -> List.fold_right (fun b a -> (a lsl 1) lor Bool.to_int b) (take 8 l) 0 :: bytes_of (drop 8 l)

(* 8.3.5: CRCs over the field bits in the order sent; the remainder is
   inverted and sent MSB first. *)
let crc ~width ~poly bits =
  let top = 1 lsl (width - 1) and mask = (1 lsl width) - 1 in
  let r = List.fold_left (fun r b -> ((r lsl 1) lxor if b <> (r land top <> 0) then poly else 0) land mask) mask bits in
  msb width (r lxor mask)

let crc5 = crc ~width:5 ~poly:0x05
let crc16 = crc ~width:16 ~poly:0x8005

(* 8.3.1: PID, then its complement; 8.4: packets after SYNC, LSB first. *)
let out_ = 0x1 and in_ = 0x9 and sof_ = 0x5 and setup_ = 0xD
let data0 = 0x3 and data1 = 0xB and ack = 0x2 and nak = 0xA and stall = 0xE
let pid_bits p = lsb 8 (((lnot p land 0xF) lsl 4) lor p)
let token pid ~addr ~endp = let f = lsb 7 addr @ lsb 4 endp in pid_bits pid @ f @ crc5 f
let sof frame = let f = lsb 11 frame in pid_bits sof_ @ f @ crc5 f (* 8.4.3 *)
let data pid bytes = let d = List.concat_map (lsb 8) bytes in pid_bits pid @ d @ crc16 d
let handshake pid = pid_bits pid
let sync = lsb 8 0x80 (* 7.1.10: KJKJKJKK *)

(* 7.1.9: a 0 after six 1s, starting with SYNC, also when EOP follows. *)
let rec stuff ones = function
  | l when ones = 6 -> false :: stuff 0 l
  | [] -> []
  | b :: r -> b :: stuff (if b then ones + 1 else 0) r

(* 7.1.8 NRZI from idle J (a 0 is a transition), then EOP: SE0 2 bits, J 1
   bit (7.1.13.2). *)
let wire packet =
  let nrzi = List.fold_left (fun (lv, acc) b -> let lv = if b then lv else if lv = J then K else J in (lv, lv :: acc)) (J, []) in
  List.rev (snd (nrzi (stuff 0 (sync @ packet)))) @ [ SE0; SE0; J ]

type rx = Pkt of int * int list (* PID, data bytes *) | Bad of string | Timeout

(* The receiver, from the line's runs (state, cycles) from SOP to the
   EOP's SE0: bits per run by the host's bit time [t] (the DPLL resyncs on
   each transition), NRZI, destuffing (7.1.9.1: seven 1s are an error),
   SYNC, PID check (8.3.1), whole bytes, CRC16 (8.3.5). *)
let decode t runs =
  let body = List.filter (fun (s, _) -> s <> SE0) runs in
  if List.exists (fun (s, _) -> s = SE1) body || List.length body <> List.length runs - 1 then Bad "SE0 / SE1 in the packet"
  else
    let levels = List.concat_map (fun (s, n) -> List.init (max 1 (Float.to_int (Float.round (float n /. t)))) (fun _ -> s)) body in
    let raw = snd (List.fold_left (fun (prev, acc) s -> (s, (s = prev) :: acc)) (J, []) levels) |> List.rev in
    let rec destuff ones = function
      | [] -> if ones = 6 then Error "no stuffed 0 before EOP" else Ok []
      | b :: r when ones = 6 -> if b then Error "stuffing error: seven 1s" else destuff 0 r
      | b :: r -> Result.map (List.cons b) (destuff (if b then ones + 1 else 0) r)
    in
    match destuff 0 raw with
    | Error e -> Bad e
    | Ok bits when take 8 bits <> sync -> Bad "no SYNC"
    | Ok bits when List.length bits < 16 || List.length bits mod 8 <> 0 -> Bad (Printf.sprintf "%d bits" (List.length bits))
    | Ok bits -> (
        match bytes_of (drop 8 bits) with
        | p :: _ when p lsr 4 <> lnot p land 0xF -> Bad (Printf.sprintf "PID check bits 0x%02x" p)
        | p :: rest when p land 0xF = data0 || p land 0xF = data1 ->
            let d = take (List.length rest - 2) rest in
            if List.length rest < 2 || crc16 (List.concat_map (lsb 8) d) <> drop (8 * List.length d) (List.concat_map (lsb 8) rest) then
              Bad "CRC16"
            else Pkt (p land 0xF, d)
        | [ p ] -> Pkt (p land 0xF, [])
        | p :: _ -> Bad (Printf.sprintf "PID 0x%x with bytes" (p land 0xF))
        | [] -> Bad "empty")

(* 7.1.18.1: the host's packets of a transaction (token, data; data,
   ACK) 2 bit times apart, the least it may leave. *)
let env_bits v d = match Sys.getenv_opt v with Some x -> float_of_string x | None -> d
let host_gap = env_bits "USB_FS_GAP" 2.
(* idle bit times before a transaction's first packet (and an SOF); USB_FS_IDLE
   / USB_FS_GAP measure how much the device needs *)
let host_idle = env_bits "USB_FS_IDLE" 8.
let answer = function Pkt (p, _) -> Printf.sprintf "PID 0x%x" p | Bad e -> e | Timeout -> "timeout"

(* ---------------- Firmware (the MCU) ---------------- *)

type ev = Reset | Setup of int list | In_acked of int | Out_data of int list | Odd of int

let show_ev = function
  | Reset -> "reset"
  | Setup b -> "SETUP " ^ show_hexes b
  | In_acked e -> Printf.sprintf "IN%d ACKed" e
  | Out_data b -> "OUT " ^ show_hexes b
  | Odd w -> Printf.sprintf "odd event 0x%03x" w

let dev = "usb_device"
let address = 0x15
let utf16 s = List.concat_map (fun c -> [ Char.code c; 0 ]) (List.of_seq (String.to_seq s))

(* 9.6.1 device (VID 1209 PID 0001, bMaxPacketSize0 8, iProduct 1), 9.6.3
   configuration, 9.6.5 interface (vendor class), 9.6.6 EP1 IN interrupt
   8 bytes, 9.6.7 strings (string 1 is 16 bytes: two full packets, so the
   data stage ends with a zero-length one, 8.5.3.2). *)
let descriptors =
  [ ((1, 0), [ 0x12; 0x01; 0x00; 0x02; 0x00; 0x00; 0x00; 0x08; 0x09; 0x12; 0x01; 0x00; 0x00; 0x01; 0x00; 0x01; 0x00; 0x01 ]);
    ((2, 0), [ 9; 2; 25; 0; 1; 1; 0; 0x80; 50 ] @ [ 9; 4; 0; 0; 1; 0xFF; 0; 0; 0 ] @ [ 7; 5; 0x81; 3; 8; 0; 10 ]);
    ((3, 0), [ 4; 3; 0x09; 0x04 ]);
    ((3, 1), [ 16; 3 ] @ utf16 "Emulate") ]

type fw = { c : I.t; period : int; mutable ep0 : int list list; mutable ep1 : int list list; mutable new_addr : int option; mutable log : ev list }

let packet_word bytes =
  B.concat_msb [ bits 4 (List.length bytes); B.of_int64 ~width:64 (List.fold_right (fun b a -> Int64.(logor (shift_left a 8) (of_int b))) bytes 0L) ]

(* A control read's data stage: 8-byte packets, ended by a short one (a
   zero-length one if needed) unless wLength bytes are sent (8.5.3.2). *)
let rec packets ~wlength l =
  if List.length l < 8 then [ l ] else take 8 l :: (if List.length l = 8 && wlength = 8 then [] else packets ~wlength:(wlength - 8) (drop 8 l))

let request fw = function
  | [ 0x80; 6; idx; ty; _; _; ll; lh ] ->
      let wlength = ll lor (lh lsl 8) in
      fw.ep0 <- packets ~wlength (take wlength (List.assoc (ty, idx) descriptors))
  | [ 0; 5; a; 0; 0; 0; 0; 0 ] -> fw.ep0 <- [ [] ]; fw.new_addr <- Some a (* 9.4.6: after the status stage *)
  | [ 0; 9; _; 0; 0; 0; 0; 0 ] -> fw.ep0 <- [ [] ]
  | _ -> ignore (I.push fw.c dev "commands" (bits 9 (1 lsl 7))) (* stall EP0 *)

let poll fw now =
  if now mod fw.period = 0 then (
    let rec events () =
      match I.pop fw.c dev "events" with
      | None -> ()
      | Some w ->
          let w = int w in
          let n = w land 0xF and good = w land 0xC0 = 0x80 in
          let bytes () = List.init n (fun _ -> match I.pop fw.c dev "out_bytes" with Some b -> int b | None -> -1) in
          let e =
            match w lsr 8 with
            | 1 -> fw.ep0 <- []; fw.new_addr <- None; Reset
            | 5 when good && n = 10 -> let s = take 8 (bytes ()) in request fw s; Setup s
            | 6 when good && n >= 2 -> Out_data (take (n - 2) (bytes ()))
            | 4 ->
                (match (w land 0xFF, fw.new_addr) with
                | 0, Some a -> ignore (I.push fw.c dev "commands" (bits 9 a)); fw.new_addr <- None
                | _ -> ());
                In_acked (w land 0xFF)
            | _ -> ignore (bytes ()); Odd w
          in
          fw.log <- e :: fw.log;
          events ()
    in
    events ();
    let feed fifo l = match l with p :: r when I.level fw.c dev fifo < 2 && I.push fw.c dev fifo (packet_word p) -> r | l -> l in
    fw.ep0 <- feed "ep0_in" (feed "ep0_in" fw.ep0);
    fw.ep1 <- feed "ep1_in" fw.ep1)

(* ---------------- Host ---------------- *)

type stats = {
  mutable trans : int; mutable naks : int; mutable retries : int; mutable dups : int;
  mutable conflicts : int; mutable stray : int; mutable off_grid : int;
  mutable gaps : int list; mutable eops : int list; mutable tails : int list;
}

type host = {
  c : I.t; t : float; (* the host's bit time, in chip cycles *) fw : fw; s : stats;
  mutable drive : line option; mutable listening : bool;
  mutable last_eop : float; (* the last EOP's SE0-to-J, either side *)
  mutable log : ev list;
}

let dp_i = I.index (Proto.uio 0) and dm_i = I.index (Proto.uio 1)

(* One cycle: the host's driver or, undriven, the device's or the pull-up
   on D+ and pull-down on D- (7.1.5.1): an idle bus is J. *)
let tick h =
  let now = I.cycle h.c in
  let o = I.outputs h.c in
  let dpo = o.(dp_i) and dmo = o.(dm_i) in
  let driving = dpo.I.enable || dmo.I.enable in
  let dp, dm =
    match h.drive with
    | Some s -> if driving then h.s.conflicts <- h.s.conflicts + 1; pins_of s
    | None -> ((if dpo.enable then dpo.value else true), if dmo.enable then dmo.value else false)
  in
  if driving && not h.listening then h.s.stray <- h.s.stray + 1;
  let lv = Array.make I.pins false in
  lv.(dp_i) <- dp;
  lv.(dm_i) <- dm;
  ignore (I.step h.c lv);
  poll h.fw (now + 1);
  (line_of dp dm, driving)

let wait_bits h n = while float (I.cycle h.c) < h.last_eop +. (n *. h.t) do ignore (tick h) done

(* Send on the host's own bit grid (each state drawn at the cycle's
   middle), then release the bus. *)
let send h packet =
  let a = Array.of_list (wire packet) in
  let t0 = Float.ceil (float (I.cycle h.c) /. h.t) *. h.t in
  let k () = Float.to_int (Float.floor ((float (I.cycle h.c) +. 0.5 -. t0) /. h.t)) in
  while k () < Array.length a do
    h.drive <- (if k () < 0 then None else Some a.(k ()));
    ignore (tick h)
  done;
  h.drive <- None;
  h.last_eop <- t0 +. (float (Array.length a - 1) *. h.t)

(* The device's answer. 7.1.19.1: a host waits 16..18 bit times for its
   SOP (J to K), we time out at 17; 7.1.13.2: EOP, the device then drives
   J one bit and releases the bus. *)
let receive h =
  h.listening <- true;
  let deadline = h.last_eop +. (17. *. h.t) in
  let rec hunt () = if float (I.cycle h.c) > deadline then None else match tick h with K, _ -> Some (I.cycle h.c - 1) | _ -> hunt () in
  let r =
    match hunt () with
    | None -> Timeout
    | Some sop ->
        h.s.gaps <- (sop - Float.to_int (Float.ceil h.last_eop)) :: h.s.gaps;
        let rec runs cur start acc =
          let s, _ = tick h in
          let at = I.cycle h.c - 1 in
          if at - sop > 2000 then Error "babble"
          else if s = cur then runs cur start acc
          else if cur = SE0 then if s = J then Ok (List.rev ((SE0, at - start) :: acc), at) else Error "EOP not ended by J"
          else (
            if (at - start) mod 5 <> 0 then h.s.off_grid <- h.s.off_grid + 1;
            runs s at ((cur, at - start) :: acc))
        in
        (match runs K sop [] with
        | Error e -> Bad e
        | Ok (rs, j_at) ->
            h.s.eops <- snd (List.nth rs (List.length rs - 1)) :: h.s.eops;
            h.last_eop <- float j_at;
            let rec tail n = if n < 20 && snd (tick h) then tail (n + 1) else n + 1 in
            h.s.tails <- tail 0 :: h.s.tails;
            decode h.t rs)
  in
  h.listening <- false;
  r

(* A host controller retries a transaction that fails (no answer, or a
   broken one) and gives up after three errors (the "three strikes" of
   host controllers, e.g. EHCI's CErr). *)
let transaction h name f =
  h.s.trans <- h.s.trans + 1;
  let rec go n =
    match f () with
    | Ok v -> v
    | Error e ->
        Printf.printf "    %s: %s (error %d)\n" name e n;
        if n = 3 then failwith (name ^ ": three errors");
        h.s.retries <- h.s.retries + 1;
        go (n + 1)
  in
  go 1

(* 8.5.3 (SETUP stage): SETUP token, DATA0 with the 8 bytes, the device
   ACKs. *)
let setup h ~addr req =
  transaction h "SETUP" (fun () ->
      wait_bits h host_idle;
      send h (token setup_ ~addr ~endp:0);
      wait_bits h host_gap;
      send h (data data0 req);
      match receive h with Pkt (p, []) when p = ack -> h.log <- Setup req :: h.log; Ok () | r -> Error (answer r))

(* 8.5.2 / 8.4.6.4: an IN: DATA (the host ACKs it), NAK or STALL. The
   data toggle (8.6.4): data with the old toggle is a retry the host
   already took (its ACK was lost): ACKed, dropped. *)
let rec in_data h ~addr ~endp ~toggle =
  let r =
    transaction h "IN" (fun () ->
        wait_bits h host_idle;
        send h (token in_ ~addr ~endp);
        match receive h with
        | Pkt (p, d) when p = data0 || p = data1 ->
            wait_bits h host_gap;
            send h (handshake ack);
            h.log <- In_acked endp :: h.log;
            Ok (`Data (p = data1, d))
        | Pkt (p, []) when p = nak -> Ok `Nak
        | Pkt (p, []) when p = stall -> Ok `Stall
        | r -> Error (answer r))
  in
  match r with
  | `Data (tg, d) when tg = toggle -> d
  | `Data _ -> h.s.dups <- h.s.dups + 1; in_data h ~addr ~endp ~toggle
  | `Nak when h.s.naks < 10_000 -> h.s.naks <- h.s.naks + 1; in_data h ~addr ~endp ~toggle
  | `Nak | `Stall -> failwith "IN: STALL or endless NAK"

(* An OUT (8.5.2): token, DATA0/1, the device ACKs (NAK: again). *)
let rec out_data h ~addr ~endp ~toggle d =
  let r =
    transaction h "OUT" (fun () ->
        wait_bits h host_idle;
        send h (token out_ ~addr ~endp);
        wait_bits h host_gap;
        send h (data (if toggle then data1 else data0) d);
        match receive h with Pkt (p, []) when p = ack || p = nak -> Ok (p = ack) | r -> Error (answer r))
  in
  if r then h.log <- Out_data d :: h.log
  else if h.s.naks < 10_000 then (h.s.naks <- h.s.naks + 1; out_data h ~addr ~endp ~toggle d)
  else failwith "OUT: endless NAK"

(* 8.5.3 control transfers: SETUP; data IN from DATA1, toggling, until a
   short packet or wLength bytes; status: a zero-length OUT DATA1. Without
   a data stage the status is a zero-length IN DATA1. *)
let control_read h ~addr req =
  setup h ~addr req;
  let wlength = List.nth req 6 lor (List.nth req 7 lsl 8) in
  let rec stage toggle got =
    let d = in_data h ~addr ~endp:0 ~toggle in
    let got = got @ d in
    if List.length d < 8 || List.length got >= wlength then got else stage (not toggle) got
  in
  let got = stage true [] in
  out_data h ~addr ~endp:0 ~toggle:true [];
  got

let control_write h ~addr req =
  setup h ~addr req;
  check "status stage: zero-length DATA1" (in_data h ~addr ~endp:0 ~toggle:true = [])

let get_descriptor ty idx len = [ 0x80; 6; idx; ty; (if ty = 3 then 0x09 else 0); (if ty = 3 then 0x04 else 0); len land 0xFF; len lsr 8 ]

(* ---------------- Enumeration ---------------- *)

let enumerate d =
  let c = I.create (Proto.ir Usb_fs.usb_fs_board) in
  let fw = { c; period = 600 (* 10 us: an MCU behind SPI *); ep0 = []; ep1 = []; new_addr = None; log = [] } in
  let s = { trans = 0; naks = 0; retries = 0; dups = 0; conflicts = 0; stray = 0; off_grid = 0; gaps = []; eops = []; tails = [] } in
  let h = { c; t = nominal *. (1. +. d); fw; s; drive = None; listening = false; last_eop = 0.; log = [] } in
  Printf.printf "usb_fs: enumeration, host bit time %.4f cycles (d = %+.2f%%)\n" h.t (100. *. d);
  let t0 = Sys.time () in
  I.start c dev "serve";
  (* 7.1.7.5: reset is SE0 for more than 2.5 us (a hub drives it 10 ms,
     T_DRST; 5 us here), then the reset recovery (9.2.6.2, 10 ms; 10 us). *)
  wait_bits h 20.;
  h.drive <- Some SE0;
  for _ = 1 to 300 do ignore (tick h) done;
  h.drive <- None;
  h.log <- [ Reset ];
  h.last_eop <- float (I.cycle c);
  wait_bits h 120.;
  (* 8.4.3: SOF tokens; no device answers them. Frame 0x000 and 0x095
     share their low 7 bits with the address in use (0, then 0x15). *)
  let sof_at frame = wait_bits h host_idle; send h (sof frame) in
  sof_at 0x000;
  let dev_desc = List.assoc (1, 0) descriptors and cfg = List.assoc (2, 0) descriptors in
  check_eq "GET_DESCRIPTOR(device, 64) at address 0" show_hexes dev_desc (control_read h ~addr:0 (get_descriptor 1 0 64));
  control_write h ~addr:0 [ 0; 5; address; 0; 0; 0; 0; 0 ];
  wait_bits h 480. (* 9.2.6.3: SET_ADDRESS recovery, 2 ms; 40 us here *);
  sof_at (0x80 lor address);
  let a = address in
  check_eq "GET_DESCRIPTOR(device, 18)" show_hexes dev_desc (control_read h ~addr:a (get_descriptor 1 0 18));
  check_eq "GET_DESCRIPTOR(configuration, 9)" show_hexes (take 9 cfg) (control_read h ~addr:a (get_descriptor 2 0 9));
  check_eq "GET_DESCRIPTOR(configuration, 25)" show_hexes cfg (control_read h ~addr:a (get_descriptor 2 0 (List.nth cfg 2)));
  sof_at 0x123;
  check_eq "GET_DESCRIPTOR(string 0, 255)" show_hexes (List.assoc (3, 0) descriptors) (control_read h ~addr:a (get_descriptor 3 0 255));
  check_eq "GET_DESCRIPTOR(string 1, 255): 8, 8, 0 bytes" show_hexes (List.assoc (3, 1) descriptors)
    (control_read h ~addr:a (get_descriptor 3 1 255));
  control_write h ~addr:a [ 0; 9; 1; 0; 0; 0; 0; 0 ];
  (* EP1 IN: nothing queued, NAK; then two packets: DATA0, DATA1. *)
  let nak1 () = wait_bits h host_idle; send h (token in_ ~addr:a ~endp:1); match receive h with Pkt (p, []) when p = nak -> Ok () | r -> Error (answer r) in
  transaction h "IN1, nothing queued: NAK" nak1;
  s.naks <- s.naks + 1;
  fw.ep1 <- [ [ 0xA1; 0xB2; 0xC3 ]; [ 0x44 ] ];
  check_eq "EP1 IN, DATA0" show_hexes [ 0xA1; 0xB2; 0xC3 ] (in_data h ~addr:a ~endp:1 ~toggle:false);
  check_eq "EP1 IN, DATA1" show_hexes [ 0x44 ] (in_data h ~addr:a ~endp:1 ~toggle:true);
  wait_bits h 200.;
  let secs = Sys.time () -. t0 in
  (* The firmware saw what the host did, in order (its last poll done). *)
  check_eq "firmware events = the host's transactions" (fun l -> String.concat "; " (List.map show_ev l)) (List.rev h.log) (List.rev fw.log);
  check_eq "device serving" show_status I.Busy (I.status c dev);
  check_eq "bus conflicts" show_int 0 s.conflicts;
  check_eq "device drive outside its answers" show_int 0 s.stray;
  check_eq "retries" show_int 0 s.retries;
  check_eq "duplicate data" show_int 0 s.dups;
  check_eq "device edges off its 5-cycle grid (7.1.11)" show_int 0 s.off_grid;
  let range l = (List.fold_left min max_int l, List.fold_left max min_int l) in
  let gmin, gmax = range s.gaps and emin, emax = range s.eops and tmin, tmax = range s.tails in
  (* 7.1.18.1: the device's SOP 2 bit times or more after the host's EOP
     (its SE0-to-J), and within 6.5 bit times (detachable cable). *)
  check (Printf.sprintf "turnaround %d..%d cycles (%.1f..%.1f bit times) within 2..6.5" gmin gmax (float gmin /. nominal) (float gmax /. nominal))
    (float gmin >= 2. *. nominal && float gmax <= 6.5 *. nominal);
  (* 7.1.13.2 and the full-speed source timings, T_FEOPT 160..175 ns =
     9.6..10.5 cycles: the device's edges are on its clock, so only 10
     (166.7 ns) is in spec. *)
  check (Printf.sprintf "device EOP SE0 %d..%d cycles (%.1f..%.1f ns; T_FEOPT 160..175)" emin emax (ns emin) (ns emax)) (emin = 10 && emax = 10);
  (* 7.1.13.2: J for 1 bit after the SE0, then the driver off; off
     before the 2-bit inter-packet delay ends (7.1.18.1), when the host
     may drive. *)
  check (Printf.sprintf "device drives J %d..%d cycles after its EOP (1 bit, off within 2)" tmin tmax) (tmin >= 5 && tmax <= 10);
  Printf.printf "  d %+.2f%%: %d transactions, %d NAKs, %d retries, %d device packets; turnaround %d..%d cycles, EOP %d..%d; %d cycles, %.2f s\n"
    (100. *. d) s.trans s.naks s.retries (List.length s.gaps) gmin gmax emin emax (I.cycle c) secs

(* The host's own encoder and receiver agree (sampled per cycle at the
   host's rate), and the CRCs give the bytes of well-known packets: SETUP
   GET_DESCRIPTOR(device, 64) ends DD 94; a token to address 0 EP0 is
   00 10. *)
let self_test () =
  print_endline "usb_fs host: self-test";
  check_eq "CRC16 of 80 06 00 01 00 00 40 00" show_hexes [ 0xDD; 0x94 ]
    (bytes_of (crc16 (List.concat_map (lsb 8) [ 0x80; 6; 0; 1; 0; 0; 0x40; 0 ])));
  check_eq "token addr 0 EP0" show_hexes [ 0x69; 0x00; 0x10 ] (bytes_of (token in_ ~addr:0 ~endp:0));
  List.iter
    (fun d ->
      let t = nominal *. (1. +. d) in
      let pkt = [ 0xFF; 0xFF; 0x7F; 0x00; 0x3F ] in
      let a = Array.of_list (wire (data data1 pkt)) in
      let n = Float.to_int (float (Array.length a - 1) *. t) in
      let st = List.init n (fun c -> a.(Float.to_int ((float c +. 0.5) /. t))) in
      let runs = List.fold_left (fun acc s -> match acc with (s', k) :: r when s = s' -> (s, k + 1) :: r | _ -> (s, 1) :: acc) [] st |> List.rev in
      check (Printf.sprintf "loopback at %+.2f%%" (100. *. d)) (decode t runs = Pkt (data1, pkt)))
    [ 0.; 0.0025; -0.0025; 0.01 ]

let tests =
  [ ("usb_fs_host", fun () -> self_test ()) (* not an e2e test (no chip): tools/rev/e2e.sh lists only (name, ident) pairs *); ("usb_fs", fun () -> enumerate 0.); ("usb_fs_fast", fun () -> enumerate (-0.0025));
    ("usb_fs_slow", fun () -> enumerate 0.0025) ]

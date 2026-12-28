(* Frame monitors (layer 3a): each protocol's frame from its standard, as a
   decoder/encoder over Frame_kit tokens, and the claims the DSL program
   must meet on every path. *)
open Frame_kit
module S = Jsverif.Smt

let () = boards := All_boards.all @ Verif_boards.all

(* teeth: each monitor with one deliberate error (odd parity, swapped
   error codes, LSB first, ACK high) must be refuted *)
let mutant = ref false

(* JS_FRAMES_DEPTH: messages per path (default 2) *)
let depth = match Sys.getenv_opt "JS_FRAMES_DEPTH" with Some s -> (match int_of_string_opt s with Some n when n > 0 -> n | _ -> 2) | None -> 2

(* ---------------- CAN classical data frame (ISO 11898-1:2015) ----------------
   Written from the standard's data frame (clause 10.4 "frame formats"):
     SOF(0) | ID(11) RTR IDE(0) r0(0) | DLC(4) | DATA(8 x min(DLC,8) bits) | CRC(15) | CRC del(1)
            | ACK slot | ACK del(1) | EOF(1 x 7)
   extended: ID(11) SRR(1) IDE(1) ID-ext(18) RTR r1(0) r0(0). Every field MSB
   first. CRC-15: x^15+x^14+x^10+x^8+x^7+x^4+x^3+1 (0x4599), register 0,
   over SOF..DATA (10.4.2.6 "CRC field"). Bit stuffing (10.5 "frame
   coding"): from SOF to the CRC's last bit, after 5 equal bits a
   complement is inserted (and counts in the next run). Dominant = 0, the
   bus a wired-AND. Clause numbers are of the 2015 edition as cited by the
   brief; the elements are named so that they can be found in any edition.

   The bound: one frame. The other nodes' bits are given (a frame F's
   encoding, or recessive), the frame's content is fixed per subject, and
   the adversary flips any one bus bit (the receiver: each position
   enumerated, all inputs fixed; the transmitter: the flip's position is
   a symbol). The host words are the program's format: ide, id, id_ext,
   rtr, dlc, data (99 bits, MSB first; data byte 0 in bits 63..56). *)
module Can = struct
  type frame = { ide : bool; id : int; id_ext : int; rtr : bool; dlc : int; data : int list }

  let line = "can_tx/can_rx"
  let ibits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)

  (* 10.4.2.4 DLC: 9..15 mean 8 bytes in a classical frame; a remote frame has none *)
  let nbytes f = if f.rtr then 0 else min f.dlc 8

  let fields f =
    (false :: ibits 11 f.id)
    @ (if f.ide then [ true; true ] @ ibits 18 f.id_ext @ [ f.rtr; false; false ] else [ f.rtr; false; false ])
    @ ibits 4 f.dlc
    @ List.concat_map (ibits 8) (List.filteri (fun i _ -> i < nbytes f) f.data)

  (* the arbitration field's last bit (RTR), as an index of [fields] *)
  let arb_last f = if f.ide then 32 else 12

  let crc15 bits =
    List.fold_left (fun c b -> let nxt = b <> ((c lsr 14) land 1 = 1) in let c = (c lsl 1) land 0x7fff in if nxt then c lxor (if !mutant then 0x4598 else 0x4599) else c) 0 bits

  (* stuffed bits, with each source bit's index in the result *)
  let stuff bits =
    let rec go run last acc idx i = function
      | [] -> (List.rev acc, List.rev idx)
      | b :: r ->
          let run = if Some b = last then run + 1 else 1 in
          let pos = List.length acc in
          let acc = b :: acc in
          if run = 5 then go 1 (Some (not b)) ((not b) :: acc) (pos :: idx) (i + 1) r else go run (Some b) acc (pos :: idx) (i + 1) r
    in
    go 0 None [] [] 0 bits

  (* the wire: the bits, the ACK slot's index, the arbitration field's last index *)
  let wire_memo = Hashtbl.create 8

  let rec wire f ~ack =
    match Hashtbl.find_opt wire_memo (f, ack, !mutant) with
    | Some w -> w
    | None -> let w = wire_ f ~ack in Hashtbl.replace wire_memo (f, ack, !mutant) w; w

  and wire_ f ~ack =
    let src = fields f in
    let st, idx = stuff (src @ ibits 15 (crc15 src)) in
    (st @ [ true; ack; true ] @ List.init 7 (fun _ -> true), List.length st + 1, List.nth idx (arb_last f))

  let word f =
    let d = List.init 8 (fun i -> match List.nth_opt f.data i with Some b -> b | None -> 0) in
    S.concat_list
      ([ S.of_bool f.ide; S.of_int ~width:11 f.id; S.of_int ~width:18 f.id_ext; S.of_bool f.rtr; S.of_int ~width:4 f.dlc ] @ List.map (S.of_int ~width:8) d)

  (* a host word is frame f: the fields a frame carries *)
  let is f (w : S.t) =
    let x = S.extract w and c n v = S.of_int ~width:n v in
    all
      ([ S.eq (S.bit w 98) (S.of_bool f.ide); S.eq (x 97 87) (c 11 f.id); S.eq (S.bit w 68) (S.of_bool f.rtr); S.eq (x 67 64) (c 4 f.dlc) ]
      @ (if f.ide then [ S.eq (x 86 69) (c 18 f.id_ext) ] else [])
      @ List.init (nbytes f) (fun i -> S.eq (x (63 - (8 * i)) (56 - (8 * i))) (c 8 (List.nth f.data i))))

  (* host entries (16 bits, low first) of a 99-bit word *)
  let entries f = let w = word f in List.init 7 (fun e -> S.zext (S.extract w (min 98 ((16 * e) + 15)) (16 * e)) 16)

  (* the transceiver's tx = 1 is recessive: driving it is not driving the bus *)
  let dom (b : bit) = S.band b.oe (S.bnot b.tx)

  let intermission = Again "10" and error_flag = Again "5" and overload = Again "8"

  (* the bus: a wired-AND of what we drive and the other nodes' bits
     ([other], recessive past its end), bit [flip] inverted *)
  let wired ~other ~flip k oe tx =
    let o = match List.nth_opt other k with Some b -> S.of_bool b | None -> S.tru in
    Some (S.xor (S.band (S.bor (S.bnot oe) tx) o) (S.of_bool (k = flip)))

  let wlen f = let w, _, _ = wire f ~ack:true in List.length w
  let host_inputs f _ name _ = match input_index name with Some ("host", k) -> List.nth_opt (entries f) k | _ -> None

  (* ---- a receiver: the bus carries [f] (its ACK slot recessive: the
     transmitter's), bit [v - 1] flipped (variant 0: none) ---- *)
  let rx_bus f v k oe tx = let w, _, _ = wire f ~ack:true in wired ~other:w ~flip:(v - 1) k oe tx
  let rx_env toks = List.filter_map (function Sampled (_, v) -> Some (S.bnot v) (* SOF: the bus is low *) | Popped _ -> Some S.fls | _ -> None) toks

  let rx f (p : path) =
    let bs = bits_of line p.toks and ws = pushes "rx_frames" p.toks in
    let _, ack, _ = wire f ~ack:true in
    let noflip = p.variant = 0 || p.variant > List.length bs in
    [ (* 10.4.2.7 ACK field: a receiver that got the CRC right sends a dominant ACK slot *)
      ( "no bit flipped: a receiver drives the ACK slot dominant, and no other bit (10.4.2.7)",
        if noflip then all (List.mapi (fun k (b : bit) -> if k = ack then (if !mutant then S.bnot (dom b) else dom b) else S.bnot (dom b)) bs) else S.tru );
      ("no bit flipped: one frame delivered, then intermission (10.4)", S.of_bool ((not noflip) || (p.ending = intermission && List.length ws = 1)));
      ("no bit flipped: the frame delivered is F (decode, de-stuffing 10.5, CRC 10.4.2.6)", if noflip && ws <> [] then is f (List.hd ws) else S.tru);
      (* 10.9 error detection: one flipped bit is a stuff, CRC, form or bit error, or else harmless *)
      ("any one bit flipped: nothing but F is delivered (error detection, 10.9)", all (List.map (is f) ws));
      ("any one bit flipped: no frame delivered => an error flag follows", S.of_bool (ws <> [] || p.ending = error_flag));
      ("any one bit flipped: a dominant bit only in the ACK slot", all (List.mapi (fun k (b : bit) -> if k = ack then S.tru else S.bnot (dom b)) bs)) ]

  (* ---- the transmitter alone on the bus: what we drive reads back, the
     rest is recessive but the ACK slot (variant: ACK dominant / recessive,
     x each one bit flipped or none) ---- *)
  let tx_case _ v = (v mod 2 = 1 (* ACK recessive *), (v / 2) - 1 (* the flip; -1: none *))
  let tx_variants f = 2 * (wlen f + 1)

  let tx_bus f v k oe tx =
    let w, ack, _ = wire f ~ack:true in
    let nack, flip = tx_case f v in
    wired ~other:(List.mapi (fun i _ -> i <> ack || nack) w) ~flip k oe tx

  let tx_env toks = List.filter_map (function Sampled (_, v) -> Some v (* not a SOF: the bus is idle *) | _ -> None) toks

  let tx f (p : path) =
    let bs = bits_of line p.toks in
    let w, ack, arb_end = wire f ~ack:true in
    let n = List.length bs in
    let nack, flip = tx_case f p.variant in
    let noflip = flip < 0 || flip >= n in
    let pops = pops "tx_queue" p.toks in
    [ ("one host frame taken", S.of_bool (List.length pops = 1));
      ( "no flip, ACK dominant: the wire is F's encoding, SOF..EOF; we drive all but the ACK slot (10.4, 10.5)",
        if noflip && not nack then
          S.band (S.of_bool (n = List.length w && p.ending = intermission))
            (if n = List.length w then all (List.mapi (fun k (b : bit) -> if k = ack then S.bnot (dom b) else S.band b.oe (S.eq b.tx (S.of_bool (List.nth w k)))) bs) else S.tru)
        else S.tru );
      ("no flip, ACK dominant: the frame is done (pending cleared)", if noflip && not nack then S.eq (var p "pending") S.fls else S.tru);
      ("no flip, ACK recessive: an ACK error, an error flag (10.9.6)", S.of_bool ((not (noflip && nack)) || p.ending = error_flag));
      (* 10.9.2 bit monitoring / 10.9.3 stuff error: a transmitter that reads a
         bit other than it sent (outside the ACK slot; a recessive read
         dominant in the arbitration field is a loss, and the frame then
         ends in a stuff error on the idle bus) signals an error *)
      ("a flipped bit (not the ACK slot): an error flag (bit monitoring 10.9.2)", S.of_bool (noflip || flip = ack || p.ending = error_flag));
      (* bus arbitration: a node that sends recessive and reads dominant in the arbitration field stops sending *)
      ( "lost arbitration (recessive sent, dominant read, ID..RTR): no dominant bit after it",
        (* [lost]: a loss at some bit before this one *)
        let _, cs =
          List.fold_left
            (fun (k, (lost, acc)) (b : bit) ->
              let acc = S.implies lost (S.bnot (dom b)) :: acc in
              let lost = if k = 0 || k > arb_end then lost else S.bor lost (S.band b.oe (S.band b.tx (S.bnot b.rx))) in
              (k + 1, (lost, acc)))
            (0, (S.fls, [])) bs
          |> fun (_, (_, acc)) -> ((), acc)
        in
        all cs ) ]

  (* ---- arbitration: we send [mine], another node sends [theirs] (it
     wins): the bus is the wired-AND ---- *)
  let arb_bus theirs _ k oe tx = let w, _, _ = wire theirs ~ack:true in wired ~other:w ~flip:(-1) k oe tx

  let arb mine theirs (p : path) =
    let bs = bits_of line p.toks and ws = pushes "rx_frames" p.toks in
    let w1, _, e1 = wire mine ~ack:true and w2, ack2, _ = wire theirs ~ack:true in
    let rec first k = function a :: r, b :: r' -> if a && not b then k else first (k + 1) (r, r') | _ -> -1 in
    let i = first 0 (w1, w2) in
    [ ("the loss is in the arbitration field", S.of_bool (i > 0 && i <= e1));
      ("up to the loss: our frame, driven", all (List.mapi (fun k (b : bit) -> if k <= i then S.band b.oe (S.eq b.tx (S.of_bool (List.nth w1 k))) else S.tru) bs));
      ( "after it: no dominant bit but the ACK slot (a receiver now, 10.4.2.7)",
        all (List.mapi (fun k (b : bit) -> if k <= i then S.tru else if k = ack2 then (if !mutant then S.bnot (dom b) else dom b) else S.bnot (dom b)) bs) );
      ("the winner's frame delivered, then intermission", S.of_bool (List.length ws = 1 && p.ending = intermission));
      ("the delivered frame is the winner's; ours still pending", match ws with [ x ] -> S.band (is theirs x) (S.eq (var p "pending") S.tru) | _ -> S.tru) ]

  (* frames: stuffing in the ID, in the data and in the CRC *)
  let base = { ide = false; id = 0x07F; id_ext = 0; rtr = false; dlc = 1; data = [ 0x00 ] }
  let ext = { ide = true; id = 0x155; id_ext = 0x0F0F0; rtr = false; dlc = 9; data = [ 0x00; 0xFF; 0x01; 0x80; 0x55; 0xAA; 0x00; 0x7E ] }
  let remote = { ide = true; id = 0x400; id_ext = 0x3FFFF; rtr = true; dlc = 2; data = [] }
  let loser = { base with id = 0x123; data = [ 0x5A ] }
  let winner = { base with id = 0x122; dlc = 2; data = [ 0x00; 0x08 ] }
end

let le w n v = S.ule v (S.of_int ~width:w n)

let subjects : (string * subject) list =
  [ ("uart_tx", subject ~board:"uart" ~inst:"transmitter" ~tx:"send_bytes" ~bound:(Printf.sprintf "%d characters" depth) ~fuel:(200 * depth) ~cuts:false ~stop_after:depth ());
    ("uart_rx", subject ~board:"uart" ~inst:"receiver" ~tx:"receive_bytes" ~bound:(Printf.sprintf "%d characters" depth) ~fuel:(200 * depth) ~cuts:false ~stop_after:depth ());
    ( "spi_target",
      subject ~board:"spi_pair" ~inst:"spi_target#1" ~tx:"serve" ~bound:(Printf.sprintf "%d bytes, CS anywhere" (depth + 1)) ~fuel:(300 * depth) ~cuts:true ~stop_after:depth () );
    ("spi_ctrl", subject ~board:"spi_ctrl" ~inst:"spi_controller" ~tx:"exchange" ~bound:("1 byte (the transaction)") ~fuel:(400) ~cuts:false ~stop_after:99 ());
    ("i2c_ctrl", subject ~board:"i2c_pair" ~inst:"i2c_node#1" ~tx:"read_register" ~bound:("the transaction; target role to its first state") ~fuel:(2000) ~cuts:false ~prune:true ~stop_after:0 ());
    ("i2c_target", subject ~board:"i2c_pair" ~inst:"i2c_node#1" ~tx:"target" ~bound:(Printf.sprintf "%d host words; START / STOP at any timed point" depth) ~fuel:600 ~cuts:true ~prune:true ~stop_after:depth ~stop_states:[ 0 ] ());
    ( "can_rx",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one base data frame (ID 07F, DLC 1, 00) on the bus; each one bit flip or none (%d runs)" (1 + Can.wlen Can.base)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.rx_env ~bus:(Can.rx_bus Can.base) ~variants:(1 + Can.wlen Can.base) () );
    ( "can_rx_ext",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one extended remote frame (ID 400/3FFFF, DLC 2); each one bit flip or none (%d runs)" (1 + Can.wlen Can.remote)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.rx_env ~bus:(Can.rx_bus Can.remote) ~variants:(1 + Can.wlen Can.remote) () );
    ( "can_tx",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one base data frame (ID 07F, DLC 1, 00) from the host, alone on the bus; ACK either x each one bit flip or none (%d runs)" (Can.tx_variants Can.base)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.tx_env ~inputs:(Can.host_inputs Can.base) ~bus:(Can.tx_bus Can.base) ~variants:(Can.tx_variants Can.base) () );
    ( "can_tx_ext",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:(Printf.sprintf "one extended data frame (ID 155/0F0F0, DLC 9 = 8 bytes), alone; ACK either x each one bit flip or none (%d runs)" (Can.tx_variants Can.ext)) ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.tx_env ~inputs:(Can.host_inputs Can.ext) ~bus:(Can.tx_bus Can.ext) ~variants:(Can.tx_variants Can.ext) () );
    ( "can_arb",
      subject ~board:"probe_and_can" ~inst:"can_node" ~tx:"node" ~bound:"we send ID 123, another node ID 122 (DLC 2): we lose at the ID's last bit" ~fuel:1500 ~stop_after:99
        ~stop_states:[ 5; 8; 10 ] ~start:[ ("pending", 0); ("tx_errors", 0); ("rx_errors", 0) ] ~env:Can.tx_env ~inputs:(Can.host_inputs Can.loser) ~bus:(Can.arb_bus Can.winner) () );
    ("qspi_read", subject ~board:"qspi" ~inst:"flash_reader" ~tx:"fast_read_quad" ~bound:"length <= 2, dummy <= 8" ~fuel:600 ~stop_after:99 ~restrict:[ ("length", le 16 2); ("dummy", le 8 8) ] ());
    ("qspi_poll", subject ~board:"qspi" ~inst:"flash_reader" ~tx:"wait_ready" ~bound:"max_polls <= 2" ~fuel:600 ~stop_after:99 ~restrict:[ ("max_polls", le 16 2) ] ());
    ("ow_command", subject ~board:"onewire" ~inst:"onewire_master" ~tx:"command" ~bound:"writes <= 1, reads <= 2; every ROM command, crc_last, pullup; standard speed at the start" ~fuel:600 ~stop_after:99 ~start:[ ("fast", 0) ] ~restrict:[ ("writes", le 8 1); ("reads", le 8 2) ] ());
    ("ow_search", subject ~board:"onewire" ~inst:"onewire_master" ~tx:"search_first" ~bound:"search_first: the command and the first 4 id bits; either speed" ~fuel:600 ~stop_after:99 ~prune:true ~stop_at:[ ("idx", 5) ] ());
    ("dmx_tx", subject ~board:"dmx512" ~inst:"transmitter" ~tx:"transmit" ~bound:"one packet; length <= 2 or > 512" ~fuel:600 ~stop_after:2 ~restrict:[ ("length", fun v -> S.bor (le 16 2 v) (S.ult (S.of_int ~width:16 512) v)) ] ());
    ("dmx_rx", subject ~board:"dmx512" ~inst:"receiver" ~tx:"receive_packets" ~bound:"a packet to its 2nd slot; BREAK / 1 s timeout at any timed point; first_slot, footprint <= 512 (E1.11 addresses)" ~fuel:600 ~cuts:true ~restrict:[ ("first_slot", le 16 512); ("footprint", le 16 512) ] ~stop_after:99 ~stop_states:[ 0 ] ~stop_at:[ ("slot_no", 3) ] ()) ]

let subject n = match List.assoc_opt n subjects with Some s -> s | None -> failwith ("frames: no subject " ^ n)

(* ---------------- UART 8E1 ----------------
   A character: start 0, 8 data bits LSB first, even parity (the xor of
   the data bits), one stop bit 1; the line idles 1. *)
module Uart = struct
  let encode (b : S.t) = (S.fls :: List.init 8 (fun i -> S.bit b i)) @ [ (if !mutant then S.bnot (S.parity b) else S.parity b); S.tru ]

  (* a received character: data, parity good, stop good *)
  let decode (bs : S.t list) =
    let a = Array.of_list bs in
    let data = value ~lsb:true (Array.to_list (Array.sub a 1 8)) in
    (a.(0), data, S.eq (S.parity data) a.(9), a.(10))

  let line = "tx/rx"

  (* every character popped goes out exactly, back to back, nothing else *)
  let tx (p : path) =
    let ws = pops "tx_data" p.toks and bs = bits_of line p.toks in
    let want = List.concat_map encode ws in
    [ claim_count "11 bits per character popped" (List.length bs) (List.length want) ]
    @
    if List.length bs <> List.length want then []
    else [ ("the bits are the characters' encoding, driven", all (List.map2 (fun (b : bit) w -> S.band b.oe (S.eq b.tx w)) bs want)) ]

  (* rx_data words: 0 @ byte, or 1 @ error (1 parity, 2 framing). Each
     11-bit window read is one character, and gives one word: the byte if
     parity and stop are good, else the error (framing first). *)
  let rx_word (_, data, par_ok, stop_ok) = S.ite stop_ok (S.ite par_ok (S.concat S.fls data) (S.of_int ~width:9 (if !mutant then 0x102 else 0x101))) (S.of_int ~width:9 (if !mutant then 0x101 else 0x102))

  let rx (p : path) =
    let bs = bits_of line p.toks and ws = pushes "rx_data" p.toks in
    let chars = chunk 11 (List.map (fun (b : bit) -> b.rx) bs) in
    [ ("whole characters only", S.of_bool (List.length bs mod 11 = 0)); claim_count "one word per character" (List.length ws) (List.length chars) ]
    @ (if List.length ws <> List.length chars || List.length bs mod 11 <> 0 then [] else [ ("each word is its character's (byte, parity, framing)", all (List.map2 (fun c w -> S.eq w (rx_word (decode c))) chars ws)) ])
    @ [ ("never drives the line", all (List.map (fun (b : bit) -> S.bnot b.oe) bs)) ]

  (* advisory: a start bit read 1 (a false start: a glitch the filter
     passed, shorter than half a bit) should give no character *)
  let rx_false_start (p : path) =
    let bs = bits_of line p.toks and ws = pushes "rx_data" p.toks in
    let chars = chunk 11 (List.map (fun (b : bit) -> b.rx) bs) in
    if List.length ws <> List.length chars then []
    else [ ("a start bit read 1 gives no data word", all (List.map2 (fun c w -> let st, _, _, _ = decode c in S.implies st (S.bit w 8)) chars ws)) ]
end

(* ---------------- SPI mode 0, MSB first ----------------
   Bits are sampled on SCK's rise, one per clock; a byte is 8 of them,
   MSB first; CS low frames a transfer (its rise may come anywhere). *)
module Spi = struct
  let byte_of f (b : bit list) = value ~lsb:!mutant (List.map f b)
  let rx_byte = byte_of (fun b -> b.rx)

  (* the register device of dsl/examples/spi.ml, as a controller sees it:
     byte 0 is the command (bit 7: read); a write's later bytes go to the
     host as (command, byte); a read's later bytes come from the host, in
     order (0s when it has none: the DSL's underrun rule) *)
  let target (p : path) =
    let line = "miso/mosi" in
    let bs = bits_of line p.toks in
    let bytes = chunk 8 bs in
    let full = List.filter (fun b -> List.length b = 8) bytes in
    let ws = pushes "writes" p.toks in
    let words = List.filter_map (function Avail (_, false) -> Some (S.zero 8) | Popped (_, v) -> Some v | _ -> None) p.toks in
    let rec cs_first = function Waited ("falls(cs_n)", true) :: _ -> true | Bit _ :: _ -> false | _ :: r -> cs_first r | [] -> true in
    let no_drive b = all (List.map (fun (x : bit) -> S.bnot x.oe) b) in
    [ ("no bit before CS falls", S.of_bool (cs_first p.toks)) ]
    @
    match bytes with
    | [] -> [ ("no host words without a command", S.of_bool (ws = [] && words = [])) ]
    | c :: rest ->
        let cmd_known = List.length c = 8 in
        let rd = if cmd_known then S.bit (rx_byte c) 7 else S.fls in
        let nb = List.length rest in
        [ ("MISO released during the command", no_drive c);
          ( "a write: one word per whole data byte; a read: none",
            S.ite rd (S.of_bool (ws = [])) (S.of_bool (List.length ws = max 0 (List.length full - 1))) );
          ("a write: (command, byte) words", if List.length ws = max 0 (List.length full - 1) && ws <> [] then S.implies (S.bnot rd) (all (List.map2 (fun w b -> S.eq w (S.concat (rx_byte c) (rx_byte b))) ws (List.tl full))) else S.tru);
          ("a write: MISO released", S.implies (S.bnot rd) (all (List.map no_drive rest)));
          ("a read: one host word per data byte begun (at most one ahead)", S.implies rd (S.of_bool (List.length words = nb || List.length words = nb + 1)));
          ("a write: no host words", S.implies (S.bnot rd) (S.of_bool (words = [])));
          ( "a read: each data byte is its host word, driven, MSB first",
            if List.length words < nb then S.tru
            else S.implies rd (all (List.concat (List.mapi (fun k b -> List.mapi (fun i (x : bit) -> S.band x.oe (S.eq x.tx (S.bit (List.nth words k) (7 - i)))) b) rest))) ) ]

  (* a controller of one byte per transaction, CS around it *)
  let controller (p : path) =
    let line = "mosi/miso" in
    let idx f = let rec go i = function [] -> None | t :: r -> if f t then Some i else go (i + 1) r in go 0 p.toks in
    let bit_ix = List.filteri (fun _ t -> match t with Bit _ -> true | _ -> false) p.toks |> List.length in
    let first_bit = idx (function Bit _ -> true | _ -> false) and cs_low = idx (function Drv ("cs_n", Low) -> true | _ -> false) and cs_high = idx (function Drv ("cs_n", High) -> true | _ -> false) in
    let last_bit = match List.rev (List.mapi (fun i t -> (i, t)) p.toks) |> List.find_opt (fun (_, t) -> match t with Bit _ -> true | _ -> false) with Some (i, _) -> Some i | None -> None in
    let bs = bits_of line p.toks and ps = pops "tx_data" p.toks and qs = pushes "rx_data" p.toks in
    [ ("ends done", S.of_bool (p.ending = Done));
      ("8 bits, one word each way", S.of_bool (bit_ix = 8 && List.length ps = 1 && List.length qs = 1));
      ( "CS low before the first bit, high after the last",
        S.of_bool (match (cs_low, first_bit, last_bit, cs_high) with Some a, Some b, Some c, Some d -> a < b && c < d | _ -> false) ) ]
    @
    if bit_ix = 8 && List.length ps = 1 && List.length qs = 1 then
      [ ("MOSI is the word popped, MSB first, driven", all (List.mapi (fun i (x : bit) -> S.band x.oe (S.eq x.tx (S.bit (List.hd ps) (7 - i)))) bs));
        ("the word pushed is MISO's byte", S.eq (List.hd qs) (rx_byte bs)) ]
    else []
end

(* ---------------- I2C controller (UM10204) ----------------
   The bus from our side: START = SDA falls while SCL is high, STOP = SDA
   rises while SCL is high, a bit = one SCL pulse with SDA stable; a byte
   is 8 bits MSB first and the receiver's acknowledge (low: ACK). SDA and
   SCL are wired-AND (assumed of each bit: our pull-down reads low). *)
module I2c = struct
  type sym = St | Sp | B of bit | Smp of S.t | W of string * bool

  let decode toks =
    let scl_rel = ref true and sda_low = ref false and out = ref [] in
    let emit s = out := s :: !out in
    List.iter
      (function
        | Drv ("scl", Released) -> scl_rel := true
        | Drv ("scl", _) -> scl_rel := false
        | Drv ("sda", Low) -> if !scl_rel && not !sda_low then emit St; sda_low := true
        | Drv ("sda", _) -> if !scl_rel && !sda_low then emit Sp; sda_low := false
        | Bit { oe; tx; rx; _ } -> emit (B { oe; tx; rx }); scl_rel := false; sda_low := false
        | Sampled ("sda", v) -> emit (Smp v)
        | Waited (k, f) -> emit (W (k, f))
        | _ -> ())
      toks;
    List.rev !out

  let pulls (b : bit) = S.band b.oe (S.bnot b.tx) (* we pull SDA low *)

  (* bus symbols only, bits grouped into 9-bit transfers *)
  type g = Start | Stop | Xfer of bit list

  let groups syms =
    let out = ref [] and cur = ref [] in
    let flush () = List.iter (fun g -> out := Xfer g :: !out) (chunk 9 (List.rev !cur)); cur := [] in
    List.iter (function B b -> cur := b :: !cur | St -> flush (); out := Start :: !out | Sp -> flush (); out := Stop :: !out | _ -> ()) syms;
    flush ();
    List.rev !out

  let is_wait k f = function W (k', f') -> String.starts_with ~prefix:k k' && f = f' | _ -> false

  (* a byte we send: we pull low exactly the 0 bits; the ack: released *)
  let sent byte (g : bit list) = all (List.mapi (fun i b -> if i < 8 then S.eq (pulls b) (S.bnot (S.bit byte (7 - i))) else S.bnot (pulls b)) g)
  let ack (g : bit list) = if !mutant then (List.nth g 8).rx else S.bnot (List.nth g 8).rx
  let lost_in (g : bit list) = S.ors (List.filteri (fun i _ -> i < 8) g |> List.map (fun b -> S.band (S.bnot (pulls b)) (S.bnot b.rx)))

  (* after the first bit that lost, we never pull low in the byte *)
  let yields (g : bit list) =
    let rec go lost = function [] -> [] | b :: r -> S.implies lost (S.bnot (pulls b)) :: go (S.bor lost (S.band (S.bnot (pulls b)) (S.bnot b.rx))) r in
    all (go S.fls (List.filteri (fun i _ -> i < 8) g))

  let read_register (p : path) =
    let syms = decode p.toks in
    let gs = groups syms in
    let dev = param "device" and reg = param "register" in
    let w = S.concat dev S.fls and r = S.concat dev S.tru in
    let xfers = List.filter_map (function Xfer g -> Some g | _ -> None) gs in
    (* the target role reads the winner's ACK itself: a lost address byte is
       8 bits; a controller that lost may stop clocking at once (UM10204
       3.1.8: it "can generate clock pulses until the end of the byte") *)
    let whole = List.for_all (fun g -> List.length g = 9) (match (p.ending, List.rev xfers) with (Again _ | Failed "2"), l :: r when List.length l = 8 -> r | _ -> xfers) in
    let any_lost = S.ors (List.map lost_in (List.filteri (fun i _ -> i <> 3) xfers)) in
    let monitored_err = match xfers with _ :: g :: _ when List.length g = 9 -> S.ors (List.filteri (fun i _ -> i < 8) g |> List.map (fun b -> S.neq (S.bnot (pulls b)) b.rx)) | _ -> S.fls in
    let sr_low = S.ors (List.filter_map (function Smp v -> Some (S.bnot v) | _ -> None) syms) in
    let common = [ ("whole 9-bit transfers", S.of_bool whole); ("we never pull SDA low after losing a bit, within the byte", all (List.map yields xfers)) ] in
    common
    @
    match p.ending with
    | Done -> (
        match gs with
        | [ Start; Xfer a; Xfer b; Start; Xfer c; Xfer d; Stop ] ->
            [ ("S dev+W A reg A Sr dev+R A data NACK P: the bytes", all [ sent w a; sent reg b; sent r c ]);
              ("every ACK read low, nothing lost", all [ ack a; ack b; ack c; S.bnot any_lost; S.bnot monitored_err ]);
              ("the data byte released, NACK released", all (List.map (fun x -> S.bnot (pulls x)) d));
              ("value = the data byte read", S.eq (var p "value") (value ~lsb:false (List.map (fun (x : bit) -> x.rx) (List.filteri (fun i _ -> i < 8) d)))) ]
        | _ -> [ ("S dev+W A reg A Sr dev+R A data NACK P", S.fls) ])
    | Failed "0" (* Bus_busy *) -> [ ("bus busy: nothing on the bus", S.of_bool (gs = [])) ]
    | Failed "1" (* Nack *) -> (
        match List.rev gs with
        | Stop :: Xfer g :: _ -> [ ("a NACK: the last byte's ACK read high, then STOP", S.bnot (ack g)) ]
        | _ -> [ ("a NACK: the last byte's ACK read high, then STOP", S.fls) ])
    | Failed "2" (* Arbitration_lost *) -> [ ("lost: a bit we released read low, SDA low before Sr, or SDA stuck low at STOP", S.ors [ any_lost; monitored_err; sr_low; S.of_bool (List.exists (is_wait "is(sda" false) syms) ]) ]
    | Failed "3" (* Stretch_timeout *) -> [ ("stretch timeout: SCL held low", S.of_bool (List.exists (is_wait "is(scl" false) syms)) ]
    | Again _ -> [ ("became a target: lost in an address byte", S.ors (List.map lost_in (List.filteri (fun i _ -> i = 0 || i = 2) xfers))) ]
    | e -> [ ("an ending of the protocol", S.fls) ] |> List.map (fun (n, c) -> (n ^ " (" ^ show_ending e ^ ")", c))

  (* the wired-AND: a bit we pull low reads low *)
  let assume (p : path) = List.filter_map (function Bit { oe; tx; rx; _ } -> Some (S.implies (S.band oe (S.bnot tx)) (S.bnot rx)) | _ -> None) p.toks
end

(* expected host words, each under a condition, against the words a path
   pushed (channel, word), in order; [prefix]: the path was cut, so the
   expected tail may be missing *)
let expect_words ?(prefix = false) (exp : (S.t * string * S.t) list) (act : (string * S.t) list) =
  let rec go exp act =
    match (exp, act) with
    | [], [] -> S.tru
    | [], _ :: _ -> S.fls
    | (c, _, _) :: r, [] -> if prefix then S.tru else S.band (S.bnot c) (go r [])
    | (c, ch, v) :: r, (ch', w) :: r' -> S.ite c (if ch = ch' then S.band (S.eq v w) (go r r') else S.fls) (go r act)
  in
  go exp act

let pushed_all toks = List.filter_map (function Pushed (c, v) -> Some (c, v) | _ -> None) toks

(* ---------------- I2C target (UM10204 rev 7) ----------------
   3.1.10 (the 7-bit address and R/W), 3.1.6 (ACK: the receiver pulls SDA
   low in the 9th clock; a NACK from a controller-receiver ends a read),
   3.1.4 (START / STOP at any time end the transfer: the ~on cuts). The
   register pointer (the first byte written, incremented per byte) is the
   device's convention (dsl/examples/i2c.ml), not UM10204's. *)
module I2c_target = struct
  let pulls = I2c.pulls

  let target (p : path) =
    let bs = bits_of "sda/sda" p.toks in
    let my = param "my_addr" in
    let ws = pushes "writes" p.toks in
    let words = List.filter_map (function Avail (_, false) -> Some (S.zero 8) | Popped (_, v) -> Some v | _ -> None) p.toks in
    let rec start_first = function Waited (k, true) :: _ when String.starts_with ~prefix:"&:(falls(sda)" k -> true | Bit _ :: _ -> false | _ :: r -> start_first r | [] -> true in
    let rx8 g = if List.length g < 8 then S.zero 8 else value ~lsb:false (List.map (fun (b : bit) -> b.rx) (List.filteri (fun i _ -> i < 8) g)) in
    let released g = all (List.mapi (fun i b -> if i < 8 then S.bnot (pulls b) else S.tru) g) in
    [ ("no bit before a START", S.of_bool (start_first p.toks)) ]
    @
    match chunk 9 bs with
    | [] -> [ ("no START, no host words", S.of_bool (ws = [] && words = [])) ]
    | a :: rest ->
        let addr = S.extract (rx8 a) 7 1 and rw = if List.length a >= 8 then (List.nth a 7).rx else S.fls in
        let matched = S.eq addr my in
        let acked = List.length a = 9 in
        (* write: rest = register byte, data bytes; each pulled-low ACK *)
        let write =
          let byte_ok g = S.band (released g) (if List.length g = 9 then (if !mutant then S.bnot (pulls (List.nth g 8)) else pulls (List.nth g 8)) else S.tru) in
          let full = List.filter (fun g -> List.length g = 9) rest in
          let reg = match rest with g :: _ when List.length g >= 8 -> rx8 g | _ -> S.zero 8 in
          let want = List.mapi (fun k g -> S.concat (S.add reg (S.of_int ~width:8 k)) (rx8 g)) (match full with _ :: d -> d | [] -> []) in
          S.band (all (List.map byte_ok rest))
            (S.band (S.of_bool (words = [] && List.length ws = List.length want)) (if List.length ws = List.length want then all (List.map2 S.eq ws want) else S.tru))
        in
        (* read: each byte a host word, driven MSB first (a 1 released),
           the 9th released (the controller's ACK); a NACK ends it *)
        let read =
          let nb = List.length rest in
          let byte_ok k g =
            let w = match List.nth_opt words k with Some w -> w | None -> S.zero 8 in
            let last = k = nb - 1 in
            all
              (List.mapi (fun i b -> if i < 8 then S.eq (pulls b) (S.bnot (S.bit w (7 - i))) else S.band (S.bnot (pulls b)) (if last then S.tru else S.bnot b.rx)) g)
          in
          S.band (S.of_bool (ws = [] && List.length words >= nb && List.length words <= nb + 1)) (all (List.mapi byte_ok rest))
        in
        [ ("the address byte read, SDA released (3.1.10)", released a);
          ("ACK (pulled low) iff the address is ours (3.1.6)", if acked then S.eq (pulls (List.nth a 8)) matched else S.tru);
          ("another address: nothing more till a START", S.implies (S.bnot matched) (S.of_bool (rest = [] && ws = [] && words = [])));
          ("write: register, data bytes ACKed; each data byte to the host as (register + k, byte)", if acked then S.implies (S.band matched (S.bnot rw)) write else S.tru);
          ("read: each byte a host word, driven MSB first; the controller's ACK read, its NACK ends the read", if acked then S.implies (S.band matched rw) read else S.tru) ]

end

(* ---------------- 1-Wire (Maxim AN126, AN187, AN27) ----------------
   At the slot level (Irsem: a pulses line, one slot per time slot): a
   write slot is driven (oe, tx = the bit); a read slot is the device's
   (oe = 0, rx = the bit). Bytes go LSB first (AN126 "1-Wire
   operations"). The speed (standard / overdrive) and the slot shapes
   are line timing (3b), not claimed here. *)
module Onewire = struct
  let line = "dq/dq"

  (* AN126 "Reset": dq high first (a low bus is a short), a reset low,
     release, the presence sample (a device pulls low), dq high after *)
  let reset_claims (p : path) =
    match p.toks with
    | Sampled ("dq", a) :: Drv ("dq", Low) :: Drv ("dq", Released) :: Sampled ("dq", pr) :: Sampled ("dq", b) :: _ ->
        [ ("Bus_short iff dq low before the reset or after the presence pulse", if p.ending = Failed "0" then S.bor (S.bnot a) (S.bnot b) else S.band a b);
          ("No_presence iff no presence pulse (AN126 Reset)", if p.ending = Failed "1" then pr else if p.ending = Failed "0" then S.tru else S.bnot pr) ]
    | [ Sampled ("dq", a) ] -> [ ("a low bus before the reset: Bus_short, nothing driven", S.band (S.bnot a) (S.of_bool (p.ending = Failed "0"))) ]
    | _ -> [ ("a reset first: low, release, presence sample", S.fls) ]

  let after_reset (p : path) = bits_of line p.toks

  let byte_lsb (bs : bit list) = value ~lsb:(not !mutant) (List.map (fun (b : bit) -> b.tx) bs)
  let driven bs = all (List.map (fun (b : bit) -> b.oe) bs)
  let undriven bs = all (List.map (fun (b : bit) -> S.bnot b.oe) bs)
  let sub l i n = List.filteri (fun j _ -> j >= i && j < i + n) l

  (* AN27: the Dallas/Maxim CRC-8, x^8+x^5+x^4+1, bits LSB first (reflected: 0x8C) *)
  let crc8 (bytes : S.t list) =
    List.fold_left
      (fun c byte ->
        List.fold_left
          (fun c i ->
            (* shift right; the feedback into bits 7, 3, 2 (0x8C) *)
            let fb = S.xor (S.bit byte i) (S.bit c 0) in
            S.concat_list (List.init 8 (fun j -> let k = 7 - j in let sh = if k = 7 then S.fls else S.bit c (k + 1) in if 0x8C land (1 lsl k) <> 0 then S.xor sh fb else sh)))
          c (List.init 8 Fun.id))
      (S.zero 8) bytes

  let command (p : path) =
    let rc = param "rom_command" and rom = param "rom" and writes = param "writes" and reads = param "reads" and crc_last = param "crc_last" and pullup = param "pullup" in
    (* a host byte, or 0s when none is there (the DSL's underrun rule) *)
    let pops = List.filter_map (function Avail ("tx_bytes", false) -> Some (S.zero 8) | Popped ("tx_bytes", v) -> Some v | _ -> None) p.toks in
    let bs = after_reset p and got = pushes "rx_bytes" p.toks in
    let n = List.length bs and np = List.length pops in
    (* DS18B20 / DS2431 ROM commands *)
    let rom_byte = S.ite (S.eq rc (S.of_int ~width:2 0)) (S.of_int ~width:8 0xCC) (S.ite (S.eq rc (S.of_int ~width:2 1)) (S.of_int ~width:8 0x55) (S.ite (S.eq rc (S.of_int ~width:2 2)) (S.of_int ~width:8 0x3C) (S.of_int ~width:8 0x69))) in
    let seg m =
      let r = n - 8 - m - (8 * np) in
      if r < 0 || r mod 8 <> 0 then (S.fls, S.fls, S.fls, S.fls)
      else
        let nr = r / 8 in
        let cmd = sub bs 0 8 and id = sub bs 8 m and wr = sub bs (8 + m) (8 * np) and rd = sub bs (8 + m + (8 * np)) r in
        let rd_bytes = List.map (fun g -> value ~lsb:true (List.map (fun (b : bit) -> b.rx) g)) (chunk 8 rd) in
        ( S.band (driven cmd) (S.eq (byte_lsb cmd) rom_byte),
          S.band (S.band (driven id) (if m = 64 then S.eq (value ~lsb:true (List.map (fun (b : bit) -> b.tx) id)) rom else S.tru)) (S.band (driven wr) (S.band (S.eq writes (S.of_int ~width:8 np)) (all (List.map2 (fun g w -> S.eq (byte_lsb g) w) (chunk 8 wr) pops)))),
          S.band (undriven rd)
            (S.band (S.eq reads (S.of_int ~width:8 nr))
               (S.ite crc_last
                  (if nr > 0 && List.length got = nr - 1 then all (List.map2 S.eq got (List.filteri (fun i _ -> i < nr - 1) rd_bytes)) else S.of_bool (nr = 0 && got = []))
                  (if List.length got = nr then all (List.map2 S.eq got rd_bytes) else S.fls))),
          if nr > 0 then S.implies crc_last (S.eq (var p "crc_ok") (S.eq (crc8 (List.filteri (fun i _ -> i < nr - 1) rd_bytes)) (List.nth rd_bytes (nr - 1)))) else S.tru )
    in
    let pick f = let a = seg 0 and b = seg 64 in S.ite (S.bit rc 0) (f b) (f a) in
    let idx f = let rec go i = function [] -> None | t :: r -> if f t then Some i else go (i + 1) r in go 0 p.toks in
    let bit_ix = List.mapi (fun i t -> (i, t)) p.toks |> List.filter_map (function i, Bit _ -> Some i | _ -> None) in
    let spu_hi = idx (function Drv ("spu", High) -> true | _ -> false) and spu_lo = idx (function Drv ("spu", Low) -> true | _ -> false) in
    let wait_hi = idx (function Waited (k, true) -> String.starts_with ~prefix:"is(dq,1" k | _ -> false) in
    reset_claims p
    @
    if p.ending <> Done then [ ("no slot after a failed reset", S.of_bool (bs = [])) ]
    else
      [ ("the ROM command byte (CC 55 3C 69), LSB first, driven (AN126; DS18B20/DS2431 ROM commands)", pick (fun (a, _, _, _) -> a));
        ("Match: the 64-bit ROM id LSB first; then [writes] host bytes LSB first, driven", pick (fun (_, b, _, _) -> b));
        ("then [reads] read slots, undriven; their bytes to the host LSB first (with crc_last: all but the last)", pick (fun (_, _, c, _) -> c));
        ("crc_last: crc_ok = (AN27 CRC-8 of the bytes = the last byte)", pick (fun (_, _, _, d) -> d));
        ( "pullup: once the write slots are done the bus is seen high, spu on, then off; the read slots after (DS18B20 strong pullup)",
          match (spu_hi, spu_lo, wait_hi) with
          | None, None, _ -> S.eq pullup (S.zero pullup.width)
          | Some h, Some l, Some w ->
              let before = List.length (List.filter (fun i -> i < h) bit_ix) in
              S.band (S.bnot (S.eq pullup (S.zero pullup.width)))
                (S.band (S.of_bool (w < h && h < l && List.for_all (fun i -> i < w || i > l) bit_ix))
                   (S.eq (S.of_int ~width:8 before) (S.ite (S.bit rc 0) (S.of_int ~width:8 (72 + (8 * np))) (S.of_int ~width:8 (8 + (8 * np))))))
          | _ -> S.fls ) ]

  (* AN187 "Search algorithm", the first pass (LastDiscrepancy = 0): per
     id bit, read the bit and its complement (both undriven), both 1: no
     devices; else write the direction: the bit where they differ, 0 at a
     discrepancy (id bit number > LastDiscrepancy) *)
  let search (p : path) =
    let bs = after_reset p in
    let cmd = sub bs 0 8 and rest = List.filteri (fun i _ -> i >= 8) bs in
    let alarm = param "alarm" in
    let triples = chunk 3 rest in
    reset_claims p
    @
    if bs = [] then []
    else
      [ ("the search command F0 (EC: alarm search), LSB first, driven", S.band (driven cmd) (S.eq (byte_lsb cmd) (S.ite alarm (S.of_int ~width:8 0xEC) (S.of_int ~width:8 0xF0))));
        ( "per id bit: two read slots undriven; both 1: no devices, nothing more; else the direction written (AN187)",
          all
            (List.mapi
               (fun j t ->
                 let last = j = List.length triples - 1 in
                 match t with
                 | [ a; b; c ] -> S.band (undriven [ a; b ]) (S.band (S.bnot (S.band a.rx b.rx)) (S.band c.oe (S.eq c.tx (S.ite (S.xor a.rx b.rx) a.rx (if !mutant then S.tru else S.fls)))))
                 | [ a; b ] -> S.band (undriven [ a; b ]) (S.of_bool last |> S.band (S.band a.rx b.rx) |> S.band (S.of_bool (p.ending = Failed "2")))
                 | _ -> S.fls)
               triples) );
        ("a pass ends at no devices or after the bound's id bits", S.of_bool (p.ending = Failed "2" || (p.ending = Again "0" && List.length triples = 4))) ]
end

(* ---------------- QSPI NOR read (JEDEC JESD216 1-1-4; Winbond W25Q128JV) ----------------
   Fast Read Quad Output (6Bh): CS# low, 6Bh and a 24-bit address on IO0,
   [dummy] clocks, then data on IO3..IO0, CS# high. Read Status
   Register-1 (05h): the status byte repeats while CS# is low; WIP is bit
   0. At the slot level a quad byte is 8 bit slots in wire order (MSB
   first; which lane carries which bit is the line lemma's, 3b). *)
module Qspi = struct
  let idx (p : path) f = let rec go i = function [] -> None | t :: r -> if f t then Some i else go (i + 1) r in go 0 p.toks
  let bit_ix (p : path) = List.mapi (fun i t -> (i, t)) p.toks |> List.filter_map (function i, Bit _ -> Some i | _ -> None)

  let framed (p : path) =
    let bi = bit_ix p in
    match (idx p (function Drv ("cs_n", Low) -> true | _ -> false), idx p (function Drv ("cs_n", High) -> true | _ -> false), bi) with
    | Some a, Some b, _ :: _ -> S.of_bool (a < List.hd bi && List.nth bi (List.length bi - 1) < b)
    | _ -> S.fls

  let msb (bs : bit list) f = value ~lsb:false (List.map f bs)

  let read (p : path) =
    let length = param "length" and dummy = param "dummy" and address = param "address" in
    let io0 = bits_of "io0/io1" p.toks and quad = bits_of "-/lanes" p.toks and got = pushes "data" p.toks in
    match p.ending with
    | Failed "0" -> [ ("length 0: Bad_length, nothing on the bus", S.band (S.eq length (S.zero 16)) (S.of_bool (List.for_all (function Bit _ | Drv _ -> false | _ -> true) p.toks))) ]
    | Done ->
        let instr = Onewire.sub io0 0 8 and addr = Onewire.sub io0 8 24 and dum = List.filteri (fun i _ -> i >= 32) io0 in
        let rel2 = idx p (function Drv ("io2", Released) -> true | _ -> false) and hi2 = idx p (function Drv ("io2", High) -> true | _ -> false) in
        let bi = bit_ix p in
        let quad_first = List.find_opt (fun i -> match List.nth p.toks i with Bit { line = "-/lanes"; _ } -> true | _ -> false) bi in
        [ ("CS# low before the first clock, high after the last", framed p);
          ("6Bh then the 24-bit address, MSB first, driven on IO0", S.band (S.of_bool (List.length instr = 8 && List.length addr = 24)) (all (List.map (fun (b : bit) -> b.oe) (instr @ addr)) |> S.band (S.eq (msb instr (fun b -> b.tx)) (S.of_int ~width:8 0x6B)) |> S.band (S.eq (msb addr (fun b -> b.tx)) address)));
          ("[dummy] dummy clocks, IO0 not driven", S.band (S.eq dummy (S.of_int ~width:8 (List.length dum))) (all (List.map (fun (b : bit) -> S.bnot b.oe) dum)));
          ( "WP#/HOLD# (IO2) high from before CS# falls, released after the address, before the data",
            S.of_bool (match (hi2, rel2, quad_first) with Some h, Some r, Some q -> h < r && r > List.nth bi 31 && r < q | Some h, Some r, None -> h < r | _ -> false) );
          ("[length] bytes read, 8 slots each, undriven, each pushed MSB first", S.band (S.eq length (S.of_int ~width:16 (List.length got))) (S.band (S.of_bool (List.length quad = 8 * List.length got)) (all (List.map2 (fun g w -> S.band (all (List.map (fun (b : bit) -> S.bnot b.oe) g)) (S.eq w (value ~lsb:!mutant (List.map (fun (b : bit) -> b.rx) g)))) (chunk 8 quad) got)))) ]
    | e -> [ ("an ending: done or Bad_length", S.of_bool (e = Done)) ]

  let poll (p : path) =
    let max_polls = param "max_polls" in
    let io0 = bits_of "io0/io1" p.toks in
    let instr = Onewire.sub io0 0 8 and st = chunk 8 (List.filteri (fun i _ -> i >= 8) io0) in
    let wip g = (List.nth g (if !mutant then 0 else 7)).rx in
    let n = List.length st in
    [ ("CS# low before the first clock, high after the last", framed p);
      ("05h, MSB first, driven", S.band (all (List.map (fun (b : bit) -> b.oe) instr)) (S.eq (msb instr (fun b -> b.tx)) (S.of_int ~width:8 0x05)));
      ("status bytes whole, undriven", S.band (S.of_bool (List.for_all (fun g -> List.length g = 8) st && n > 0)) (all (List.map (fun g -> all (List.map (fun (b : bit) -> S.bnot b.oe) g)) st)));
      ( "done: the last status has WIP (bit 0) = 0, the ones before 1; Busy_timeout: max(1, max_polls) bytes, all WIP",
        if not (List.for_all (fun g -> List.length g = 8) st && n > 0) then S.fls
        else
          match p.ending with
          | Done -> all (List.mapi (fun i g -> if i = n - 1 then S.bnot (wip g) else wip g) st)
          | Failed "1" -> S.band (all (List.map wip st)) (S.eq (S.of_int ~width:16 n) (S.ite (S.ult max_polls (S.of_int ~width:16 2)) (S.of_int ~width:16 1) max_polls))
          | _ -> S.fls ) ]
end

(* ---------------- DMX512-A (ANSI E1.11-2008) ----------------
   A packet: BREAK (low), MARK after BREAK (high), then the START code and
   up to 512 slots; every slot 11 bits: a start bit 0, 8 data bits LSB
   first, 2 stop bits 1 (E1.11 clause 8, "DMX512 packet"; Table 6 the
   timing, which is line level, 3b). A receiver needs only the first stop
   bit. *)
module Dmx = struct
  let line = "dmx_tx/dmx_rx"

  let encode (w : S.t) = (S.fls :: List.init 8 (fun i -> S.bit w (if !mutant then 7 - i else i))) @ [ S.tru; S.tru ]

  let tx (p : path) =
    let lens = pops "tx_lengths" p.toks in
    let words = List.filter_map (function Avail ("tx_slots", false) -> Some (S.zero 8) | Popped ("tx_slots", v) -> Some v | _ -> None) p.toks in
    let bs = bits_of line p.toks in
    let idx f = let rec go i = function [] -> None | t :: r -> if f t then Some i else go (i + 1) r in go 0 p.toks in
    let first_bit = idx (function Bit _ -> true | _ -> false) in
    let brk = idx (function Drv ("dmx_tx", Low) -> true | _ -> false) and mab = idx (function Drv ("dmx_tx", High) -> true | _ -> false) in
    [ ("the RS-485 driver enabled first", S.of_bool (match p.toks with Drv ("dmx_de", High) :: _ -> true | _ -> false)) ]
    @
    match lens with
    | [ l ] -> (
        match p.ending with
        | Failed "0" -> [ ("more than 512 slots: refused, nothing sent", S.band (S.ult (S.of_int ~width:16 512) l) (S.of_bool (bs = [] && brk = None))) ]
        | _ ->
            [ ("at most 512 slots", S.ule l (S.of_int ~width:16 512));
              ("BREAK then MAB, then the slots", S.of_bool (match (brk, mab, first_bit) with Some b, Some m, Some f -> b < m && m < f | _ -> false));
              ("START code + [length] slots: 11 bits each, 0, data LSB first, 1, 1, driven", S.band (S.eq (S.add l (S.of_int ~width:16 1)) (S.of_int ~width:16 (List.length words)))
                 (if List.length bs = 11 * List.length words then all (List.map2 (fun (b : bit) w -> S.band b.oe (S.eq b.tx w)) bs (List.concat_map encode words)) else S.fls)) ])
    | _ -> [ ("one packet length per packet", S.fls) ]

  (* the receiver (rx_status: code(4) @ x(12); Packet 0, Framing_error 1,
     Short_mab 2, No_data 3, Other_code 4) *)
  let rx (p : path) =
    let first = param "first_slot" and footprint = param "footprint" and sc = param "start_code" in
    let bs = bits_of line p.toks in
    let cut = List.mem Cut p.toks in
    let st code x = S.concat (S.of_int ~width:4 code) x in
    (* walk the tokens: expected host words, each under a condition *)
    let exp = ref [] and alive = ref S.tru and phase = ref `Idle and k = ref 0 in
    let emit c ch v = exp := !exp @ [ (S.band !alive c, ch, v) ] in
    let rec go = function
      | [] -> ()
      | Waited (key, true) :: r when String.starts_with ~prefix:"stable(is(dmx_rx,0)" key -> phase := `Break; go r
      | Waited (key, f) :: r when String.starts_with ~prefix:"is(dmx_rx,0)" key && !phase = `Break ->
          if f then (emit S.tru "rx_status" (st 2 (S.zero 12)); phase := `Idle) else (phase := `Code; k := 0);
          go r
      | (Bit _ :: _) as l when !phase = `Code || !phase = `Slot ->
          let c = List.map (fun (b : bit) -> b.rx) (fst (take 10 (List.filter_map (function Bit { oe; tx; rx; _ } -> Some { oe; tx; rx } | _ -> None) l))) in
          if List.length c = 10 then (
            let data = value ~lsb:true (List.filteri (fun i _ -> i >= 1 && i <= 8) c) and stop = List.nth c 9 in
            (* a stop bit 0: Framing_error with the slots so far (once the line is high) *)
            emit (S.bnot stop) "rx_status" (st 1 (S.of_int ~width:12 !k));
            alive := S.band !alive stop;
            if !phase = `Code then (
              emit (S.bnot (S.eq data sc)) "rx_status" (st 4 (S.concat (S.zero 4) data));
              alive := S.band !alive (S.eq data sc);
              phase := `Slot)
            else (
              incr k;
              let kk = S.of_int ~width:17 !k in
              let lo = S.zext first 17 and hi = S.add (S.zext first 17) (S.zext footprint 17) in
              let inside = S.band (S.ule lo kk) (if !mutant then S.ule kk hi else S.ult kk hi) in
              emit inside "rx_slots" data);
            go (skip_bits 10 l))
      | _ :: r -> go r
    and skip_bits n l = if n = 0 then l else match l with Bit _ :: r -> skip_bits (n - 1) r | _ :: r -> skip_bits n r | [] -> [] in
    go p.toks;
    [ ("never drives the line", all (List.map (fun (b : bit) -> S.bnot b.oe) bs));
      ( "host words: Short_mab; START code other than ours -> Other_code; slot k in [first_slot, first_slot + footprint) -> its byte (LSB first); a stop bit 0 -> Framing_error",
        expect_words ~prefix:cut !exp (pushed_all p.toks) ) ]
end

let all ?(only = []) () =
  let want n = only = [] || List.mem n only in
  let run ?assume n claim m =
    if not (want n) then []
    else
      let r = check ?assume (subject n) ~claim m in
      mutant := true;
      let t = check ?assume (subject n) ~claim m in
      mutant := false;
      let teeth =
        { r with R.claim = "teeth: the monitor with one error is refuted"; bound = t.bound; time = t.time;
          status = (match t.status with R.Refuted _ -> R.Proved | R.Proved -> R.Refuted "the mutated monitor passed: the claim may be vacuous" | s -> s) }
      in
      [ r; teeth ]
  in
  run "uart_tx" "8E1 encoder: every byte popped is sent exactly" Uart.tx
  @ run "uart_rx" "8E1 decoder: valid char -> its byte; bad parity/stop -> error word" Uart.rx
  @ run "spi_target" "mode 0 register target: command, writes to host, reads from host, CS anywhere" Spi.target
  @ run "spi_ctrl" "mode 0 controller: CS frames 8 bits MSB first, both ways" Spi.controller
  @ run "can_rx" "receiver: F decoded and delivered, ACK driven; a single flipped bit never delivers another frame" (Can.rx Can.base)
  @ run "can_rx_ext" "receiver, extended remote frame: as can_rx" (Can.rx Can.remote)
  @ run "can_tx" "transmitter: F encoded and stuffed, EOF; ACK error; bit error; arbitration loss stops driving" (Can.tx Can.base)
  @ run "can_tx_ext" "transmitter, extended, DLC 9: as can_tx (8 data bytes)" (Can.tx Can.ext)
  @ run "can_arb" "arbitration lost: stop driving at the bit, ACK the winner, deliver it, ours stays pending" (Can.arb Can.loser Can.winner)
  @ run ~assume:I2c.assume "i2c_target" "target: address ACK, register writes to the host, reads from the host, NACK ends; START/STOP anywhere" I2c_target.target
  @ run "ow_command" "reset/presence, ROM command LSB first, ROM id, writes, reads, CRC-8, strong pullup" Onewire.command
  @ run "ow_search" "search: F0/EC, per id bit two reads and the direction written" Onewire.search
  @ run "qspi_read" "1-1-4 fast read: CS#, 6Bh, address, dummy, data bytes" Qspi.read
  @ run "qspi_poll" "status poll: CS#, 05h, WIP" Qspi.poll
  @ run "dmx_tx" "transmitter: BREAK, MAB, START code + slots 8N2 LSB first, <= 512" Dmx.tx
  @ run "dmx_rx" "receiver: START code filter, slot window, framing, short MAB" Dmx.rx
  @ run ~assume:I2c.assume "i2c_ctrl" "register read: S addr A reg A Sr addr A data N P; NACK, arbitration, busy, stretch" I2c.read_register
  @ (if List.mem "advisory" only then run "uart_rx" "ADVISORY false start rejected" Uart.rx_false_start else [])

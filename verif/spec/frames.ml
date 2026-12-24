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

let subjects : (string * subject) list =
  [ ("uart_tx", { board = "uart"; inst = "transmitter"; tx = "send_bytes"; bound = Printf.sprintf "%d characters" depth; fuel = 200 * depth; cuts = false; stop_after = depth });
    ("uart_rx", { board = "uart"; inst = "receiver"; tx = "receive_bytes"; bound = Printf.sprintf "%d characters" depth; fuel = 200 * depth; cuts = false; stop_after = depth });
    ( "spi_target",
      { board = "spi_pair"; inst = "spi_target#1"; tx = "serve"; bound = Printf.sprintf "%d bytes, CS anywhere" (depth + 1); fuel = 300 * depth; cuts = true; stop_after = depth } );
    ("spi_ctrl", { board = "spi_ctrl"; inst = "spi_controller"; tx = "exchange"; bound = "1 byte (the transaction)"; fuel = 400; cuts = false; stop_after = 99 });
    ("i2c_ctrl", { board = "i2c_pair"; inst = "i2c_node#1"; tx = "read_register"; bound = "the transaction; target role to its first state"; fuel = 2000; cuts = false; stop_after = 0 }) ]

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
  @ run ~assume:I2c.assume "i2c_ctrl" "register read: S addr A reg A Sr addr A data N P; NACK, arbitration, busy, stretch" I2c.read_register
  @ (if List.mem "advisory" only then run "uart_rx" "ADVISORY false start rejected" Uart.rx_false_start else [])

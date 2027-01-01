(* Our frame monitors against sigrok on the same random traces (r5 W10c):
   a check of our reading of each standard (verif/spec/frames.ml, the one
   definition the layer 3a proofs use: Core_frames) against an
   independent one. Each case is a random message on a line, sometimes
   with one fault (a bit flipped on the wire, a host word that is not the
   wire's, a stop bit low, a word missing); the same bits are both the
   monitor's tokens (Frame_tok: concrete, so each claim evaluates to a
   constant) and the waveform the bench plays (no chip: the line alone).
   The note "verdict" is the monitor's (accept, or the first claim that
   fails); the Python side (checks/frames_vs.py) decodes the waveform with
   sigrok and requires its verdict to be the same: the host words are the
   wire's exactly, with no decoder error.

   Notes: "verdict", "fault", and the host words the monitor saw ("pops",
   "pushes": hex, in order), the bit time ("bit") and per protocol its
   params. *)
open Harness
module S = Jsverif.Smt
module T = Frame_tok
module F = Frames
module M = Models

let verdict claims =
  match List.find_opt (fun (_, t) -> S.const_string (S.eval (fun _ -> None) t) <> Some "1") claims with
  | None -> "accept"
  | Some (c, _) -> "reject: " ^ c

let k8 v = S.of_int ~width:8 v
let hexs l = String.concat " " (List.map (Printf.sprintf "%x") l)

(* the line as the bench plays it: [bits] from cycle [at], [bit] cycles
   each, idle high before and after *)
let line_bench name ~bit ~at ?(tail = 20) (levels : bool list) =
  let n = at + (bit * (List.length levels + tail)) in
  let w = M.wave n true in
  List.iteri (fun i v -> M.set w (at + (bit * i)) v) levels;
  M.set w (at + (bit * List.length levels)) true;
  let bn = bench [] [ (name, []) ] in
  drive bn name (M.play w);
  run bn n

(* a token bit we drive / we read *)
let driven v = T.Bit { line = "tx/rx"; oe = S.tru; tx = S.of_bool v; rx = S.of_bool v }
let read v = T.Bit { line = "tx/rx"; oe = S.fls; tx = S.tru; rx = S.of_bool v }

(* ---- UART 8E1 ---- *)

let parity b = List.length (List.filter (fun i -> (b lsr i) land 1 = 1) (List.init 8 Fun.id)) mod 2 = 1
let char_bits b = (false :: List.init 8 (fun i -> (b lsr i) land 1 = 1)) @ [ parity b; true ]

(* our transmitter's frame: the bytes popped, the wire *)
let uart_tx st =
  let n = Scen.int_in st 1 4 in
  let data = Scen.bytes st n in
  let wire = ref (List.concat_map char_bits data) and pops = ref data in
  let fault =
    match Random.State.int st 6 with
    | 0 -> let k = Random.State.int st (List.length !wire) in wire := List.mapi (fun i v -> if i = k then not v else v) !wire; Printf.sprintf "wire bit %d flipped" k
    | 1 -> let k = Random.State.int st n in pops := List.mapi (fun i v -> if i = k then v lxor (1 lsl Random.State.int st 8) else v) !pops; Printf.sprintf "popped byte %d not the wire's" k
    | 2 when n > 1 -> pops := List.filteri (fun i _ -> i < n - 1) !pops; "a character more than popped"
    | _ -> "none"
  in
  let toks = List.map (fun b -> T.Popped ("tx_data", k8 b)) !pops @ List.map driven !wire in
  let p = { T.variant = 0; pc = []; toks; ending = Done; vars = []; env = [] } in
  Tap.note "verdict" (verdict (F.Uart.tx p));
  Tap.note "fault" fault;
  Tap.note "pops" (hexs !pops);
  Tap.notef "bit" "%d" 20;
  line_bench "tx" ~bit:20 ~at:100 !wire

(* our receiver's words for the wire's characters: the byte, 0x101
   parity, 0x102 framing (uart.ml's rx_data) *)
let uart_rx st =
  let n = Scen.int_in st 1 4 in
  let chars =
    List.init n (fun _ ->
        let b = Random.State.int st 256 in
        let c = char_bits b in
        match Random.State.int st 6 with
        | 0 -> List.mapi (fun i v -> if i = 9 then not v else v) c (* parity bad *)
        | 1 -> List.mapi (fun i v -> if i = 10 then false else v) c (* stop low *)
        | _ -> c)
  in
  let word c =
    let a = Array.of_list c in
    let b = List.fold_left (fun acc i -> if a.(1 + i) then acc lor (1 lsl i) else acc) 0 (List.init 8 Fun.id) in
    if not a.(10) then 0x102 else if a.(9) <> parity b then 0x101 else b
  in
  let words = ref (List.map word chars) in
  let fault =
    match Random.State.int st 5 with
    | 0 -> let k = Random.State.int st n in words := List.mapi (fun i v -> if i = k then v lxor (1 lsl Random.State.int st 9) else v) !words; Printf.sprintf "pushed word %d not the wire's" k
    | 1 -> words := List.filteri (fun i _ -> i < n - 1) !words; "a character without its word"
    | _ -> "none"
  in
  let wire = List.concat chars in
  (* a stop bit low: the line must be high again before the next start (as
     a real line idles), so a framing error gets a bit of idle after it *)
  let wire_idle = List.concat_map (fun c -> c @ if List.nth c 10 then [] else [ true; true ]) chars in
  let toks = List.map read wire @ List.map (fun w -> T.Pushed ("rx_data", S.of_int ~width:9 w)) !words in
  let p = { T.variant = 0; pc = []; toks; ending = Done; vars = []; env = [] } in
  Tap.note "verdict" (verdict (F.Uart.rx p));
  Tap.note "fault" fault;
  Tap.note "pushes" (hexs !words);
  Tap.notef "bit" "%d" 20;
  line_bench "rx" ~bit:20 ~at:100 wire_idle

(* ---- DMX512 transmitter: BREAK, MAB, START code + slots, 8N2 ---- *)

let dmx_char b = (false :: List.init 8 (fun i -> (b lsr i) land 1 = 1)) @ [ true; true ]

let dmx_tx st =
  let n = Scen.int_in st 0 6 in
  let code = if Random.State.int st 4 = 0 then Scen.int_in st 1 255 else 0 in
  let slots = code :: Scen.bytes st n in
  let len = ref n and pops = ref slots and wire = ref (List.concat_map dmx_char slots) in
  let fault =
    match Random.State.int st 6 with
    | 0 -> let k = Random.State.int st (List.length !wire) in wire := List.mapi (fun i v -> if i = k then not v else v) !wire; Printf.sprintf "wire bit %d flipped" k
    | 1 -> let k = Random.State.int st (n + 1) in pops := List.mapi (fun i v -> if i = k then v lxor (1 lsl Random.State.int st 8) else v) !pops; Printf.sprintf "popped slot %d not the wire's" k
    | 2 -> len := n + 1; "the length one more than the slots sent"
    | _ -> "none"
  in
  let line = "dmx_tx/dmx_rx" in
  let toks =
    [ T.Drv ("dmx_de", T.High); T.Popped ("tx_lengths", S.of_int ~width:16 !len) ]
    @ List.map (fun b -> T.Popped ("tx_slots", k8 b)) !pops
    @ [ T.Drv ("dmx_tx", T.Low); T.Drv ("dmx_tx", T.High) ]
    @ List.map (fun v -> T.Bit { line; oe = S.tru; tx = S.of_bool v; rx = S.of_bool v }) !wire
  in
  let p = { T.variant = 0; pc = []; toks; ending = Done; vars = []; env = [] } in
  Tap.note "verdict" (verdict (F.Dmx.tx p));
  Tap.note "fault" fault;
  Tap.notef "length" "%d" !len;
  Tap.note "pops" (hexs !pops);
  (* BREAK 176 us, MAB 12 us, then the characters at 250 kbit/s (240 cycles a bit) *)
  let brk = 10560 and mab = 720 and bit = 240 in
  let at = 1000 in
  let n_cyc = at + brk + mab + (bit * (List.length !wire + 40)) in
  let w = M.wave n_cyc true in
  M.set w at false;
  M.set w (at + brk) true;
  List.iteri (fun i v -> M.set w (at + brk + mab + (bit * i)) v) !wire;
  M.set w (at + brk + mab + (bit * List.length !wire)) true;
  let bn = bench [] [ ("dmx", []) ] in
  drive bn "dmx" (M.play w);
  run bn n_cyc

(* ---- SPI mode 0 register target (spi.ml: command byte, bit 7 read) ---- *)

let msb8 v = List.init 8 (fun i -> (v lsr (7 - i)) land 1 = 1)

let spi_target st =
  let rd = Random.State.bool st in
  let cmd = (if rd then 0x80 else 0) lor Random.State.int st 128 in
  let n = Scen.int_in st 0 3 in
  let data = Scen.bytes st n (* MOSI's data bytes (a read's: don't care) *) in
  let reads = Scen.bytes st n (* the host's read_data words *) in
  let miso = ref (List.map (fun _ -> None) (cmd :: data)) (* per byte: driven value, or released *) in
  if rd then miso := None :: List.map (fun v -> Some v) reads;
  let pushes = ref (if rd then [] else List.map (fun b -> (cmd lsl 8) lor b) data) in
  let fault =
    match Random.State.int st 5 with
    | 0 when (not rd) && n > 0 -> let k = Random.State.int st n in pushes := List.mapi (fun i v -> if i = k then v lxor (1 lsl Random.State.int st 16) else v) !pushes; Printf.sprintf "write word %d not the wire's" k
    | 1 when rd && n > 0 -> let k = 1 + Random.State.int st n in let bit = Random.State.int st 8 in miso := List.mapi (fun i v -> if i = k then Option.map (fun x -> x lxor (1 lsl bit)) v else v) !miso; Printf.sprintf "MISO byte %d bit %d flipped" k bit
    | 2 when (not rd) && n > 0 -> pushes := List.filteri (fun i _ -> i < n - 1) !pushes; "a write byte without its word"
    | 3 when not rd -> miso := List.mapi (fun i v -> if i = 0 then Some 0x5A else v) !miso; "MISO driven during the command"
    | _ -> "none"
  in
  let bytes = cmd :: data in
  let line = "miso/mosi" in
  let toks =
    [ T.Waited ("falls(cs_n)", true) ]
    @ List.concat
        (List.mapi
           (fun k (mo, mi) ->
             let popped = if rd && k >= 1 then [ T.Popped ("read_data", k8 (List.nth reads (k - 1))) ] else [] in
             let mib = match mi with Some v -> List.map (fun b -> Some b) (msb8 v) | None -> List.init 8 (fun _ -> None) in
             popped
             @ List.map2 (fun r d -> match d with Some b -> T.Bit { line; oe = S.tru; tx = S.of_bool b; rx = S.of_bool r } | None -> T.Bit { line; oe = S.fls; tx = S.tru; rx = S.of_bool r }) (msb8 mo) mib
             @ if (not rd) && k >= 1 && k - 1 < List.length !pushes then [ T.Pushed ("writes", S.of_int ~width:16 (List.nth !pushes (k - 1))) ] else [])
           (List.combine bytes !miso))
  in
  let p = { T.variant = 0; pc = []; toks; ending = Again "Command"; vars = []; env = [] } in
  Tap.note "verdict" (verdict (F.Spi.target p));
  Tap.note "fault" fault;
  Tap.note "pushes" (hexs !pushes);
  Tap.note "reads" (hexs reads);
  (* the bus: CS low, 8 clocks a byte (SCK 20 cycles: MOSI / MISO set at the fall, sampled at the rise), CS high *)
  let half = 10 and at = 100 in
  let nb = List.length bytes in
  let n_cyc = at + (2 * half * 8 * nb) + 200 in
  let sck = M.wave n_cyc false and mosi = M.wave n_cyc true and misow = M.wave n_cyc true and cs = M.wave n_cyc true in
  M.set cs (at - 20) false;
  List.iteri
    (fun k (mo, mi) ->
      List.iteri
        (fun i b ->
          let t = at + (2 * half * ((8 * k) + i)) in
          M.set mosi t b;
          M.set misow t (match mi with Some v -> List.nth (msb8 v) i | None -> true);
          M.set sck (t + half) true;
          M.set sck (t + (2 * half)) false)
        (msb8 mo))
    (List.combine bytes !miso);
  M.set cs (at + (2 * half * 8 * nb) + 20) true;
  M.set misow (at + (2 * half * 8 * nb)) true;
  let bn = bench [] [ ("sck", []); ("mosi", []); ("miso", []); ("cs_n", []) ] in
  drive bn "sck" (M.play sck);
  drive bn "mosi" (M.play mosi);
  drive bn "miso" (M.play misow);
  drive bn "cs_n" (M.play cs);
  run bn n_cyc

let () =
  Scen.register "frames_spi_target" spi_target;
  Scen.register "frames_dmx_tx" dmx_tx;
  Scen.register "frames_uart_tx" uart_tx;
  Scen.register "frames_uart_rx" uart_rx

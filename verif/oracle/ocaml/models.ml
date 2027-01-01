(* The board tests' bench models the oracle's scenarios reuse (r5 W10c:
   moved from dsl/interp/test t_examples, t_fanout_misc, t_fanout_pulse,
   t_fanout_sync with the old DSL; unchanged but for the core benches).
   Each is a model of the other side, not a protocol program. *)
open Harness
module B = Hardcaml.Bits
module P = E2e_peers.Peers

let lsb_bits n v = List.init n (fun i -> (v lsr i) land 1 = 1)
let msb_bits n v = List.init n (fun i -> (v lsr (n - 1 - i)) land 1 = 1)
let of_lsb_bits l = List.fold_left (fun (acc, i) b -> ((if b then acc lor (1 lsl i) else acc), i + 1)) (0, 0) l |> fst
let of_msb_bits l = List.fold_left (fun acc b -> (acc lsl 1) lor if b then 1 else 0) 0 l

(* A waveform an outside driver plays: one level per cycle, kept after the end. *)
let wave n init = Array.make n init

let set w c v =
  for i = max 0 c to Array.length w - 1 do
    w.(i) <- v
  done

let play w c = Some { I.value = w.(min c (Array.length w - 1)); enable = true }

(* A net's level in cycle [c], from its edges. *)
let level_at bn name ~init c = List.fold_left (fun l (t, v) -> if t <= c then v else l) init (edges bn name)
type spi_model = { sck : bool array; mosi : bool array; cs : bool array array }

let spi_xfer m ~half ~at ~cs bytes =
  List.iter (fun i -> set m.cs.(i) at false) cs;
  let bs = List.concat_map (msb_bits 8) bytes in
  List.iteri
    (fun k b ->
      let f = at + half + (2 * half * k) in
      set m.mosi f b;
      set m.sck (f + half) true;
      set m.sck (f + (2 * half)) false)
    bs;
  let e = at + half + (2 * half * List.length bs) in
  List.iter (fun i -> set m.cs.(i) (e + half) true) cs;
  List.init (List.length bs) (fun k -> at + (2 * half) + (2 * half * k))


(* ---- t_fanout_pulse / t_fanout_misc ---- *)
let fast_stepper b =
  let wires = Array.map (fun _ -> Array.make I.pins true) b.chips in
  fun () ->
    let outs = Array.map I.outputs b.chips in
    Array.iteri
      (fun c o ->
        let w = wires.(c) in
        for p = 0 to I.pins - 1 do
          let x = o.(p) in
          w.(p) <- (not x.I.enable) || x.I.value
        done)
      outs;
    Array.iteri
      (fun i (_, ends) ->
        let low = ref false in
        List.iter (fun (c, p) -> let x = outs.(c).(p) in if x.I.enable && not x.I.value then low := true) ends;
        (match b.ext.(i) b.now with Some x when x.I.enable && not x.I.value -> low := true | _ -> ());
        let v = not !low in
        List.iter (fun (c, p) -> wires.(c).(p) <- v) ends;
        (match b.last.(i) with Some l when l <> v -> b.edges.(i) <- (b.now, v) :: b.edges.(i) | _ -> ());
        b.last.(i) <- Some v)
      b.nets;
    Array.iteri (fun i c -> ignore (I.step c wires.(i))) b.chips;
    b.now <- b.now + 1

let run_fast b n =
  let st = fast_stepper b in
  for _ = 1 to n do
    List.iter (fun f -> f ()) b.pre;
    st ()
  done

let level b name = match b.last.(net b name) with Some v -> v | None -> true
let pull_low v = if v then Some { I.value = false; enable = true } else None
let bits_msb w v = List.init w (fun i -> (v lsr (w - 1 - i)) land 1 = 1)
let bits_lsb w v = List.init w (fun i -> (v lsr i) land 1 = 1)
let int_lsb l = List.fold_right (fun b acc -> (acc lsl 1) lor if b then 1 else 0) l 0
let int_msb l = List.fold_left (fun acc b -> (acc lsl 1) lor if b then 1 else 0) 0 l
let diffs = function [] -> [] | x :: rest -> List.rev (fst (List.fold_left (fun (acc, p) y -> ((y - p) :: acc, y)) ([], x) rest))
type pc_mode = Listen | Inhibit of int | Rts of int | Tx of int * bool list | Ack

type pc = {
  mutable mode : pc_mode;
  mutable plan : (int * int * bool) list;
  mutable pclk : bool;
  mutable frame : bool list; (* reversed *)
  mutable last_fall : int;
  mutable got : (int * bool * bool) list; (* byte, parity ok, start/stop ok; reversed *)
  mutable acks : int list; (* reversed: cycles where an ACK was seen *)
  mutable clk_low : bool;
  mutable data_low : bool;
  mutable ack_seen : bool;
}

let odd_parity v = List.length (List.filter Fun.id (bits_lsb 8 v)) mod 2 = 0

let ps2_bench plan =
  let bn = bench [ solo "ps2.keyboard_device" ] [ ("clk", [ (0, uio 0) ]); ("data", [ (0, uio 1) ]) ] in
  let m = { mode = Listen; plan; pclk = true; frame = []; last_fall = 0; got = []; acks = []; clk_low = false; data_low = false; ack_seen = false } in
  drive bn "clk" (fun now ->
      (* levels of the cycle before *)
      let clk = level bn "clk" and data = level bn "data" in
      let fell = m.pclk && not clk in
      m.pclk <- clk;
      (match m.mode with
      | Listen ->
          if fell && not m.clk_low then (
            m.frame <- data :: m.frame;
            m.last_fall <- now;
            if List.length m.frame = 11 then (
              let f = List.rev m.frame in
              let d = List.filteri (fun i _ -> i >= 1 && i <= 8) f in
              let v = int_lsb d in
              m.got <- (v, List.nth f 9 = odd_parity v, (not (List.hd f)) && List.nth f 10) :: m.got;
              m.frame <- []));
          if m.frame <> [] && now - m.last_fall > 12000 then m.frame <- [];
          (match m.plan with
          | (t, _, _) :: _ when now >= t && m.frame = [] && now - m.last_fall > 6000 && clk && data ->
              m.clk_low <- true;
              m.mode <- Inhibit (now + 6000)
          | _ -> ())
      | Inhibit t ->
          if now >= t then (
            m.data_low <- true;
            m.mode <- Rts (now + 60))
      | Rts t ->
          if now >= t then (
            m.clk_low <- false;
            match m.plan with
            | (_, v, good) :: rest ->
                m.plan <- rest;
                let p = if good then odd_parity v else not (odd_parity v) in
                m.mode <- Tx (0, bits_lsb 8 v @ [ p ])
            | [] -> m.mode <- Listen)
      | Tx (k, bs) ->
          if fell then (
            if k < 9 then m.data_low <- not (List.nth bs k) else m.data_low <- false;
            m.mode <- (if k = 9 then (m.ack_seen <- false; Ack) else Tx (k + 1, bs)))
      | Ack ->
          if (not data) && not m.ack_seen then (m.ack_seen <- true; m.acks <- now :: m.acks);
          if m.ack_seen && data && clk then (m.mode <- Listen; m.last_fall <- now));
      pull_low m.clk_low);
  drive bn "data" (fun _ -> pull_low m.data_low);
  (bn, m)

(* ---- 1-Wire ---- *)
let crc8 bytes =
  List.fold_left
    (fun c b ->
      let c = ref (c lxor b) in
      for _ = 1 to 8 do
        c := if !c land 1 = 1 then (!c lsr 1) lxor 0x8C else !c lsr 1
      done;
      !c)
    0 bytes

let rom_of bytes7 = let b = bytes7 @ [ crc8 bytes7 ] in Array.init 64 (fun i -> (List.nth b (i / 8) lsr (i mod 8)) land 1 = 1)
let rom_bits64 rom = B.concat_msb (List.init 64 (fun i -> B.of_bool rom.(63 - i)))

(* A device at standard speed (AN126), on the net level of the cycle
   before. Reset: the bus low for 400 us or more (the master holds 480);
   30 us after the release it pulls low for 120 us (presence; the master
   reads at 70 us). A slot starts at the master's fall: the device reads
   the bus 30 us (1800 cycles) after it (a master's 0 is low 60 us, a 1
   6 us), or sends a 0 by holding the bus low until then (the master reads
   at 14.9 us). ROM commands CC (skip), 55 (match), F0 (search, AN187);
   function BE sends [scratch] (bytes, LSB first). *)
type ow = {
  rom : bool array;
  mutable scratch : int list;
  mutable mode : [ `Off | `Read of int * bool list * (bool list -> unit) | `Write of bool list * (unit -> unit) ];
  mutable prev : bool;
  mutable line_fell : int;
  mutable hold : int; (* drive low before this cycle *)
  mutable presence : int * int;
  mutable sample : int;
  mutable log : string list;
}

let ow_device rom scratch =
  { rom; scratch; mode = `Off; prev = true; line_fell = 0; hold = 0; presence = (-1, -1); sample = -1; log = [] }

let byte_of bs = List.fold_left (fun (a, i) b -> ((if b then a lor (1 lsl i) else a), i + 1)) (0, 0) bs |> fst

let rec ow_rom d =
  d.mode <-
    `Read
      ( 8,
        [],
        fun bs ->
          let cmd = byte_of bs in
          d.log <- Printf.sprintf "rom %02X" cmd :: d.log;
          match cmd with
          | 0xCC -> ow_func d
          | 0x55 ->
              d.mode <-
                `Read
                  ( 64,
                    [],
                    fun bs ->
                      if Array.to_list d.rom = bs then (d.log <- "matched" :: d.log; ow_func d)
                      else (d.log <- "not me" :: d.log; d.mode <- `Off) )
          | 0xF0 -> ow_search d 0
          | _ -> d.mode <- `Off )

and ow_func d =
  d.mode <-
    `Read
      ( 8,
        [],
        fun bs ->
          let f = byte_of bs in
          d.log <- Printf.sprintf "func %02X" f :: d.log;
          if f = 0xBE then d.mode <- `Write (List.concat_map (bits_lsb 8) d.scratch, fun () -> d.mode <- `Off) else d.mode <- `Off )

and ow_search d i =
  if i = 64 then (d.log <- "searched" :: d.log; d.mode <- `Off)
  else
    d.mode <-
      `Write
        ( [ d.rom.(i); not d.rom.(i) ],
          fun () ->
            d.mode <-
              `Read (1, [], fun bs -> if List.hd bs = d.rom.(i) then ow_search d (i + 1) else (d.log <- Printf.sprintf "out at %d" i :: d.log; d.mode <- `Off))
        )

(* One cycle [c]: [l] the bus in c - 1. True: drive low in c. *)
let ow_tick d c l =
  let t = c - 1 in
  let p0, p1 = d.presence in
  let in_presence = t >= p0 && t < p1 + 2 in
  if d.prev && not l then (
    d.line_fell <- t;
    if (not in_presence) && t >= d.hold then
      match d.mode with
      | `Read _ -> d.sample <- t + 1800
      | `Write (b :: rest, k) ->
          if not b then d.hold <- t + 1800;
          if rest = [] then k () else d.mode <- `Write (rest, k)
      | `Write ([], k) -> k ()
      | `Off -> ());
  if l && (not d.prev) && t - d.line_fell >= 24_000 then (
    (* a reset: presence, then a ROM command *)
    d.presence <- (t + 1800, t + 1800 + 7200);
    d.hold <- 0;
    d.sample <- -1;
    ow_rom d);
  if t = d.sample then (
    d.sample <- -1;
    match d.mode with
    | `Read (n, acc, k) ->
        let acc = acc @ [ l ] in
        if List.length acc = n then k acc else d.mode <- `Read (n, acc, k)
    | _ -> ());
  d.prev <- l;
  let p0, p1 = d.presence in
  c < d.hold || (c >= p0 && c < p1)

let ow_bench devs =
  let bn = bench [ solo "onewire.onewire_master" ] [ ("dq", [ (0, uio 0) ]); ("spu", [ (0, uo 0) ]) ] in
  let dq = net bn "dq" in
  drive bn "dq" (fun c ->
      let l = match bn.last.(dq) with Some v -> v | None -> true in
      let low = List.fold_left (fun acc d -> ow_tick d c l || acc) false devs in
      if low then Some { I.value = false; enable = true } else None);
  (bn, chip bn 0)

let ow_run bn c tr =
  I.start c "onewire_master" tr;
  let step = fast_stepper bn in
  step ();
  let n = ref 0 in
  while I.status c "onewire_master" = I.Busy do
    if !n > 3_000_000 then failwith "1-wire: master still busy";
    step ();
    incr n
  done;
  (* the end's rest reaches the pins a cycle later *)
  step ();
  step ()

(* ---- USB ---- *)
type ustage = Tx of (bool * bool) list | Gap of int | Rx of int * (upkt -> unit)

and upkt = { sop : int; se0 : int; j_at : int; bits : bool list; stuff_ok : bool; on_grid : bool }

let usb_j = (false, true) and usb_k = (true, false) and usb_se0 = (false, false)

let usb_crc5 bits =
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr 4) land 1 = 1) in ((r lsl 1) lxor if f then 0x05 else 0) land 0x1F) 0x1F bits in
  bits_msb 5 (r lxor 0x1F)

let usb_crc16 bits =
  let r = List.fold_left (fun r b -> let f = b <> ((r lsr 15) land 1 = 1) in ((r lsl 1) lxor if f then 0x8005 else 0) land 0xFFFF) 0xFFFF bits in
  bits_msb 16 (r lxor 0xFFFF)

let pid_bits p = bits_lsb 8 ((lnot p land 0xF) lsl 4 lor p)
let sync_bits = bits_lsb 8 0x80
let token pid ~addr ~endp = let f = bits_lsb 7 addr @ bits_lsb 4 endp in sync_bits @ pid_bits pid @ f @ usb_crc5 f
let data_pkt pid bytes = let d = List.concat_map (bits_lsb 8) bytes in sync_bits @ pid_bits pid @ d @ usb_crc16 d
let handshake_pkt pid = sync_bits @ pid_bits pid

let rec bytes_of = function
  | [] -> []
  | l -> byte_of (List.filteri (fun i _ -> i < 8) l) :: bytes_of (List.filteri (fun i _ -> i >= 8) l)

(* Stuff, NRZI from J, then EOP. *)
let usb_states bits =
  let rec stuff run = function
    | [] -> if run = 6 then [ false ] else []
    | b :: rest -> if run = 6 then false :: stuff 0 (b :: rest) else b :: stuff (if b then run + 1 else 0) rest
  in
  let _, l = List.fold_left (fun (lv, acc) b -> let lv = if b then lv else if lv = usb_j then usb_k else usb_j in (lv, lv :: acc)) (usb_j, []) (stuff 0 bits) in
  List.rev l @ [ usb_se0; usb_se0; usb_j ]

let unstuff bits =
  let rec go run ok = function
    | [] -> ([], ok)
    | b :: rest ->
        if run = 6 then go 0 (ok && not b) rest
        else let l, ok = go (if b then run + 1 else 0) ok rest in (b :: l, ok)
  in
  go 0 true bits

(* The host: its stages, driving or reading the bus a cycle at a time. *)
type uhost = {
  mutable stages : ustage list;
  mutable since : int;
  mutable sop : int;
  mutable states : (bool * bool) list;
  mutable se0_at : int;
  mutable trans : int list;
  mutable prev : bool * bool;
}

let usb_drive h now =
  match h.stages with
  | Tx l :: _ -> let k = (now - h.since) / 40 in if k < List.length l then Some (List.nth l k) else None
  | _ -> None

let next_stage h now = h.stages <- List.tl h.stages; h.since <- now + 1; h.sop <- -1; h.states <- []; h.se0_at <- -1; h.trans <- []

let usb_observe h now lv =
  (match h.stages with
  | Tx l :: _ -> if now - h.since + 1 >= 40 * List.length l then next_stage h now
  | Gap n :: _ -> if now - h.since + 1 >= n then next_stage h now
  | Rx (timeout, k) :: _ ->
      if lv <> h.prev then h.trans <- now :: h.trans;
      if h.sop < 0 then (
        if lv = usb_k then (h.sop <- now; h.trans <- [ now ])
        else if now - h.since > timeout then (k { sop = -1; se0 = -1; j_at = -1; bits = []; stuff_ok = false; on_grid = false }; next_stage h now))
      else if h.se0_at < 0 then (
        if (now - h.sop) mod 40 = 20 then h.states <- h.states @ [ lv ];
        if lv = usb_se0 then h.se0_at <- now)
      else if lv = usb_j then (
        let levels = List.filter (fun s -> s <> usb_se0) h.states in
        let _, raw = List.fold_left (fun (p, acc) s -> (s, (s = p) :: acc)) (usb_j, []) levels in
        let bits, stuff_ok = unstuff (List.rev raw) in
        (* the J after SE0 is timed by the EOP's hold and drives, not the grid *)
        let on_grid = List.for_all (fun t -> t > h.se0_at || (t - h.sop) mod 40 = 0) h.trans in
        k { sop = h.sop; se0 = h.se0_at; j_at = now; bits; stuff_ok; on_grid };
        next_stage h now)
  | [] -> ());
  h.prev <- lv

(* One chip and the host: D+ on uio 0, D- on uio 1. *)
let usb_run c h ~cycles =
  let conflicts = ref 0 in
  let lv = Array.make I.pins true in
  for _ = 1 to cycles do
    let now = I.cycle c in
    let o = I.outputs c in
    let dp, dm =
      match usb_drive h now with
      | Some (p, m) ->
          if o.(16).I.enable || o.(17).I.enable then incr conflicts;
          (p, m)
      | None ->
          ((if o.(16).I.enable then o.(16).I.value else false), if o.(17).I.enable then o.(17).I.value else true)
    in
    lv.(16) <- dp;
    lv.(17) <- dm;
    ignore (I.step c lv);
    usb_observe h now (dp, dm)
  done;
  !conflicts

(* A bus reset (SE0 for 10 us: the device sees reset after 2.5 us,
   7.1.7.5; a host holds it 10 ms, shortened here), then a control
   transfer's SETUP stage to address 0 (GET_DESCRIPTOR, wLength 64: the
   well-known capture C3 80 06 00 01 00 00 40 00 DD 94) and ACK; an IN on
   EP0 with a 4-byte packet queued (DATA1, the toggle after SETUP, 8.5.3)
   and the host's ACK; an IN on EP1 with nothing queued: NAK. *)
(* ---- I2S ---- *)
let i2s_codec bn ~left ~right =
  let sck = pin bn "sck" and ws = pin bn "ws" and sd = pin bn "sd_in" in
  let j = ref 40 and started = ref false and got = ref [] and cur = ref 0 in
  let frame = ref (-1) in
  let sample s f = let l = if s = 0 then left else right in if f >= 0 && f < List.length l then List.nth l f else 0 in
  ws := Some true;
  sd := Some false;
  sck := Some true;
  let tick () =
    let t = bn.now in
    sck := Some (t mod 40 >= 20);
    if t mod 40 = 1 then (
      j := (!j + 1) mod 64;
      if !j = 0 then incr frame;
      let s = !j / 32 and p = !j mod 32 in
      sd := Some (p < 24 && (sample s !frame lsr (23 - p)) land 1 = 1);
      ws := Some ((!j + 1) mod 64 >= 32);
      if !j = 63 then started := true);
    if t mod 40 = 20 && !started then (
      (* a rise: read the chip's bit j *)
      let p = !j mod 32 in
      if p < 24 then cur := (!cur lsl 1) lor if lvl bn "sd_out" then 1 else 0;
      if p = 23 then (got := (!j / 32, !cur) :: !got; cur := 0))
  in
  (tick, fun () -> List.rev !got)


(* ---- the benches the scenarios share ---- *)

(* 10BASE-T, t_examples.ml's: two ethernet boards, each chip's rd the
   other's td while its td_en is high (idle low) *)
let eth_bench () =
  let p = multi "ethernet" in
  let td = at p "eth_tx" "td" and en = at p "eth_tx" "td_en" in
  let rd = at p "eth_tx" "rd" and rd2 = at p "eth_rx" "rd" in
  let bn =
    bench [ p; p ]
      [ ("a_td", [ (0, td) ]); ("a_en", [ (0, en) ]); ("b_td", [ (1, td) ]); ("b_en", [ (1, en) ]); ("a_rd", [ (0, rd); (0, rd2) ]); ("b_rd", [ (1, rd); (1, rd2) ]) ]
  in
  let pair k _ = let o = I.outputs (chip bn k) in Some { I.value = o.(en).value && o.(td).value; enable = true } in
  drive bn "b_rd" (pair 0);
  drive bn "a_rd" (pair 1);
  bn

(* a frame for eth_tx: its length, then its bytes two a word, low first
   (eth10.ml: the host driver's packing), as room allows *)
let queue_frame bn c bytes =
  ignore (I.push c "eth_tx" "tx_length" (bits 16 (List.length bytes)));
  let rec words = function a :: b :: r -> (a lor (b lsl 8)) :: words r | [ a ] -> [ a ] | [] -> [] in
  flow bn c "eth_tx" "tx_bytes" (List.map (bits 16) (words bytes))

(* a transaction runs ([sd_run]: from its start; the cycle it started) *)
let busy c m = I.status c m = I.Busy

let sd_run bn c m tick name =
  I.start c m name;
  let from = bn.now in
  tick ();
  step bn;
  sim bn ~until:(fun () -> not (busy c m)) tick;
  from

(* DALI: the controller and monitor on one bus with the gear model *)
let dali_bench ~answers ~collide =
  let b = board "dali" [ "dali.controller"; "dali.monitor" ] in
  let bn = bench [ b ] [ ("bus", [ (0, at b "controller" "dali_tx"); (0, at b "controller" "dali_rx"); (0, at b "monitor" "dali_rx") ]) ] in
  ignore (peer ~auto:true bn (P.dali_gear ~answers ~collide));
  bn

(* NEC IR: the transmitter, an ideal demodulator (low while a carrier is
   present: ir_out high in some cycle of [t - 1052, t]), the receiver *)
let ir_bench () =
  let b = board "ir_nec" [ "ir.ir_tx"; "ir.ir_rx" ] in
  let bn = bench [ b ] [ ("ir", [ (0, at b "ir_tx" "ir_out") ]); ("dem", [ (0, at b "ir_rx" "ir_in") ]) ] in
  let last_high = ref (-100_000) in
  drive bn "dem" (fun now ->
      if level bn "ir" then last_high := now;
      pull_low (now - !last_high <= 1052));
  bn

(* ---- Wiegand ---- *)
type wpulse = { at : int; line : int; width : int }

let h10301 ?(bad_parity = false) fac card =
  let mid = bits_msb 8 fac @ bits_msb 16 card in
  let x l = List.fold_left ( <> ) false l in
  let pe = x (List.filteri (fun i _ -> i < 12) mid) and po = not (x (List.filteri (fun i _ -> i >= 12) mid)) in
  ((if bad_parity then not pe else pe) :: mid) @ [ po ]

let wiegand_bench pulses =
  let bn = bench [ solo "misc.wiegand_reader" ] [ ("d0", [ (0, ui 0) ]); ("d1", [ (0, ui 1) ]) ] in
  let on line c = List.exists (fun p -> p.line = line && c >= p.at && c < p.at + p.width) pulses in
  drive bn "d0" (fun c -> if on 0 c then Some { I.value = false; enable = true } else None);
  drive bn "d1" (fun c -> if on 1 c then Some { I.value = false; enable = true } else None);
  let c = chip bn 0 in
  I.start c "wiegand_reader" "read_cards";
  (bn, c)

let frame_pulses ~at bs = List.mapi (fun k b -> { at = at + (12000 * k); line = (if b then 1 else 0); width = 3000 }) bs

(* Run to [until], logging (cycle, word) of each report as it is pushed. *)
let reports bn c until =
  let log = ref [] and step = fast_stepper bn in
  while bn.now < until do
    step ();
    match I.pop ~w:32 c "wiegand_reader" "rx_cards" with Some w -> log := (bn.now - 1, int w) :: !log | None -> ()
  done;
  List.rev !log

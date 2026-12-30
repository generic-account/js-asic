(* Board tests: fanout boards cec, dali, ir_nec, ps2. Each board's own
   program runs against a partner: a second chip (CEC), or a behavioural
   model written here (a DALI control gear, an IR demodulator, a PS/2 PC),
   and the data and key edges are checked against the standard the
   protocol's source comment cites. Cycles are 60 MHz; what an engine
   issues in n is on the wire in n + 1, and it sees the wire of n - 2. *)
open Protodsl
open Harness
module I = Dut.Interp
module B = Hardcaml.Bits

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio

(* Harness.step without the allocations (as in t_fanout_misc): the same
   nets, outside drivers and edge log; nets are resolved in order, so an
   outside driver of a later net sees an earlier net's level of this cycle
   in [b.last]. *)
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
let show_bool = string_of_bool
let show_bools l =String.concat "" (List.map (fun b -> if b then "1" else "0") l)
let bits_msb w v = List.init w (fun i -> (v lsr (w - 1 - i)) land 1 = 1)
let bits_lsb w v = List.init w (fun i -> (v lsr i) land 1 = 1)
let int_lsb l = List.fold_right (fun b acc -> (acc lsl 1) lor if b then 1 else 0) l 0
let int_msb l = List.fold_left (fun acc b -> (acc lsl 1) lor if b then 1 else 0) 0 l
let diffs = function [] -> [] | x :: rest -> List.rev (fst (List.fold_left (fun (acc, p) y -> ((y - p) :: acc, y)) ([], x) rest))
let all_in lo hi l = l <> [] && List.for_all (fun x -> x >= lo && x <= hi) l
let range l = match l with [] -> "[]" | _ -> Printf.sprintf "%d..%d (%d)" (List.fold_left min max_int l) (List.fold_left max min_int l) (List.length l)

(* The level of a net in cycle [t], from its edge list (high before the first). *)
let level_at es t = List.fold_left (fun lv (c, v) -> if c <= t then v else lv) true es

(* Lows of an edge list: (fall, width). *)
let lows es =
  let rec go = function
    | (f, false) :: ((r, true) :: _ as rest) -> (f, r - f) :: go rest
    | _ :: rest -> go rest
    | [] -> []
  in
  go es

(* ---------------- CEC ---------------- *)

(* HDMI 1.4b CEC 5.2 (bit timing, the initiator's nominal values and the
   follower's limits): a start bit low 3.7 ms (3.5..3.9) in 4.5 ms
   (4.3..4.7); a 0 low 1.5 ms (1.3..1.7), a 1 low 0.6 ms (0.4..0.8), a bit
   2.4 ms (2.05..2.75); sampled 1.05 ms after the fall. In cycles: start
   low 222000 (210000..234000), period 270000 (258000..282000); 0: 90000
   (78000..102000); 1: 36000 (24000..48000); a bit 144000 (123000..165000).

   Two cec_boards on one open-drain wire, both with a message queued at
   reset. A (logical address 4) sends 4 -> 1, data 0x36 (Standby); B
   (address 1) sends 1 -> 4, data 0x8F (Give Device Power Status). Both
   wait 5 bit periods of free line (CEC 9.1: 720000 cycles since reset,
   the [stable] counting from reset), so they start together; CEC 9.2:
   the initiator address arbitrates, 0 wins: 0001 beats 0100 at its
   second bit (A sends a 1, reads a 0). A goes on as a follower (won = 0),
   finds the message is for it, ACKs both blocks (pulls the ACK slot to
   0) and hands them to the host: first(1) EOM(1) byte(8) = 0x214, 0x18F.
   B reports sent 0 (acknowledged). A tries again after the line is free
   for 5 bit periods (its [free_bits 5] on losing) and B, now a follower,
   ACKs it: B's incoming 0x241, 0x136; A's sent 0.

   The low phases of B's message, in wire order: start; header 0x14 =
   0001 0100 (MSB first); EOM 0; ACK 0 (A pulls); 0x8F = 1000 1111; EOM 1;
   ACK 0 (A pulls). *)
let cec () =
  print_endline "cec: two cec_boards on one wire; simultaneous starts, arbitration, ACKs, the loser's retry";
  let p = Proto.ir Cec.cec_board in
  let bn = bench [ p; p ] [ ("cec", [ (0, uio 0); (1, uio 0) ]) ] in
  let a = chip bn 0 and b = chip bn 1 and d = "cec_device" in
  let msg hdr data = B.concat_msb [ bits 4 1; bits 8 hdr; bits 8 data; B.zero 112 ] in
  I.write a d "my_addr" (bits 4 4);
  I.write b d "my_addr" (bits 4 1);
  ignore (I.push a d "outgoing" (msg 0x41 0x36));
  ignore (I.push b d "outgoing" (msg 0x14 0x8F));
  I.start a d "device";
  I.start b d "device";
  run_fast bn 8_500_000;
  check_eq "A: incoming (B's message)" show_hexes [ 0x214; 0x18F ] (drain a d "incoming");
  check_eq "B: incoming (A's retry)" show_hexes [ 0x241; 0x136 ] (drain b d "incoming");
  check_eq "A: sent (acknowledged, after losing once)" show_ints [ 0 ] (drain a d "sent");
  check_eq "B: sent" show_ints [ 0 ] (drain b d "sent");
  check_eq "both still serving" show_status I.Busy (I.status a d);
  let ls = lows (edges bn "cec") in
  Printf.printf "  (lows: %s)\n" (String.concat " " (List.map (fun (f, w) -> Printf.sprintf "%d+%d" f w) ls));
  check_eq "two messages of start + 20 bits" show_int 42 (List.length ls);
  let m1 = List.filteri (fun i _ -> i < 21) ls and m2 = List.filteri (fun i _ -> i >= 21) ls in
  let value w = w < 63000 (* a short low is a 1 *) in
  let decode m = List.map (fun (_, w) -> value w) (List.tl m) in
  let want hdr data eom2 = bits_msb 8 hdr @ [ false; false ] @ bits_msb 8 data @ [ eom2; false ] in
  check_eq "first message on the wire: 0x14, EOM 0, ACK 0, 0x8F, EOM 1, ACK 0" show_bools (want 0x14 0x8F true) (decode m1);
  check_eq "second message: 0x41, EOM 0, ACK 0, 0x36, EOM 1, ACK 0" show_bools (want 0x41 0x36 true) (decode m2);
  (* start bit: drive low, hold 3.7 ms, drive released: in the old model
     the release lands at the next hold's S, one cycle (the drive) after
     the first hold's E; the core's two At-timed puts are exact (222000) *)
  List.iter
    (fun (n, m) ->
      let f0, w0 = List.hd m in
      check (Printf.sprintf "%s: start bit low 3.7 ms (+ at most the drive's cycle): %d in 222000..222001" n w0) (w0 = 222000 || w0 = 222001);
      let f1 = fst (List.nth m 1) in
      check (Printf.sprintf "%s: start bit period %d in 4.3..4.7 ms" n (f1 - f0)) (f1 - f0 >= 258000 && f1 - f0 <= 282000);
      let periods = diffs (List.map fst (List.tl m)) in
      Printf.printf "  (%s: bit periods %s)\n" n (range periods);
      check (n ^ ": every bit period 2.4 ms (2.05..2.75)") (all_in 123000 165000 periods);
      let zeros = List.filter_map (fun (_, w) -> if value w then None else Some w) (List.tl m)
      and ones = List.filter_map (fun (_, w) -> if value w then Some w else None) (List.tl m) in
      Printf.printf "  (%s: 0 lows %s, 1 lows %s)\n" n (range zeros) (range ones);
      check (n ^ ": 0 low 1.5 ms (1.3..1.7)") (all_in 78000 102000 zeros);
      check (n ^ ": 1 low 0.6 ms (0.4..0.8)") (all_in 24000 48000 ones))
    [ ("message 1", m1); ("message 2", m2) ];
  (* CEC 9.1: before its retry A waits 5 free bit periods (12 ms) after
     the last bit of B's message (its ACK's rise; the bit's end is 0.9 ms
     on: the window counts from the rise, the line high) *)
  let last1 = let f, w = List.nth m1 20 in f + w and f2 = fst (List.hd m2) in
  Printf.printf "  (line free before the retry: %d cycles)\n" (f2 - last1);
  check "retry after >= 5 bit periods of free line (720000)" (f2 - last1 >= 720000 && f2 - last1 < 720000 + 144000)

(* ---------------- DALI ---------------- *)

(* IEC 62386-101 (8.1, 8.2): 1200 bit/s bi-phase, half a bit Te = 416.67
   us = 25000 cycles (a transmitter within 10%), a 1 is low then high, the
   start bit a 1, MSB first; a forward frame to gear is start + 16 bits, a
   backward frame start + 8 bits, sent 5.5..10.5 ms after the forward
   frame (8.x settling); then the bus idle (high) for a stop condition.

   The bus: the controller's dali_tx (uo 0, high at rest) and a control
   gear model, either pulling low wins; dali_rx (ui 0; the monitor's ui 1) is the bus. The
   gear decodes nothing: 7 ms after a frame (the bus quiet that long since
   its last edge) it answers each forward frame with the next of [answers]
   (Manchester at Te). [collide]: at that cycle it pulls the bus low for
   one Te (a second transmitter, 101 9.x).

   Controller: priority 0 waits 14.1 ms (846000 cycles) of idle bus since
   reset; sends QUERY STATUS to short address 0 (0x01 0x90, answer
   expected); reads the answer 0xA5: answers = Ok(0) @: 0xA5. The monitor
   hears both frames: bytes 01 90 A5, sizes 2 then 1. *)
type gear = {
  mutable answers : int list;
  mutable last_edge : int;
  mutable first_edge : int;
  mutable prev : bool;
  mutable sending : (int * bool list) option;
  mutable active : bool;
}

let dali_bench ~answers ~collide =
  let bn = bench [ Proto.ir Dali.dali_board ] [ ("bus", [ (0, uo 0); (0, ui 0); (0, ui 1) ]) ] in
  let te = 25000 in
  (* a peer (Harness.peer): on the RTL its own copy answers the RTL's frames *)
  let gear (w : world) =
    let g = { answers; last_edge = 0; first_edge = 0; prev = true; sending = None; active = false } in
    let p = w.pin "bus" in
    let tick () =
      let now = w.time () in
      (* the bus as of the last cycle *)
      let lv = w.lvl "bus" in
      if lv <> g.prev then (
        if not g.active then g.first_edge <- now;
        g.last_edge <- now;
        g.active <- true);
      g.prev <- lv;
      let coll = match collide with Some c -> now >= c && now < c + te | None -> false in
      let low =
        match g.sending with
        | Some (t0, halves) ->
            let k = (now - t0) / te in
            if k >= List.length halves then (g.sending <- None; g.last_edge <- now; coll) else coll || not (List.nth halves k)
        | None ->
            (if g.active && now - g.last_edge >= 420000 then (
               g.active <- false;
               (* only a whole forward frame (16 bits and more) is answered *)
               match g.answers with
               | x :: rest when g.last_edge - g.first_edge >= 16 * 2 * te ->
                   g.answers <- rest;
                   g.sending <- Some (now + 1, List.concat_map (fun b -> [ not b; b ]) (true :: bits_msb 8 x))
               | _ -> ()));
            coll
      in
      p := if low then Some false else None
    in
    (g, tick)
  in
  ignore (peer ~auto:true bn gear);
  bn

(* The frames on the bus: each from its first fall, until 2 bit times of
   high; its bits, decoded half a bit at a time (1 = low then high), and
   whether every edge is on its Te grid. *)
let dali_frames es =
  let te = 25000 in
  let falls = List.filter_map (fun (c, v) -> if v then None else Some c) es in
  let rec frames = function
    | [] -> []
    | t0 :: _ as l ->
        let inside = List.filter (fun (c, _) -> c >= t0 && c < t0 + (30 * 2 * te)) es in
        (* the frame ends at its last edge followed by >= 2 bits of high *)
        let rec cut acc = function
          | (c, v) :: ((c', _) :: _ as rest) when c' - c < 2 * 2 * te -> cut ((c, v) :: acc) rest
          | (c, v) :: _ -> List.rev ((c, v) :: acc)
          | [] -> List.rev acc
        in
        let fr = cut [] inside in
        let last = fst (List.nth fr (List.length fr - 1)) in
        let nbits = (last - t0 + te) / (2 * te) in
        let bit k =
          let a = level_at es (t0 + (2 * k * te) + (te / 2)) and b = level_at es (t0 + (2 * k * te) + (3 * te / 2)) in
          if (not a) && b then Some true else if a && not b then Some false else None
        in
        let bs = List.init nbits bit in
        let on_grid = List.for_all (fun (c, _) -> (c - t0) mod te = 0) fr in
        (t0, bs, on_grid, last) :: frames (List.filter (fun c -> c > last) l)
  in
  frames falls

let show_frame (t0, bs, g, _) =
  Printf.sprintf "%d:%s%s" t0 (String.concat "" (List.map (function Some true -> "1" | Some false -> "0" | None -> "?") bs)) (if g then "" else "(off grid)")

let dali_cmd = (1 lsl 26) lor 0x0190

let dali () =
  print_endline "dali: controller + monitor vs a control gear model; QUERY STATUS answered 0xA5";
  let bn = dali_bench ~answers:[ 0xA5 ] ~collide:None in
  let c = chip bn 0 in
  I.write c "controller" "priority" (bits 3 0);
  ignore (I.push c "controller" "commands" (bits 27 dali_cmd));
  I.start c "controller" "control";
  I.start c "monitor" "listen";
  run_fast bn 3_000_000;
  check_eq "answers: Ok, 0xA5" show_hexes [ 0xA5 ] (drain c "controller" "answers");
  check_eq "monitor: bytes" show_hexes [ 0x01; 0x90; 0xA5 ] (drain c "monitor" "heard");
  check_eq "monitor: sizes (forward 2, backward 1)" show_ints [ 2; 1 ] (drain c "monitor" "heard_sizes");
  check_eq "controller waiting for the next command" show_status I.Busy (I.status c "controller");
  let es = edges bn "bus" in
  let fr = dali_frames es in
  Printf.printf "  (frames: %s)\n" (String.concat " " (List.map show_frame fr));
  match fr with
  | [ ((t0, bs, g, last) as _f); (t1, bs1, _, _) ] ->
      check_eq "forward frame: start 1, 0x01, 0x90" show_bools (true :: bits_msb 16 0x0190)
        (List.map (function Some b -> b | None -> false) bs);
      check "forward frame: every bit a valid bi-phase symbol" (List.for_all Option.is_some bs);
      check "forward frame: every edge on the Te = 25000 grid (416.67 us)" g;
      (* the settling time: 14.1 ms of idle from reset, then the send's
         setup; the first fall is a few cycles later *)
      Printf.printf "  (first fall at %d)\n" t0;
      check "forward frame after 14.1 ms idle (101 9.x, priority 1: 13.5..14.7 ms)" (t0 >= 846000 && t0 <= 846000 + 100);
      (* the model answers 7 ms after the frame's last edge *)
      check_eq "backward frame: start 1, 0xA5" show_bools (true :: bits_msb 8 0xA5) (List.map (function Some b -> b | None -> false) bs1);
      check (Printf.sprintf "backward frame %d cycles after the forward frame's end" (t1 - last)) (t1 - last >= 420000 && t1 - last <= 420003)
  | _ -> check "two frames on the bus" false

(* A collision (101 9.x): the gear model pulls the bus low for one Te
   over the forward frame's start bit's second half (a 1: low, then high),
   so the controller's [monitored] read, 1/4 bit after the bit's middle,
   reads 0 where it sent 1. It stops and sends a break: low 1.2 .. 1.4
   ms; the drive low lands as the frame releases tx (the change of the
   bit after), the drive high at the next timed step's S, after the
   hold's 78000 cycles and the run after it (drive, two stores, a branch,
   a goto): 78007 = 1.300 ms. Then it waits the settling time (14.1 ms
   of idle bus) again and sends the frame whole; the gear answers that
   one (it answers only whole frames of 16 bits or more). *)
let dali_collision () =
  print_endline "dali: a collision in the forward frame's start bit: break, settle, send again";
  (* the forward frame's first fall is at 846003 (see [dali]): its start
     bit's second half is 871003 .. 896002 *)
  let bn = dali_bench ~answers:[ 0x3C ] ~collide:(Some 871002) in
  let c = chip bn 0 in
  I.write c "controller" "priority" (bits 3 0);
  ignore (I.push c "controller" "commands" (bits 27 dali_cmd));
  I.start c "controller" "control";
  I.start c "monitor" "listen";
  run_fast bn 3_900_000;
  check_eq "answers: Ok, 0x3C (after one collision)" show_hexes [ 0x3C ] (drain c "controller" "answers");
  let es = edges bn "bus" in
  let ls = lows es in
  Printf.printf "  (lows from 846000: %s)\n"
    (String.concat " " (List.map (fun (f, w) -> Printf.sprintf "%d+%d" f w) (List.filteri (fun i _ -> i < 6) ls)));
  (* the start bit's first half, then the model's pull to 896001; the
     frame releases tx at 896002 (issue; the change of bit 1), where the
     break's drive lands (on the wire 896003): one cycle high between *)
  let brk = List.find_opt (fun (_, w) -> w > 60000) ls in
  (match brk with
  | Some (f, w) ->
      Printf.printf "  (break: %d, %d cycles)\n" f w;
      check_eq "break from the cycle after the frame's release" show_int 896003 f;
      check_eq "break: 1.3 ms + the run after the hold (78007)" show_int 78007 w;
      check "break low 1.2 .. 1.4 ms (72000 .. 84000)" (w >= 72000 && w <= 84000);
      let fr = dali_frames (List.filter (fun (t, _) -> t > f + w) es) in
      Printf.printf "  (frames after the break: %s)\n" (String.concat " " (List.map show_frame fr));
      (match fr with
      | (t1, bs, g, _) :: _ ->
          check_eq "the frame sent again, whole" show_bools (true :: bits_msb 16 0x0190) (List.map (function Some b -> b | None -> false) bs);
          check "on the Te grid" g;
          check (Printf.sprintf "after the settling time again (%d cycles of idle)" (t1 - (f + w))) (t1 - (f + w) >= 846000 && t1 - (f + w) <= 846000 + 100)
      | [] -> check "a frame after the break" false)
  | None -> check "a break" false)

(* A frame longer than the monitor's 2-bit [size] can count (proto.mli
   stream ~count: words past what the count can count are read, not
   pushed; the count stays at its top): another controller's 32-bit
   frame (start + 0x0190A53C, bi-phase at Te), the monitor alone. Bytes
   01 90 A5 pushed, size 3; the 4th byte read and dropped. r4-tvfix, TV
   bug K (the barrel pushed every byte and counted in 16 bits: size 0).
   e2e: FAILs before the count matters (a port overrun at the first data
   bits: the software 1-bit hunt's repeating RX word, then the stream's
   8-bit item behind it; docs/verification.md K); it needs 1.75M cycles
   (e2e/interp.ml long_tests) once that is fixed. *)
let dali_long () =
  print_endline "dali: the monitor hears a 4-byte frame: 3 bytes, size 3 (its 2-bit count saturated)";
  (* the monitor alone: the controller does not compile for the barrel *)
  let bn = bench [ program "dali_monitor" Proto.[ place Dali.monitor [ Dali.dali_rx => ui 0 ] ] ] [ ("bus", [ (0, ui 0) ]) ] in
  let te = 25000 and t0 = 1000 in
  let halves = Array.of_list (List.concat_map (fun b -> [ not b; b ]) (true :: bits_msb 32 0x0190A53C)) in
  drive bn "bus" (fun now ->
      let k = (now - t0) / te in
      pull_low (now >= t0 && k < Array.length halves && not halves.(k)));
  let c = chip bn 0 in
  I.start c "monitor" "listen";
  run_fast bn (t0 + (Array.length halves * te) + 100_000);
  check_eq "monitor: bytes (the 4th not pushed)" show_hexes [ 0x01; 0x90; 0xA5 ] (drain c "monitor" "heard");
  check_eq "monitor: size 3 (saturated)" show_ints [ 3 ] (drain c "monitor" "heard_sizes")

(* ---------------- NEC IR ---------------- *)

(* NEC (uPD6121): carrier 38 kHz, 1/3 duty; a 9 ms leader mark, a 4.5 ms
   space; 32 bits LSB first (addr, ~addr, cmd, ~cmd), a bit = a 562.5 us
   mark then a 562.5 us (0) or 1687.5 us (1) space; a final 562.5 us mark;
   a repeat code (9 ms mark, 2.25 ms space, 562.5 us mark) every 108 ms.

   The transmitter's bits are 526 cycles; a carrier period is 1 0 0 =
   1578 cycles (38.02 kHz), a mark of n periods n * 1578 cycles: the leader
   (342) 539676 = 8.995 ms, a bit's mark (21) 33138 = 552.3 us; spaces of
   n bits n * 526: 513 = 269838 (4.497 ms), 64 = 33664 (561 us), 192 =
   100992 (1683 us), 257 = 135182 (2.253 ms).

   The demodulator model (an ideal TSOP: the output low while a carrier
   is present): low in t iff ir_out was high in some cycle of [t - 1052,
   t] (1052: the carrier's off time). So a mark of n periods is low for
   exactly n * 1578 cycles from its first rise, and a space high for its
   bits' length. *)
let ir_bench () =
  let bn = bench [ Proto.ir Ir_nec.ir_nec_board ] [ ("ir", [ (0, uo 0) ]); ("dem", [ (0, ui 0) ]) ] in
  let last_high = ref (-100_000) in
  drive bn "dem" (fun now ->
      if level bn "ir" then last_high := now;
      pull_low (now - !last_high <= 1052));
  bn

let ir_check_frame n es t0 ~data =
  (* the demodulated frame from t0: alternating low (mark) / high (space) *)
  let es = List.filter (fun (c, _) -> c >= t0) es in
  let times = List.map fst es in
  let w = diffs times in
  let marks = List.filteri (fun i _ -> i mod 2 = 0) w and spaces = List.filteri (fun i _ -> i mod 2 = 1) w in
  (match data with
  | Some d ->
      check_eq (n ^ ": leader mark 342 x 1578 (8.995 ms; NEC 9 ms)") show_int 539676 (List.hd marks);
      check_eq (n ^ ": leader space 513 x 526 (4.497 ms; NEC 4.5 ms)") show_int 269838 (List.hd spaces);
      let bm = List.filteri (fun i _ -> i >= 1 && i <= 33) marks and bsp = List.filteri (fun i _ -> i >= 1 && i <= 32) spaces in
      check_eq (n ^ ": 33 marks of 21 x 1578 (552.3 us; NEC 562.5 us)") show_ints (List.init 33 (fun _ -> 33138)) bm;
      check_eq (n ^ ": the 32 spaces: 0 = 33664 (561 us), 1 = 100992 (1683 us), LSB first") show_ints
        (List.map (fun b -> if b then 100992 else 33664) (bits_lsb 32 d)) bsp
  | None ->
      check_eq (n ^ ": repeat: mark 539676, space 135182 (2.253 ms; NEC 2.25 ms), mark 33138") show_ints [ 539676; 135182; 33138 ]
        (List.filteri (fun i _ -> i < 3) w));
  ()

let ir_falls es = List.filter_map (fun (c, v) -> if v then None else Some c) es

(* The frames' starts: falls of the demodulated line after >= 20 ms high. *)
let ir_starts es =
  let rec go prev = function
    | (c, false) :: rest -> if c - prev > 1_200_000 then c :: go c rest else go c rest
    | (c, true) :: rest -> go c rest
    | [] -> []
  in
  go (-2_000_000) es

(* Standard NEC, address 0x59, command 0x16, one repeat: the wire carries
   0x59 0xA6 0x16 0xE9 (LSB first). The receiver reports Frame (0) with
   payload 00 59 16, then Repeat (1) with the same, 108 ms later. *)
let ir_nec () =
  print_endline "ir_nec: transmitter -> demodulator model -> receiver; a frame and a repeat";
  let bn = ir_bench () in
  let c = chip bn 0 in
  I.write c "ir_tx" "tx_extended" (bits 1 0);
  I.write c "ir_rx" "rx_extended" (bits 1 0);
  ignore (I.push c "ir_tx" "tx_cmd" (bits 32 ((1 lsl 24) lor (0x59 lsl 8) lor 0x16)));
  I.start c "ir_tx" "send_nec";
  I.start c "ir_rx" "receive_nec";
  run_fast bn 7_300_000;
  check_eq "rx_events: Frame 59:16, Repeat 59:16" show_hexes [ 0x005916; 0x1005916 ] (drain c "ir_rx" "rx_events");
  let ir = edges bn "ir" and dem = edges bn "dem" in
  let starts = ir_starts dem in
  Printf.printf "  (frame starts %s)\n" (show_ints starts);
  (match starts with
  | [ f1; f2 ] ->
      ir_check_frame "frame" dem f1 ~data:(Some (0xE916A659));
      ir_check_frame "repeat" dem f2 ~data:None;
      (* 108 ms = 6480000 cycles from one frame's start to the next: the
         stable restarts at each [start_timer]; the repeat's store comes
         a few run cycles after the wait acts *)
      Printf.printf "  (frame to repeat: %d cycles)\n" (f2 - f1);
      check "repeat 108 ms after the frame (6480000 .. +20)" (f2 - f1 >= 6_480_000 && f2 - f1 <= 6_480_020)
  | _ -> check "a frame and a repeat" false);
  (* the carrier inside the leader: a rise every 1578 cycles, high 526 *)
  let lead = List.filter (fun (t, _) -> t >= 0 && t < 539676 + 10) ir in
  let rises = List.filter_map (fun (t, v) -> if v then Some t else None) lead in
  check_eq "leader: 342 carrier periods" show_int 342 (List.length rises);
  check "carrier period 1578 cycles (38.02 kHz)" (List.for_all (fun d -> d = 1578) (diffs rises));
  let highs = List.filter_map (fun (f, w) -> if f < 539676 then Some w else None) (lows (List.map (fun (t, v) -> (t, not v)) lead)) in
  check "carrier high 526 cycles (1/3 duty)" (List.length highs >= 341 && List.for_all (fun w -> w = 526) highs)

(* Extended NEC sent to a receiver checking ~addr: address 0x1234 puts
   0x34 0x12 on the wire where a standard receiver wants 0x34 0xCB:
   Bad_inverse (2) with 12 34 16. *)
let ir_nec_bad_inverse () =
  print_endline "ir_nec: an extended address to a standard receiver: Bad_inverse";
  let bn = ir_bench () in
  let c = chip bn 0 in
  I.write c "ir_tx" "tx_extended" (bits 1 1);
  I.write c "ir_rx" "rx_extended" (bits 1 0);
  ignore (I.push c "ir_tx" "tx_cmd" (bits 32 ((0x1234 lsl 8) lor 0x16)));
  I.start c "ir_tx" "send_nec";
  I.start c "ir_rx" "receive_nec";
  run_fast bn 4_200_000;
  check_eq "rx_events: Bad_inverse 12 34 16" show_hexes [ (2 lsl 24) lor 0x123416 ] (drain c "ir_rx" "rx_events");
  let dem = edges bn "dem" in
  match ir_starts dem with f :: _ -> ir_check_frame "extended frame" dem f ~data:(Some 0xE9161234) | [] -> check "a frame" false

(* ---------------- PS/2 ---------------- *)

(* IBM PS/2 Hardware Interface Technical Reference, keyboard interface:
   the device clocks both ways, 10..16.7 kHz, CLK low and high 30..50 us
   (1800..3000 cycles); device to PC: start 0, 8 data LSB first, odd
   parity, stop 1, DATA changing while CLK is high, >= 5 us before the
   fall the PC reads on; PC to device: CLK held low >= 100 us, DATA low
   (request to send), CLK released; the PC changes DATA while CLK is low,
   the device reads on the rise; 8 data, parity, stop (released), then
   the device's ACK, DATA low for its 11th clock.

   The PC model: [plan] lists (cycle, byte, good parity) to send; it
   starts each when the bus is quiet (no device frame in progress), holds
   CLK low 6000 cycles (100 us), pulls DATA low, releases CLK 60 cycles
   later, and sets each bit on the device's falls (bit k on the k+1st
   fall; the stop: DATA released on the 10th), then waits for the ACK.
   Otherwise it reads the device's frames: DATA on each CLK fall. *)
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
  let bn = bench [ Proto.ir Ps2.ps2_board ] [ ("clk", [ (0, uio 0) ]); ("data", [ (0, uio 1) ]) ] in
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

(* A key (1C, 'A' make), then the PC's command ED (Set LEDs).

   Device to PC (the key): the frame starts once the bus has been idle 50
   us (from reset); 11 clocks; the clock is ours on an open-drain pin,
   sampled on its fall: its high phase starts as it reads high (2 cycles
   after the wire), so on the wire high = t_high + 3 = 2403 cycles, low =
   t_low = 2400; DATA changes t_hold (20 us) after the clock reads high:
   CLK rise + 2 + 1200 + 1 = + 1203; so it is valid 1200 cycles (20 us)
   before the fall.

   PC to device (ED): 11 device clocks (8 data, parity, stop, ACK), low
   2400 and high 2403 as above (the low phase first: sample on the rise);
   the ACK: DATA low t_hold (5 us = 300) after the 11th fall, released t_hold
   after where the 12th fall would be (which the device does not make).

   Then the device answers FA (Acknowledge): it waits until it sees its
   ACK's DATA release (else, with CLK high, its own low would look like a
   request to send), and for the bus idle 50 us, then sends FA as it sent
   the key; the PC model reads it. *)
let ps2 () =
  print_endline "ps2: ps2_board vs a PC model: a key, then command ED, answered FA";
  let bn, m = ps2_bench [ (100_000, 0xED, true) ] in
  let c = chip bn 0 and d = "keyboard_device" in
  ignore (I.push c d "keys" (bits 8 0x1C));
  I.start c d "serve";
  run_fast bn 175_000;
  let ck = edges bn "clk" and dt = edges bn "data" in
  let got = List.rev m.got in
  check_eq "PC got the key 1C" show_hexes [ 0x1C ] (List.filteri (fun i _ -> i = 0) (List.map (fun (v, _, _) -> v) got));
  check "its odd parity, start 0, stop 1" (match got with (_, p, f) :: _ -> p && f | [] -> false);
  (* the key frame: CLK's edges before the PC's inhibit *)
  let f1 = List.filter (fun (t, _) -> t < 100_000) ck in
  let lw = List.map snd (lows f1) in
  let hi = List.map snd (lows (List.map (fun (t, v) -> (t, not v)) f1)) in
  check_eq "key frame: CLK low 40 us, 11 clocks" show_ints (List.init 11 (fun _ -> 2400)) lw;
  check_eq "key frame: CLK high 40 us (+3: from reading high)" show_ints (List.init 10 (fun _ -> 2403)) hi;
  check "key frame: CLK low/high in 30..50 us, 10..16.7 kHz" (all_in 1800 3000 (lw @ hi) && all_in 3593 6000 (diffs (List.map fst (lows f1))));
  let rises = List.filter_map (fun (t, v) -> if v then Some t else None) f1 in
  let falls = List.filter_map (fun (t, v) -> if v then None else Some t) f1 in
  let dch = List.filter_map (fun (t, _) -> if t < 100_000 then Some t else None) dt in
  (* 0x1C LSB first: start 0, 0 0 1 1 1 0 0 0, parity 0 (three 1s), stop
     1: DATA falls (start), rises at bit 3, falls at bit 6, rises (stop) *)
  check_eq "key frame: 4 DATA changes" show_int 4 (List.length dch);
  let after_rise t = List.fold_left (fun a r -> if r <= t then t - r else a) (-1) rises in
  check_eq "key frame: DATA changes 1203 after a CLK rise (t_hold 20 us)" show_ints [ 1203; 1203; 1203 ] (List.map after_rise (List.tl dch));
  let to_fall t = match List.find_opt (fun f -> f > t) falls with Some f -> f - t | None -> max_int in
  check "key frame: DATA changes while CLK is high, >= 5 us before the fall" (List.for_all (fun t -> level_at ck t && to_fall t >= 300) dch);
  (* the start bit: 50 us of idle bus from reset (3000), then the first
     high phase (at once: the clock reads high) and t_hold *)
  Printf.printf "  (key: start bit at %d, first fall %d)\n" (List.hd dch) (List.hd falls);
  (* PC to device: the command's clocks, from the PC releasing CLK (6060 after its plan) *)
  let ack = match m.acks with [ a ] -> a | _ -> -1 in
  let cmd = List.filter (fun (t, _) -> t >= 106_060 && t < ack + 2400) ck in
  let lw2 = List.map snd (lows cmd) and hi2 = List.map snd (lows (List.map (fun (t, v) -> (t, not v)) cmd)) in
  check_eq "ED: device's CLK lows (11 clocks)" show_ints (List.init 11 (fun _ -> 2400)) lw2;
  (* the first high: the PC's release of CLK to the device's first fall
     (its Request: the hold of 20 us after it sees the request) *)
  Printf.printf "  (ED: CLK released by the PC to the first fall: %d)\n" (List.hd hi2);
  check "ED: the first clock >= 20 us after the request (hold)" (List.hd hi2 >= 1200 && List.hd hi2 < 1300);
  check_eq "ED: highs" show_ints (List.init 10 (fun _ -> 2403)) (List.tl hi2);
  let f11 = fst (List.nth (lows cmd) 10) in
  let ack_fall = List.find_opt (fun (t, v) -> (not v) && t > f11) dt and ack_rise = List.find_opt (fun (t, v) -> v && t > f11) dt in
  check_eq "ED: ACK DATA low t_hold (5 us) after the 11th fall" show_int (f11 + 300)
    (match ack_fall with Some (t, _) -> t | None -> -1);
  (* the 11th rise is f11 + 2400; the 12th fall would be 2403 later *)
  check_eq "ED: ACK released t_hold after where the 12th fall would be" show_int (f11 + 2400 + 2403 + 300)
    (match ack_rise with Some (t, _) -> t | None -> -1);
  (* the release is on the wire at r = f11 + 5103; from there the bus is
     idle (CLK and DATA high), and the answer starts as the key did from
     reset: 50 us of idle bus, then its first high phase and fall *)
  let r = f11 + 5103 in
  let key_fall = List.hd falls in
  let next_fall = List.find_opt (fun (t, v) -> (not v) && t > r) ck in
  Printf.printf "  (ED: 11th fall %d, ACK %d .. %d, the device's next CLK fall %s; the key's first fall %d after reset)\n" f11 (f11 + 300) r
    (match next_fall with Some (t, _) -> string_of_int t | None -> "none") key_fall;
  check "the answer's first fall as the key's, from the ACK's release (+ 0..10: the release seen 3 late)"
    (match next_fall with Some (t, _) -> t - r >= key_fall && t - r <= key_fall + 10 | None -> false);
  run_fast bn 100_000;
  check_eq "device: pushed ED only (no request after its own ACK)" show_hexes [ 0xED ] (drain c d "commands");
  check_eq "PC got 1C, then FA (Acknowledge)" show_hexes [ 0x1C; 0xFA ] (List.map (fun (v, _, _) -> v) (List.rev m.got));
  check "FA's odd parity, start 0, stop 1" (List.for_all (fun (_, p, f) -> p && f) m.got);
  check_eq "one ACK" show_int 1 (List.length m.acks)

(* A command with a bad parity bit: the device does not push it, and
   answers FE (Resend). *)
let ps2_bad_parity () =
  print_endline "ps2: a command with a bad parity bit is not taken: Resend";
  let bn, m = ps2_bench [ (10_000, 0x55, false) ] in
  let c = chip bn 0 and d = "keyboard_device" in
  I.start c d "serve";
  run_fast bn 150_000;
  check_eq "PC saw the ACK" show_int 1 (List.length m.acks);
  check_eq "nothing pushed" show_hexes [] (drain c d "commands");
  check_eq "PC got FE (Resend), its parity good" (fun l -> show_hexes (List.map fst l)) [ (0xFE, true) ]
    (List.map (fun (v, p, f) -> (v, p && f)) (List.rev m.got))

(* The PC inhibits (holds CLK low) in the middle of a key's frame: the
   device stops (its [inhibited] ~on after 60 us low) and sends the key
   again, whole, once the bus is idle. The PC model ignores the cut-off
   frame (it is not 11 bits). *)
let ps2_inhibit () =
  print_endline "ps2: the PC holds CLK low in the middle of a key: the key sent again";
  let bn, m = ps2_bench [] in
  let c = chip bn 0 and d = "keyboard_device" in
  ignore (I.push c d "keys" (bits 8 0x5A));
  I.start c d "serve";
  (* the key frame starts at about 3000 (50 us of idle bus from reset);
     clock 5 falls about 3000 + 5 * 4803: inhibit 20000 .. 28000 *)

  let old = bn.ext.(net bn "clk") in
  drive bn "clk" (fun now ->
      let x = old now in
      if now >= 20_000 && now < 28_000 then pull_low true else x);
  run_fast bn 200_000;

  let got = List.rev m.got in
  check_eq "PC got the key once, whole" show_hexes [ 0x5A ] (List.map (fun (v, _, _) -> v) got);
  check "its parity and framing good" (List.for_all (fun (_, p, f) -> p && f) got);
  let ck = edges bn "clk" in
  let before = List.length (List.filter (fun (t, v) -> (not v) && t < 20_000) ck) in
  Printf.printf "  (CLK falls before the inhibit: %d)\n" before;
  check "cut off before its 11th clock" (before < 11);
  let after = List.filter (fun (t, v) -> (not v) && t > 28_000) ck in
  check_eq "then 11 clocks" show_int 11 (List.length after);
  check "the resend starts >= 50 us after the inhibit ends" (match after with (f, _) :: _ -> f >= 28_000 + 3000 | [] -> false)

let tests =
  [ ("cec", cec); ("dali", dali); ("dali_collision", dali_collision); ("dali_long", dali_long); ("ir_nec", ir_nec); ("ir_nec_bad_inverse", ir_nec_bad_inverse);
    ("ps2", ps2); ("ps2_bad_parity", ps2_bad_parity); ("ps2_inhibit", ps2_inhibit) ]

(* Randomised cases for the pulse / line-coded fanout boards: CEC, DALI,
   NEC IR, WS2812, Wiegand. The partners (gear, demodulator, reader
   models) are the board tests' own (dsl/interp/test/t_fanout_*.ml); the
   oracle is sigrok on the wires (checks/pulse.py). *)
open Protodsl
open Harness
module I = Interp
module B = Hardcaml.Bits

let uo = Proto.uo and ui = Proto.ui and uio = Proto.uio

(* CEC: two devices on one wire, distinct addresses; 1 or 2 messages of 1..3
   blocks, to the other device or broadcast; sometimes both queue at reset
   (their starts collide: arbitration). *)
let cec st =
  let a_addr = Scen.int_in st 0 14 in
  let b_addr = (a_addr + Scen.int_in st 1 14) mod 15 in
  let msg src dst =
    let n = Scen.int_in st 1 3 in
    let bytes = ((src lsl 4) lor dst) :: Scen.bytes st (n - 1) in
    let v = List.fold_left (fun acc x -> B.concat_msb [ acc; bits 8 x ]) (bits 4 (n - 1)) bytes in
    B.concat_msb [ v; B.zero (128 - (8 * n)) ]
  in
  let p = Proto.ir Cec.cec_board in
  let bn = bench [ p; p ] [ ("cec", [ (0, uio 0); (1, uio 0) ]) ] in
  let a = chip bn 0 and b = chip bn 1 and d = "cec_device" in
  I.write a d "my_addr" (bits 4 a_addr);
  I.write b d "my_addr" (bits 4 b_addr);
  let dst x other = if Random.State.int st 4 = 0 then 15 else other in
  ignore (I.push a d "outgoing" (msg a_addr (dst a_addr b_addr)));
  let both = Random.State.bool st in
  if both then ignore (I.push b d "outgoing" (msg b_addr (dst b_addr a_addr)));
  Tap.notef "both" "%b" both;
  I.start a d "device";
  I.start b d "device";
  T_fanout_pulse.run_fast bn (if both then 12_500_000 else 6_500_000);
  (* the pops are logged (the trace holds them) *)
  List.iter (fun c -> List.iter (fun f -> ignore (drain c d f)) [ "incoming"; "sent" ]) [ a; b ]

(* DALI: the controller and the board test's gear model; 1..2 commands with
   a random 16-bit frame, each expecting an answer; the gear answers the
   first k of them. *)
let dali st =
  let n = Scen.int_in st 1 2 in
  let k = Scen.int_in st 0 n in
  let answers = Scen.bytes st k in
  let bn = T_fanout_pulse.dali_bench ~answers ~collide:None in
  let c = chip bn 0 in
  I.write c "controller" "priority" (bits 3 (Scen.int_in st 0 4));
  for _ = 1 to n do
    ignore (I.push c "controller" "commands" (bits 27 ((1 lsl 26) lor Random.State.int st 0x10000)))
  done;
  I.start c "controller" "control";
  I.start c "monitor" "listen";
  (* a command at priority 4 takes about 3.04M cycles: 20.3 ms settle, a
     17-bit forward frame, the gear's 7 ms, a 9-bit answer, the 1.7 ms
     stop condition (2.9M cut dali#6 and #7 before the controller's report) *)
  T_fanout_pulse.run_fast bn (n * 3_400_000);
  ignore (drain c "controller" "answers");
  ignore (drain c "monitor" "heard");
  ignore (drain c "monitor" "heard_sizes")

(* NEC IR: transmitter -> the board test's demodulator model -> receiver;
   standard or extended (both sides), random address and command, 0..2
   repeats. *)
let ir_nec st =
  let ext = Random.State.bool st in
  let addr = if ext then Random.State.int st 0x10000 else Random.State.int st 256 in
  let cmd = Random.State.int st 256 in
  let reps = Scen.int_in st 0 2 in
  let bn = T_fanout_pulse.ir_bench () in
  let c = chip bn 0 in
  I.write c "ir_tx" "tx_extended" (bits 1 (Bool.to_int ext));
  I.write c "ir_rx" "rx_extended" (bits 1 (Bool.to_int ext));
  ignore (I.push c "ir_tx" "tx_cmd" (bits 32 ((reps lsl 24) lor (addr lsl 8) lor cmd)));
  I.start c "ir_tx" "send_nec";
  I.start c "ir_rx" "receive_nec";
  T_fanout_pulse.run_fast bn (4_200_000 + (reps * 6_480_000) + 300_000);
  ignore (drain c "ir_rx" "rx_events")

(* WS2812: both strips, random counts and pixels (sometimes fewer pixels
   pushed than the count: an underrun after them). *)
let ws2812 st =
  let bn = bench [ Proto.ir Ws2812.ws2812_board ] [ ("d1", [ (0, uo 0) ]); ("d2", [ (0, uo 1) ]) ] in
  let c = chip bn 0 in
  List.iter
    (fun s ->
      let count = Scen.int_in st 1 12 in
      let pushed = if Random.State.int st 5 = 0 then Scen.int_in st 0 count else Scen.int_in st count 16 in
      I.write c s "count" (bits 10 count);
      for _ = 1 to min pushed 16 do
        ignore (I.push c s "pixels" (bits 24 (Random.State.int st 0x1000000)))
      done;
      I.start c s "show")
    [ "strip#1"; "strip#2" ];
  run_until ~limit:200_000 bn (fun () -> I.status c "strip#1" <> I.Busy && I.status c "strip#2" <> I.Busy);
  run bn 100

(* Wiegand: the board test's reader model sends 1..2 H10301 cards (some with
   a parity flipped), pulse widths 20..100 us, intervals 0.2..2 ms. *)
let wiegand st =
  let open T_fanout_misc in
  let ncards = Scen.int_in st 1 2 in
  let at = ref 1_510_000 and ps = ref [] and cards = ref [] in
  for _ = 1 to ncards do
    let fac = Random.State.int st 256 and card = Random.State.int st 0x10000 in
    let bad = Random.State.int st 4 = 0 in
    let bs = h10301 ~bad_parity:bad fac card in
    let width = Scen.int_in st 1200 6000 in
    let gap = Scen.int_in st 12000 120000 in
    List.iteri (fun k b -> ps := { at = !at + (gap * k); line = (if b then 1 else 0); width } :: !ps) bs;
    cards := Printf.sprintf "%d:%d:%d" fac card (Bool.to_int bad) :: !cards;
    at := !at + (gap * 25) + width + 1_500_000 + Scen.int_in st 1000 200_000
  done;
  Tap.note "cards" (String.concat " " (List.rev !cards));
  let bn, c = wiegand_bench !ps in
  ignore (reports bn c (!at + 100_000))

let () =
  Scen.register "cec" cec;
  Scen.register "dali" dali;
  Scen.register "ir_nec" ir_nec;
  Scen.register "ws2812" ws2812;
  Scen.register "wiegand" wiegand

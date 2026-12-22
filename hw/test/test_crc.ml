open! Base
open Hardcaml
module Crc = Js_asic.Crc
module Sim = Cyclesim.With_interface (Crc.I) (Crc.O)

type config =
  { width : int
  ; poly : int
  ; init : int
  ; xor_out : int
  }

type op =
  | Start
  | Feed of bool
  | Send
  | Check of bool

let create (c : config) =
  let sim = Sim.create Crc.create in
  let i = Cyclesim.inputs sim in
  i.width_m1 := Bits.of_int ~width:5 (c.width - 1);
  i.poly := Bits.of_int ~width:32 c.poly;
  i.init := Bits.of_int ~width:32 c.init;
  i.xor_out := Bits.of_int ~width:32 c.xor_out;
  i.clear := Bits.vdd;
  Cyclesim.cycle sim;
  i.clear := Bits.gnd;
  sim
;;

(* One cycle with the given strobes; returns [send_bit] as it was in that
   cycle (before the clock edge). *)
let strobes (sim : Sim.t) ?(start = false) ?(feed = false) ?(check = false) ?(send = false) data =
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs ~clock_edge:Before sim in
  i.start := Bits.of_bool start;
  i.feed := Bits.of_bool feed;
  i.check := Bits.of_bool check;
  i.send := Bits.of_bool send;
  i.data := Bits.of_bool data;
  Cyclesim.cycle sim;
  Bits.to_bool !(o.send_bit)
;;

let run sim op =
  match op with
  | Start -> strobes sim ~start:true false
  | Feed b -> strobes sim ~feed:true b
  | Send -> strobes sim ~send:true false
  | Check b -> strobes sim ~check:true b
;;

let send_bit (sim : Sim.t) = Bits.to_bool !((Cyclesim.outputs sim).send_bit)
let ok (sim : Sim.t) = Bits.to_bool !((Cyclesim.outputs sim).ok)

(* The bits of [s], bytes in order, each byte LSB first or MSB first. *)
let bits_of_string ~lsb_first s =
  List.concat_map (String.to_list s) ~f:(fun ch ->
    let byte = Char.to_int ch in
    let msb_first = List.init 8 ~f:(fun k -> byte land (1 lsl (7 - k)) <> 0) in
    if lsb_first then List.rev msb_first else msb_first)
;;

(* The CRC sent after [bits]: [width] sends, first bit = bit width-1. *)
let crc_sent c bits =
  let sim = create c in
  ignore (run sim Start : bool);
  List.iter bits ~f:(fun b -> ignore (run sim (Feed b) : bool));
  List.fold (List.init c.width ~f:Fn.id) ~init:0 ~f:(fun acc _ ->
    (acc lsl 1) lor Bool.to_int (run sim Send))
;;

(* The definition, in software. *)
let model c bits =
  let mask = (1 lsl c.width) - 1 in
  let reg =
    List.fold bits ~init:(c.init land mask) ~f:(fun reg b ->
      let f = Bool.to_int b lxor ((reg lsr (c.width - 1)) land 1) in
      ((reg lsl 1) lxor if f = 1 then c.poly else 0) land mask)
  in
  (reg lxor c.xor_out) land mask
;;

let show name c ~lsb_first =
  let bits = bits_of_string ~lsb_first "123456789" in
  let hw = crc_sent c bits in
  Stdio.printf
    "%-16s width %2d  sent %08x  model %08x\n"
    name
    c.width
    hw
    (model c bits)
;;

let crc32 = { width = 32; poly = 0x04C11DB7; init = 0xFFFFFFFF; xor_out = 0xFFFFFFFF }
let ccitt_false = { width = 16; poly = 0x1021; init = 0xFFFF; xor_out = 0 }
let can15 = { width = 15; poly = 0x4599; init = 0; xor_out = 0 }
let usb5 = { width = 5; poly = 0x05; init = 0x1F; xor_out = 0x1F }
let usb16 = { width = 16; poly = 0x8005; init = 0xFFFF; xor_out = 0xFFFF }
let even = { width = 1; poly = 1; init = 0; xor_out = 0 }
let odd = { even with xor_out = 1 }

(* Check values over "123456789".
   - CRC-32/ISO-HDLC (Ethernet) is usually given reflected: check value
     0xCBF43926. Feeding each byte LSB first through the plain
     (non-reflected) definition gives the bit-reversed register, so the
     CRC sent is reverse32(0xCBF43926) = 0x649C2FD3; sent bit 31 first,
     that is 0xCBF43926 bit 0 first, as on the wire.
   - CRC-16/CCITT-FALSE (bytes MSB first): 0x29B1.
   - CAN CRC-15 (bytes MSB first): 0x059E.
   - USB CRC-5 and CRC-16 are reflected (bytes LSB first): the catalogue
     values 0x19 and 0xB4C8 bit-reversed: 0x13 and 0x132D.
   - Parity: "123456789" has 33 ones, so even parity sends 1, odd 0. *)
let%expect_test "check values" =
  show "CRC-32/ISO-HDLC" crc32 ~lsb_first:true;
  show "CRC-16/CCITT-F" ccitt_false ~lsb_first:false;
  show "CAN CRC-15" can15 ~lsb_first:false;
  show "USB CRC-5" usb5 ~lsb_first:true;
  show "USB CRC-16" usb16 ~lsb_first:true;
  show "even parity" even ~lsb_first:false;
  show "odd parity" odd ~lsb_first:false;
  [%expect {|
    CRC-32/ISO-HDLC  width 32  sent 649c2fd3  model 649c2fd3
    CRC-16/CCITT-F   width 16  sent 000029b1  model 000029b1
    CAN CRC-15       width 15  sent 0000059e  model 0000059e
    USB CRC-5        width  5  sent 00000013  model 00000013
    USB CRC-16       width 16  sent 0000132d  model 0000132d
    even parity      width  1  sent 00000001  model 00000001
    odd parity       width  1  sent 00000000  model 00000000
    |}]
;;

(* A receiver feeds the same bits and checks the CRC bits it receives. *)
let receive c bits received =
  let sim = create c in
  ignore (run sim Start : bool);
  List.iter bits ~f:(fun b -> ignore (run sim (Feed b) : bool));
  let oks =
    List.map received ~f:(fun b ->
      ignore (run sim (Check b) : bool);
      if ok sim then '1' else '0')
  in
  Stdio.printf "ok after each check: %s\n" (String.of_char_list oks);
  sim
;;

let crc_bits c value = List.init c.width ~f:(fun k -> value land (1 lsl (c.width - 1 - k)) <> 0)

let%expect_test "receive: a good CRC keeps ok, one wrong bit clears it for good" =
  let bits = bits_of_string ~lsb_first:false "123456789" in
  let good = crc_bits ccitt_false 0x29B1 in
  ignore (receive ccitt_false bits good : Sim.t);
  let bad = List.mapi good ~f:(fun k b -> if k = 5 then not b else b) in
  let sim = receive ccitt_false bits bad in
  ignore (run sim Start : bool);
  Stdio.printf "ok after start: %b\n" (ok sim);
  [%expect {|
    ok after each check: 1111111111111111
    ok after each check: 1111100000000000
    ok after start: true
    |}]
;;

let%expect_test "no data: the CRC sent is init xor xor_out" =
  let c = { width = 8; poly = 0x07; init = 0xA5; xor_out = 0x0F } in
  Stdio.printf "%02x\n" (crc_sent c []);
  [%expect {| aa |}]
;;

let%expect_test "strobe priority: start > feed > check > send" =
  let c = { width = 8; poly = 0x07; init = 0xA5; xor_out = 0x00 } in
  let sim = create c in
  ignore (run sim Start : bool);
  let wrong () = not (send_bit sim) in
  ignore (strobes sim ~start:true ~check:true (wrong ()) : bool);
  Stdio.printf "start+check with a wrong bit: ok %b\n" (ok sim);
  ignore (strobes sim ~feed:true ~check:true (wrong ()) : bool);
  Stdio.printf "feed+check with a wrong bit:  ok %b\n" (ok sim);
  ignore (strobes sim ~send:true ~check:true (wrong ()) : bool);
  Stdio.printf "send+check with a wrong bit:  ok %b\n" (ok sim);
  [%expect {|
    start+check with a wrong bit: ok true
    feed+check with a wrong bit:  ok true
    send+check with a wrong bit:  ok false
    |}]
;;

let%expect_test "random configurations match the definition" =
  let rand = Random.State.make [| 42 |] in
  let errors = ref 0 in
  for _ = 1 to 200 do
    let width = 1 + Random.State.int rand 32 in
    (* 32 random bits: junk at and above width must not matter *)
    let r () = (Random.State.bits rand lor (Random.State.bits rand lsl 30)) land 0xFFFFFFFF in
    let c = { width; poly = r (); init = r (); xor_out = r () } in
    let bits = List.init (Random.State.int rand 40) ~f:(fun _ -> Random.State.bool rand) in
    if crc_sent c bits <> model c bits then Int.incr errors
  done;
  Stdio.printf "%d mismatches in 200 random runs\n" !errors;
  [%expect {| 0 mismatches in 200 random runs |}]
;;

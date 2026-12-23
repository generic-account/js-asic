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

(* The definition, in software: the register after [bits] from [init]. *)
let feed_all c ~init bits =
  let mask = (1 lsl c.width) - 1 in
  List.fold bits ~init:(init land mask) ~f:(fun reg b ->
    let f = Bool.to_int b lxor ((reg lsr (c.width - 1)) land 1) in
    ((reg lsl 1) lxor if f = 1 then c.poly else 0) land mask)
;;

let model c bits = (feed_all c ~init:c.init bits lxor c.xor_out) land ((1 lsl c.width) - 1)

(* [width] bits of [value], bit width-1 first. *)
let crc_bits c value = List.init c.width ~f:(fun k -> value land (1 lsl (c.width - 1 - k)) <> 0)

(* The register after feeding xor_out's bits from 0. *)
let residue c = feed_all c ~init:0 (crc_bits c c.xor_out)

let create (c : config) =
  let sim = Sim.create Crc.create in
  let i = Cyclesim.inputs sim in
  i.width_m1 := Bits.of_int ~width:5 (c.width - 1);
  i.poly := Bits.of_int ~width:32 c.poly;
  i.init := Bits.of_int ~width:32 c.init;
  i.xor_out := Bits.of_int ~width:32 c.xor_out;
  i.residue := Bits.of_int ~width:32 (residue c);
  i.clear := Bits.vdd;
  Cyclesim.cycle sim;
  i.clear := Bits.gnd;
  sim
;;

type seen =
  { send_bit : bool
  ; ok : bool
  ; at_residue : bool
  }

(* One cycle with the given strobes; returns the outputs of that cycle
   (before the clock edge). *)
let strobes (sim : Sim.t) ?(start = false) ?(feed = false) ?(check = false) ?(send = false) data =
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs ~clock_edge:Before sim in
  i.start := Bits.of_bool start;
  i.feed := Bits.of_bool feed;
  i.check := Bits.of_bool check;
  i.send := Bits.of_bool send;
  i.data := Bits.of_bool data;
  Cyclesim.cycle sim;
  { send_bit = Bits.to_bool !(o.send_bit); ok = Bits.to_bool !(o.ok); at_residue = Bits.to_bool !(o.at_residue) }
;;

let start sim = ignore (strobes sim ~start:true false : seen)
let feed sim b = ignore (strobes sim ~feed:true b : seen)
let send sim = (strobes sim ~send:true false).send_bit
let check sim b = (strobes sim ~check:true b).ok
let flag b = if b then '1' else '0'

(* The bits of [s], bytes in order, each byte LSB first or MSB first. *)
let bits_of_string ~lsb_first s =
  List.concat_map (String.to_list s) ~f:(fun ch ->
    let byte = Char.to_int ch in
    let msb_first = List.init 8 ~f:(fun k -> byte land (1 lsl (7 - k)) <> 0) in
    if lsb_first then List.rev msb_first else msb_first)
;;

(* The CRC sent after [bits]: [width] sends, first bit = bit width-1.
   [~together]: the start and the first feed in one cycle. *)
let crc_sent ?(together = false) c bits =
  let sim = create c in
  (match bits with
   | b :: rest when together ->
     ignore (strobes sim ~start:true ~feed:true b : seen);
     List.iter rest ~f:(feed sim)
   | _ ->
     start sim;
     List.iter bits ~f:(feed sim));
  List.fold (List.init c.width ~f:Fn.id) ~init:0 ~f:(fun acc _ ->
    (acc lsl 1) lor Bool.to_int (send sim))
;;

let show name c ~lsb_first =
  let bits = bits_of_string ~lsb_first "123456789" in
  let hw = crc_sent c bits in
  Stdio.printf
    "%-16s width %2d  sent %08x  model %08x  start+feed %08x\n"
    name
    c.width
    hw
    (model c bits)
    (crc_sent ~together:true c bits)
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
   - Parity: "123456789" has 33 ones, so even parity sends 1, odd 0.
   start+feed: the start and the first feed in one cycle. *)
let%expect_test "check values" =
  show "CRC-32/ISO-HDLC" crc32 ~lsb_first:true;
  show "CRC-16/CCITT-F" ccitt_false ~lsb_first:false;
  show "CAN CRC-15" can15 ~lsb_first:false;
  show "USB CRC-5" usb5 ~lsb_first:true;
  show "USB CRC-16" usb16 ~lsb_first:true;
  show "even parity" even ~lsb_first:false;
  show "odd parity" odd ~lsb_first:false;
  [%expect {|
    CRC-32/ISO-HDLC  width 32  sent 649c2fd3  model 649c2fd3  start+feed 649c2fd3
    CRC-16/CCITT-F   width 16  sent 000029b1  model 000029b1  start+feed 000029b1
    CAN CRC-15       width 15  sent 0000059e  model 0000059e  start+feed 0000059e
    USB CRC-5        width  5  sent 00000013  model 00000013  start+feed 00000013
    USB CRC-16       width 16  sent 0000132d  model 0000132d  start+feed 0000132d
    even parity      width  1  sent 00000001  model 00000001  start+feed 00000001
    odd parity       width  1  sent 00000000  model 00000000  start+feed 00000000
    |}]
;;

(* A receiver feeds the same bits and checks the CRC bits it receives;
   [ok] as shown in each check's own cycle. *)
let receive c bits received =
  let sim = create c in
  start sim;
  List.iter bits ~f:(feed sim);
  let oks = List.map received ~f:(fun b -> flag (check sim b)) in
  Stdio.printf "ok in each check's cycle: %s\n" (String.of_char_list oks);
  sim
;;

let%expect_test "receive: ok includes the check in its cycle; a wrong bit clears it for good" =
  let bits = bits_of_string ~lsb_first:false "123456789" in
  let good = crc_bits ccitt_false 0x29B1 in
  ignore (receive ccitt_false bits good : Sim.t);
  let bad = List.mapi good ~f:(fun k b -> if k = 15 then not b else b) in
  let sim = receive ccitt_false bits bad in
  Stdio.printf "ok in a start's cycle: %b\n" (strobes sim ~start:true false).ok;
  [%expect {|
    ok in each check's cycle: 1111111111111111
    ok in each check's cycle: 1111111111111110
    ok in a start's cycle: true
    |}]
;;

let%expect_test "no data: the CRC sent is init xor xor_out" =
  let c = { width = 8; poly = 0x07; init = 0xA5; xor_out = 0x0F } in
  Stdio.printf "%02x\n" (crc_sent c []);
  [%expect {| aa |}]
;;

let%expect_test "strobes in one cycle: start, then feed > check > send" =
  let c = { width = 8; poly = 0x07; init = 0xA5; xor_out = 0x00 } in
  let sim = create c in
  start sim;
  let wrong () = not (strobes sim false).send_bit in
  (* bit 7 of init 0xa5 is 1: a check of 0 in the start's cycle fails *)
  Stdio.printf "start+check 0:               ok %b\n" (strobes sim ~start:true ~check:true false).ok;
  start sim;
  Stdio.printf "feed+check with a wrong bit: ok %b\n" (strobes sim ~feed:true ~check:true (wrong ())).ok;
  Stdio.printf "send+check with a wrong bit: ok %b\n" (strobes sim ~send:true ~check:true (wrong ())).ok;
  Stdio.printf "after it:                    ok %b\n" (strobes sim false).ok;
  (* start+send: sends init's bit 7 *)
  Stdio.printf "start+send sends:            %b\n" (strobes sim ~start:true ~send:true false).send_bit;
  [%expect {|
    start+check 0:               ok false
    feed+check with a wrong bit: ok true
    send+check with a wrong bit: ok false
    after it:                    ok false
    start+send sends:            true
    |}]
;;

(* An until reader: feeds the data, then the CRC bits as data;
   [at_residue] in each of the trailer's feed cycles. *)
let until c bits trailer =
  let sim = create c in
  start sim;
  List.iter bits ~f:(feed sim);
  String.of_char_list
    (List.map trailer ~f:(fun b -> flag (strobes sim ~feed:true b).at_residue))
;;

let%expect_test "residue: right CRC bits fed as data end at the residue, wrong ones do not" =
  List.iter
    [ "CRC-32", crc32, true; "CCITT-F", ccitt_false, false; "CAN-15", can15, false
    ; "USB-5", usb5, true; "USB-16", usb16, true; "parity", odd, false ]
    ~f:(fun (name, c, lsb_first) ->
      let bits = bits_of_string ~lsb_first "123456789" in
      let good = crc_bits c (model c bits) in
      let bad = List.mapi good ~f:(fun k b -> if k = 0 then not b else b) in
      Stdio.printf "%-8s residue %08x  right: %s  first bit wrong: %s\n" name (residue c)
        (until c bits good) (until c bits bad));
  (* An even poly (bit 0 = 0) is not sound: width 2, poly x (0b10), no
     data: the right CRC is 00, but 11 also ends at the residue. *)
  let c = { width = 2; poly = 0b10; init = 0; xor_out = 0 } in
  Stdio.printf "even poly: 00: %s  11: %s\n" (until c [] [ false; false ]) (until c [] [ true; true ]);
  [%expect {|
    CRC-32   residue c704dd7b  right: 00000000000000000000000000000001  first bit wrong: 00000000000000000000000000000000
    CCITT-F  residue 00000000  right: 0000000000000001  first bit wrong: 0000000000000000
    CAN-15   residue 00000000  right: 000000000000011  first bit wrong: 000000000000000
    USB-5    residue 0000000c  right: 00001  first bit wrong: 00000
    USB-16   residue 0000800d  right: 0000000000000001  first bit wrong: 0000000000000000
    parity   residue 00000001  right: 1  first bit wrong: 0
    even poly: 00: 11  11: 01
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
    if crc_sent c bits <> model c bits || crc_sent ~together:true c bits <> model c bits
    then Int.incr errors
  done;
  Stdio.printf "%d mismatches in 200 random runs\n" !errors;
  [%expect {| 0 mismatches in 200 random runs |}]
;;

open! Base
open Hardcaml
module Policy = Js_asic.Pin_share.Policy

let base = 0x0200

module P = Js_asic.Pin_share.Make (struct
    let engines = 4
    let base = base
  end)

module Sim = Cyclesim.With_interface (P.I) (P.O)

let inputs (sim : Sim.t) = Cyclesim.inputs sim

(* Outputs after the clock edge: what the registers took in this cycle. *)
let after (sim : Sim.t) = Cyclesim.outputs sim

(* Outputs before the clock edge: what the pins show during this cycle. *)
let during (sim : Sim.t) = Cyclesim.outputs ~clock_edge:Before sim

let create () =
  let sim = Sim.create P.create in
  (inputs sim).clear := Bits.vdd;
  Cyclesim.cycle sim;
  (inputs sim).clear := Bits.gnd;
  sim
;;

let write sim (addr, data) =
  let bus = (inputs sim).bus in
  bus.write := Bits.vdd;
  bus.addr := Bits.of_int ~width:16 addr;
  bus.wdata := Bits.of_int ~width:8 data;
  Cyclesim.cycle sim;
  bus.write := Bits.gnd
;;

let read sim addr =
  let bus = (inputs sim).bus in
  bus.read := Bits.vdd;
  bus.addr := Bits.of_int ~width:16 addr;
  Cyclesim.cycle sim;
  bus.read := Bits.gnd;
  Bits.to_int !((after sim).bus.rdata)
;;

let configure sim ~pin policy = List.iter (P.writes ~pin policy) ~f:(write sim)

let set_engine sim e ~value ~enable =
  let i = inputs sim in
  List.nth_exn i.engine_value e := Bits.of_int ~width:16 value;
  List.nth_exn i.engine_enable e := Bits.of_int ~width:16 enable
;;

let bit x k = (x lsr k) land 1
let get r = Bits.to_int !r

(* Pin p's value and enable (uo pins: enable shown as -). *)
let pin (o : _ P.O.t) p =
  if p < 8
  then Printf.sprintf "out %d oe -" (bit (get o.uo_out) p)
  else Printf.sprintf "out %d oe %d" (bit (get o.uio_out) (p - 8)) (bit (get o.uio_oe) (p - 8))
;;

let read_pin_registers sim p =
  List.map (List.range 0 16) ~f:(fun k -> Printf.sprintf "%02x" (read sim (base + (16 * p) + k)))
  |> String.concat ~sep:" "
;;

let%expect_test "after reset: every pin 0 and not enabled, every register 0" =
  let sim = create () in
  let rand = Random.State.make [| 1 |] in
  let seen = ref (0, 0, 0, 0) in
  for _ = 1 to 100 do
    for e = 0 to 3 do
      set_engine sim e ~value:(Random.State.int rand 0x10000) ~enable:(Random.State.int rand 0x10000)
    done;
    (inputs sim).ui_in := Bits.of_int ~width:8 (Random.State.int rand 256);
    (inputs sim).uio_in := Bits.of_int ~width:8 (Random.State.int rand 256);
    Cyclesim.cycle sim;
    let o = after sim in
    let a, b, c, d = !seen in
    seen
    := (a lor get o.uo_out, b lor get o.uio_out, c lor get o.uio_oe, d lor get o.conflict)
  done;
  let a, b, c, d = !seen in
  Stdio.printf
    "100 random cycles: uo_out %02x uio_out %02x uio_oe %02x conflict %04x (ORed)\n"
    a
    b
    c
    d;
  Stdio.printf "pin 0 registers:  %s\n" (read_pin_registers sim 0);
  Stdio.printf "pin 15 registers: %s\n" (read_pin_registers sim 15);
  Stdio.printf "sticky conflicts: %02x %02x\n" (read sim (base + 0x100)) (read sim (base + 0x101));
  [%expect {|
    100 random cycles: uo_out 00 uio_out 00 uio_oe 00 conflict 0000 (ORed)
    pin 0 registers:  00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    pin 15 registers: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    sticky conflicts: 00 00
    |}]
;;

let%expect_test "drive_from: the pin follows the engine one cycle later" =
  let sim = create () in
  configure sim ~pin:3 (Policy.drive_from 2);
  configure sim ~pin:9 (Policy.drive_from 2);
  (* engine 1 asks for everything: it must not matter *)
  set_engine sim 1 ~value:0xFFFF ~enable:0xFFFF;
  Stdio.printf "cycle  engine 2: v3 v9 e9  | during the cycle: uo3       uio1\n";
  List.iteri
    [ 0, 0; 1, 0; 1, 1; 0, 1; 1, 1; 0, 0; 0, 0 ]
    ~f:(fun n (v, e) ->
      set_engine sim 2 ~value:((v lsl 3) lor (v lsl 9)) ~enable:(e lsl 9);
      Cyclesim.cycle sim;
      let o = during sim in
      Stdio.printf
        "%5d            %d  %d  %d  |                  %s  %s\n"
        n
        v
        v
        e
        (pin o 3)
        (pin o 9));
  [%expect {|
    cycle  engine 2: v3 v9 e9  | during the cycle: uo3       uio1
        0            0  0  0  |                  out 0 oe -  out 0 oe 0
        1            1  1  0  |                  out 0 oe -  out 0 oe 0
        2            1  1  1  |                  out 1 oe -  out 1 oe 0
        3            0  0  1  |                  out 1 oe -  out 1 oe 1
        4            1  1  1  |                  out 0 oe -  out 0 oe 1
        5            0  0  0  |                  out 1 oe -  out 1 oe 1
        6            0  0  0  |                  out 0 oe -  out 0 oe 0
    |}]
;;

(* Every combination of two engines' (value, enable) on pin [p]. *)
let table sim ~p ~e1 ~e2 =
  Stdio.printf "e%d: v en  e%d: v en  -> pin %2d        conflict\n" e1 e2 p;
  List.iter (List.range 0 16) ~f:(fun n ->
    let v1 = bit n 0
    and en1 = bit n 1
    and v2 = bit n 2
    and en2 = bit n 3 in
    set_engine sim e1 ~value:(v1 lsl p) ~enable:(en1 lsl p);
    set_engine sim e2 ~value:(v2 lsl p) ~enable:(en2 lsl p);
    Cyclesim.cycle sim;
    let o = after sim in
    Stdio.printf
      "    %d  %d      %d  %d  -> %s  %d\n"
      v1
      en1
      v2
      en2
      (pin o p)
      (bit (get o.conflict) p))
;;

let%expect_test "open_drain_and: low if any engine enables a 0, else released" =
  let sim = create () in
  configure sim ~pin:10 (Policy.open_drain_and [ 0; 3 ]);
  table sim ~p:10 ~e1:0 ~e2:3;
  [%expect {|
    e0: v en  e3: v en  -> pin 10        conflict
        0  0      0  0  -> out 1 oe 0  0
        1  0      0  0  -> out 1 oe 0  0
        0  1      0  0  -> out 0 oe 1  0
        1  1      0  0  -> out 1 oe 0  0
        0  0      1  0  -> out 1 oe 0  0
        1  0      1  0  -> out 1 oe 0  0
        0  1      1  0  -> out 0 oe 1  0
        1  1      1  0  -> out 1 oe 0  0
        0  0      0  1  -> out 0 oe 1  0
        1  0      0  1  -> out 0 oe 1  0
        0  1      0  1  -> out 0 oe 1  0
        1  1      0  1  -> out 0 oe 1  0
        0  0      1  1  -> out 1 oe 0  0
        1  0      1  1  -> out 1 oe 0  0
        0  1      1  1  -> out 0 oe 1  0
        1  1      1  1  -> out 1 oe 0  0
    |}]
;;

let%expect_test "tri_state: whichever enables drives; both is a conflict, and it sticks" =
  let sim = create () in
  configure sim ~pin:12 (Policy.tri_state 1 2);
  table sim ~p:12 ~e1:1 ~e2:2;
  let sticky () =
    Printf.sprintf "%02x %02x" (read sim (base + 0x100)) (read sim (base + 0x101))
  in
  (* the table ends with both engines enabled: release them *)
  set_engine sim 1 ~value:0 ~enable:0;
  set_engine sim 2 ~value:0 ~enable:0;
  Stdio.printf "sticky after the table: %s\n" (sticky ());
  write sim (base + 0x101, 0x10);
  Stdio.printf "after writing 1 to bit 12: %s\n" (sticky ());
  (* a conflict while the host clears: set wins *)
  set_engine sim 1 ~value:0 ~enable:(1 lsl 12);
  set_engine sim 2 ~value:0 ~enable:(1 lsl 12);
  write sim (base + 0x101, 0x10);
  Stdio.printf "clear during a conflict: %s\n" (sticky ());
  set_engine sim 2 ~value:0 ~enable:0;
  write sim (base + 0x101, 0xEF);
  Stdio.printf "writing 1s to other bits: %s\n" (sticky ());
  write sim (base + 0x101, 0x10);
  Stdio.printf "conflict gone, clear: %s\n" (sticky ());
  [%expect {|
    e1: v en  e2: v en  -> pin 12        conflict
        0  0      0  0  -> out 0 oe 0  0
        1  0      0  0  -> out 0 oe 0  0
        0  1      0  0  -> out 0 oe 1  0
        1  1      0  0  -> out 1 oe 1  0
        0  0      1  0  -> out 0 oe 0  0
        1  0      1  0  -> out 0 oe 0  0
        0  1      1  0  -> out 0 oe 1  0
        1  1      1  0  -> out 1 oe 1  0
        0  0      0  1  -> out 0 oe 1  0
        1  0      0  1  -> out 0 oe 1  0
        0  1      0  1  -> out 0 oe 1  1
        1  1      0  1  -> out 1 oe 1  1
        0  0      1  1  -> out 1 oe 1  0
        1  0      1  1  -> out 1 oe 1  0
        0  1      1  1  -> out 0 oe 1  1
        1  1      1  1  -> out 1 oe 1  1
    sticky after the table: 00 10
    after writing 1 to bit 12: 00 00
    clear during a conflict: 00 10
    writing 1s to other bits: 00 10
    conflict gone, clear: 00 00
    |}]
;;

let%expect_test "pass_through and invert: input pins reach the outputs 3 cycles later" =
  let sim = create () in
  configure sim ~pin:0 (Policy.pass_through 3);
  configure sim ~pin:8 (Policy.invert (Policy.pass_through 11));
  Stdio.printf "cycle  ui3 uio3 | during the cycle: pins_in[3] [11]  uo0        uio0\n";
  List.iteri [ 0, 0; 1, 0; 0, 1; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0 ] ~f:(fun n (a, b) ->
    let i = inputs sim in
    i.ui_in := Bits.of_int ~width:8 (a lsl 3);
    i.uio_in := Bits.of_int ~width:8 (b lsl 3);
    Cyclesim.cycle sim;
    let o = during sim in
    Stdio.printf
      "%5d   %d    %d  |                   %d    %d    %s  %s\n"
      n
      a
      b
      (bit (get o.pins_in) 3)
      (bit (get o.pins_in) 11)
      (pin o 0)
      (pin o 8));
  [%expect {|
    cycle  ui3 uio3 | during the cycle: pins_in[3] [11]  uo0        uio0
        0   0    0  |                   0    0    out 0 oe -  out 1 oe 1
        1   1    0  |                   0    0    out 0 oe -  out 1 oe 1
        2   0    1  |                   0    0    out 0 oe -  out 1 oe 1
        3   0    1  |                   1    0    out 0 oe -  out 1 oe 1
        4   0    0  |                   0    1    out 1 oe -  out 1 oe 1
        5   0    0  |                   0    1    out 0 oe -  out 0 oe 1
        6   0    0  |                   0    0    out 0 oe -  out 0 oe 1
        7   0    0  |                   0    0    out 0 oe -  out 1 oe 1
    |}]
;;

let%expect_test "configuration readback and decoding" =
  let sim = create () in
  configure sim ~pin:9 (Policy.tri_state 1 3);
  Stdio.printf "pin 9:  %s\n" (read_pin_registers sim 9);
  (* bits 5:4 of a selector are not stored *)
  write sim (base + 0x50, 0xFF);
  write sim (base + 0x5F, 0xFF);
  Stdio.printf "pin 5:  %s\n" (read_pin_registers sim 5);
  (* writes just outside the range do nothing *)
  write sim (base - 1, 0xFF);
  write sim (base + 0x102, 0xFF);
  Stdio.printf "pin 0:  %s\n" (read_pin_registers sim 0);
  Stdio.printf "pin 15: %s\n" (read_pin_registers sim 15);
  Stdio.printf
    "outside: %02x %02x\n"
    (read sim (base - 1))
    (read sim (base + 0x102));
  [%expect {|
    pin 9:  41 81 43 83 88 b8 cc ff 00 cc 00 00 00 00 00 00
    pin 5:  cf 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    pin 0:  00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    pin 15: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    outside: 00 00
    |}]
;;

let%expect_test "an engine number beyond [engines] selects constant 0" =
  let sim = create () in
  (* engine 7 does not exist: as drive_from 7, the pin stays released *)
  configure sim ~pin:9 (Policy.drive_from 7);
  for e = 0 to 3 do
    set_engine sim e ~value:0xFFFF ~enable:0xFFFF
  done;
  Cyclesim.cycle sim;
  Stdio.printf "pin 9: %s\n" (pin (after sim) 9);
  [%expect {| pin 9: out 0 oe 0 |}]
;;

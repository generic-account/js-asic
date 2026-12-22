open! Base
open Hardcaml
open Js_asic.Pin_share.Phys

let base = 0x0200
let engines = 3
let engine_pins = 8

module P = Js_asic.Pin_share.Make (struct
    let engines = engines
    let engine_pins = engine_pins
    let base = base
  end)

module Sim = Cyclesim.With_interface (P.I) (P.O)

let inputs (sim : Sim.t) = Cyclesim.inputs sim

(* Outputs after the clock edge: what the registers took in this cycle. *)
let after (sim : Sim.t) = Cyclesim.outputs sim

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

let writes sim = List.iter ~f:(write sim)

let read sim addr =
  let bus = (inputs sim).bus in
  bus.read := Bits.vdd;
  bus.addr := Bits.of_int ~width:16 addr;
  Cyclesim.cycle sim;
  bus.read := Bits.gnd;
  Bits.to_int !((after sim).bus.rdata)
;;

let bit x k = (x lsr k) land 1
let get r = Bits.to_int !r

(* Engine e's pin j: value and enable. *)
let set sim ~engine ~pin ~value ~enable =
  let i = inputs sim in
  let update r b = r := Bits.of_int ~width:engine_pins (get r land lnot (1 lsl pin) lor (b lsl pin)) in
  update (List.nth_exn i.engine_value engine) value;
  update (List.nth_exn i.engine_enable engine) enable
;;

let set_all sim ~engine ~value ~enable =
  let i = inputs sim in
  List.nth_exn i.engine_value engine := Bits.of_int ~width:engine_pins value;
  List.nth_exn i.engine_enable engine := Bits.of_int ~width:engine_pins enable
;;

let level sim ~engine ~pin = bit (get (List.nth_exn (after sim).engine_level engine)) pin

(* What a physical pin shows after the clock edge. *)
let show sim = function
  | Uo p -> Printf.sprintf "%d" (bit (get (after sim).uo_out) p)
  | Uio p ->
    let o = after sim in
    if bit (get o.uio_oe) p = 1 then Printf.sprintf "%d" (bit (get o.uio_out) p) else "z"
  | Ui _ -> "?"
;;

let conflicts sim =
  Printf.sprintf
    "%02x %02x"
    (read sim (base + Js_asic.Pin_share.conflicts_offset))
    (read sim (base + Js_asic.Pin_share.conflicts_offset + 1))
;;

let%expect_test "after reset: nothing bound, every pin 0 and released, every register 0" =
  let sim = create () in
  let rand = Random.State.make [| 1 |] in
  let seen = ref (0, 0, 0, 0) in
  for _ = 1 to 100 do
    for e = 0 to engines - 1 do
      set_all sim ~engine:e ~value:(Random.State.int rand 256) ~enable:(Random.State.int rand 256)
    done;
    (inputs sim).ui_in := Bits.of_int ~width:8 (Random.State.int rand 256);
    (inputs sim).uio_in := Bits.of_int ~width:8 (Random.State.int rand 256);
    Cyclesim.cycle sim;
    let o = after sim in
    let levels = List.fold o.engine_level ~init:0 ~f:(fun acc l -> acc lor get l) in
    let a, b, c, d = !seen in
    seen := a lor get o.uo_out, b lor get o.uio_out, c lor get o.uio_oe, d lor levels
  done;
  let a, b, c, d = !seen in
  Stdio.printf
    "100 random cycles, ORed: uo_out %02x uio_out %02x uio_oe %02x engine levels %02x\n"
    a
    b
    c
    d;
  let nonzero =
    List.filter (List.range 0 Js_asic.Pin_share.size) ~f:(fun k -> read sim (base + k) <> 0)
  in
  Stdio.printf "registers not 0: %d\n" (List.length nonzero);
  [%expect
    {|
    100 random cycles, ORed: uo_out 00 uio_out 00 uio_oe 00 engine levels 00
    registers not 0: 0
    |}]
;;

let%expect_test "readback of every configuration byte" =
  let sim = create () in
  let rand = Random.State.make [| 2 |] in
  let written = List.init Js_asic.Pin_share.size ~f:(fun _ -> Random.State.int rand 256) in
  (* everything but the conflict flags (write 1 to clear) *)
  List.iteri written ~f:(fun k byte ->
    if k < Js_asic.Pin_share.conflicts_offset then write sim (base + k, byte));
  (* what each byte stores *)
  let expected k byte =
    if k < engines * engine_pins
    then byte land 0x9F
    else if k < Js_asic.Pin_share.copy_offset
    then 0
    else if k < Js_asic.Pin_share.kinds_offset + 2
    then byte
    else 0
  in
  let lines = List.chunks_of (List.range 0 Js_asic.Pin_share.size) ~length:16 in
  List.iter lines ~f:(fun ks ->
    let shown = List.map ks ~f:(fun k -> read sim (base + k)) in
    Stdio.printf
      "%02x: %s%s\n"
      (List.hd_exn ks)
      (String.concat ~sep:" " (List.map shown ~f:(Printf.sprintf "%02x")))
      (if List.for_all2_exn ks shown ~f:(fun k b -> b = expected k (List.nth_exn written k))
       then ""
       else "  MISMATCH"));
  (* outside the range: writes do nothing, reads 0 *)
  write sim (base - 1, 0xFF);
  write sim (base + Js_asic.Pin_share.size, 0xFF);
  write sim (base + 0x80 + 3, 0xFF);
  Stdio.printf
    "outside: %02x %02x %02x; engine pin 3 still %02x\n"
    (read sim (base - 1))
    (read sim (base + Js_asic.Pin_share.size))
    (read sim (base + 0x80 + 3))
    (read sim (base + 3));
  [%expect
    {|
    00: 84 8b 17 8d 0d 81 12 81 82 95 93 92 0e 1b 19 9e
    10: 8c 19 89 96 07 8c 0f 01 00 00 00 00 00 00 00 00
    20: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    30: 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00
    40: a5 ac 1c 48 97 3c ce 0b ee 24 b5 5e 7e 39 f6 22
    50: c8 0a 00 00
    outside: 00 00 00; engine pin 3 still 8d
    |}]
;;

(* Every combination of (value, enable) of [drivers] (engine, pin) on [phys]. *)
let table sim ~phys drivers =
  let n = List.length drivers in
  Stdio.printf
    "%s -> pin  conflict\n"
    (String.concat ~sep:"  " (List.map drivers ~f:(fun (e, j) -> Printf.sprintf "e%d.%d v en" e j)));
  List.iter (List.range 0 (1 lsl (2 * n))) ~f:(fun x ->
    let cells =
      List.mapi drivers ~f:(fun m (engine, pin) ->
        let value = bit x (2 * m)
        and enable = bit x ((2 * m) + 1) in
        set sim ~engine ~pin ~value ~enable;
        Printf.sprintf "      %d  %d" value enable)
    in
    Cyclesim.cycle sim;
    let shown = show sim phys in
    let c = conflicts sim in
    Stdio.printf "%s ->  %s   %s\n" (String.concat ~sep:"  " cells) shown c;
    (* clear the flags for the next row *)
    List.iter drivers ~f:(fun (engine, pin) -> set sim ~engine ~pin ~value:0 ~enable:0);
    writes sim [ base + 0x52, 0xFF; base + 0x53, 0xFF ])
;;

let%expect_test "open-drain: wired-AND of three engines; a driver's value is ignored" =
  let sim = create () in
  writes
    sim
    (P.bind ~engine:0 ~pin:1 (Uio 4)
     @ P.bind ~engine:1 ~pin:7 (Uio 4)
     @ P.bind ~engine:2 ~pin:0 (Uio 4)
     @ P.kinds [ Uio 4 ]);
  table sim ~phys:(Uio 4) [ 0, 1; 1, 7 ];
  (* the third engine alone, and all three *)
  Stdio.printf "e2.0 alone enabled with value 1: ";
  set sim ~engine:2 ~pin:0 ~value:1 ~enable:1;
  Cyclesim.cycle sim;
  Stdio.printf "%s\n" (show sim (Uio 4));
  set sim ~engine:0 ~pin:1 ~value:1 ~enable:1;
  set sim ~engine:1 ~pin:7 ~value:1 ~enable:1;
  Cyclesim.cycle sim;
  Stdio.printf "all three enabled: %s, conflicts %s\n" (show sim (Uio 4)) (conflicts sim);
  [%expect
    {|
    e0.1 v en  e1.7 v en -> pin  conflict
          0  0        0  0 ->  z   00 00
          1  0        0  0 ->  z   00 00
          0  1        0  0 ->  0   00 00
          1  1        0  0 ->  0   00 00
          0  0        1  0 ->  z   00 00
          1  0        1  0 ->  z   00 00
          0  1        1  0 ->  0   00 00
          1  1        1  0 ->  0   00 00
          0  0        0  1 ->  0   00 00
          1  0        0  1 ->  0   00 00
          0  1        0  1 ->  0   00 00
          1  1        0  1 ->  0   00 00
          0  0        1  1 ->  0   00 00
          1  0        1  1 ->  0   00 00
          0  1        1  1 ->  0   00 00
          1  1        1  1 ->  0   00 00
    e2.0 alone enabled with value 1: 0
    all three enabled: 0, conflicts 00 00
    |}]
;;

let%expect_test "push-pull: the enabled driver drives; two is a conflict, lowest engine wins" =
  let sim = create () in
  writes sim (P.bind ~engine:2 ~pin:3 (Uio 6) @ P.bind ~engine:0 ~pin:5 (Uio 6));
  table sim ~phys:(Uio 6) [ 2, 3; 0, 5 ];
  [%expect
    {|
    e2.3 v en  e0.5 v en -> pin  conflict
          0  0        0  0 ->  z   00 00
          1  0        0  0 ->  z   00 00
          0  1        0  0 ->  0   00 00
          1  1        0  0 ->  1   00 00
          0  0        1  0 ->  z   00 00
          1  0        1  0 ->  z   00 00
          0  1        1  0 ->  0   00 00
          1  1        1  0 ->  1   00 00
          0  0        0  1 ->  0   00 00
          1  0        0  1 ->  0   00 00
          0  1        0  1 ->  0   00 40
          1  1        0  1 ->  0   00 40
          0  0        1  1 ->  1   00 00
          1  0        1  1 ->  1   00 00
          0  1        1  1 ->  1   00 40
          1  1        1  1 ->  1   00 40
    |}]
;;

let%expect_test "the conflict flag sticks until the host writes 1 to it" =
  let sim = create () in
  writes sim (P.bind ~engine:0 ~pin:0 (Uio 2) @ P.bind ~engine:1 ~pin:0 (Uio 2));
  let both on =
    set sim ~engine:0 ~pin:0 ~value:0 ~enable:on;
    set sim ~engine:1 ~pin:0 ~value:0 ~enable:on
  in
  both 1;
  Cyclesim.cycle sim;
  both 0;
  Cyclesim.cycle sim;
  Stdio.printf "one conflict cycle, then none: %s\n" (conflicts sim);
  write sim (base + 0x53, 0xFB);
  Stdio.printf "writing 1s to the other bits: %s\n" (conflicts sim);
  write sim (base + 0x52, 0x04);
  Stdio.printf "writing 1 to bit 2 of the uo byte: %s\n" (conflicts sim);
  write sim (base + 0x53, 0x04);
  Stdio.printf "writing 1 to bit 2: %s\n" (conflicts sim);
  both 1;
  write sim (base + 0x53, 0x04);
  Stdio.printf "clearing during a conflict: %s\n" (conflicts sim);
  both 0;
  write sim (base + 0x53, 0x04);
  Stdio.printf "conflict gone, clear: %s\n" (conflicts sim);
  [%expect
    {|
    one conflict cycle, then none: 00 04
    writing 1s to the other bits: 00 04
    writing 1 to bit 2 of the uo byte: 00 04
    writing 1 to bit 2: 00 00
    clearing during a conflict: 00 04
    conflict gone, clear: 00 00
    |}]
;;

let%expect_test "uo pins: an output drives its value; released shows 0, or 1 if open-drain" =
  let sim = create () in
  writes sim (P.bind ~engine:1 ~pin:2 (Uo 5) @ P.bind ~engine:0 ~pin:4 (Uo 6) @ P.kinds [ Uo 6 ]);
  List.iter [ 0, 0; 1, 0; 0, 1; 1, 1 ] ~f:(fun (value, enable) ->
    set sim ~engine:1 ~pin:2 ~value ~enable;
    set sim ~engine:0 ~pin:4 ~value ~enable;
    Cyclesim.cycle sim;
    Stdio.printf
      "v %d en %d: uo5 (push-pull) %s  uo6 (open-drain) %s\n"
      value
      enable
      (show sim (Uo 5))
      (show sim (Uo 6)));
  [%expect
    {|
    v 0 en 0: uo5 (push-pull) 0  uo6 (open-drain) 1
    v 1 en 0: uo5 (push-pull) 0  uo6 (open-drain) 1
    v 0 en 1: uo5 (push-pull) 0  uo6 (open-drain) 0
    v 1 en 1: uo5 (push-pull) 1  uo6 (open-drain) 0
    |}]
;;

let%expect_test "engine levels: the bound pin, 2 cycles late; unbound pins read 0" =
  let sim = create () in
  writes
    sim
    (P.bind ~engine:0 ~pin:0 (Ui 3)
     @ P.bind ~engine:2 ~pin:7 (Uio 5)
     @ P.bind ~engine:1 ~pin:1 (Uo 0)
     @ [ base + 9, 0x98 ] (* engine 1 pin 1: bound to 24, nothing *));
  Stdio.printf "cycle  ui3 uio5 | e0.0 e2.7 e1.1 e1.0(unbound)\n";
  List.iteri [ 1, 0; 0, 1; 0, 0; 1, 1; 1, 1; 0, 0 ] ~f:(fun n (a, b) ->
    (inputs sim).ui_in := Bits.of_int ~width:8 (a lsl 3);
    (inputs sim).uio_in := Bits.of_int ~width:8 (0xFF lxor (1 lsl 5) lor (b lsl 5));
    Cyclesim.cycle sim;
    Stdio.printf
      "%5d   %d   %d   |   %d    %d    %d    %d\n"
      n
      a
      b
      (level sim ~engine:0 ~pin:0)
      (level sim ~engine:2 ~pin:7)
      (level sim ~engine:1 ~pin:1)
      (level sim ~engine:1 ~pin:0));
  (* an engine pin bound to nothing drives nothing *)
  set_all sim ~engine:1 ~value:0xFF ~enable:0xFF;
  Cyclesim.cycle sim;
  Stdio.printf "engine 1 drives everything: %s, uo %02x\n" (show sim (Uio 0)) (get (after sim).uo_out);
  [%expect
    {|
    cycle  ui3 uio5 | e0.0 e2.7 e1.1 e1.0(unbound)
        0   1   0   |   0    0    0    0
        1   0   1   |   1    0    0    0
        2   0   0   |   0    1    0    0
        3   1   1   |   0    0    0    0
        4   1   1   |   1    1    0    0
        5   0   0   |   1    1    0    0
    engine 1 drives everything: z, uo 00
    |}]
;;

let%expect_test "copies of a ui level: 3 cycles late, enabled, inverted if set" =
  let sim = create () in
  writes
    sim
    (P.copy ~from:(Ui 3) (Uo 0)
     @ P.copy ~inverted:true ~from:(Ui 3) (Uio 0)
     @ P.copy ~from:(Uio 7) (Uio 1));
  Stdio.printf "cycle  ui3 uio7 | uo0 uio0 uio1\n";
  List.iteri [ 0, 0; 1, 0; 0, 1; 0, 0; 0, 0; 0, 0 ] ~f:(fun n (a, b) ->
    (inputs sim).ui_in := Bits.of_int ~width:8 (a lsl 3);
    (inputs sim).uio_in := Bits.of_int ~width:8 (b lsl 7);
    Cyclesim.cycle sim;
    Stdio.printf
      "%5d   %d   %d   |  %s   %s    %s\n"
      n
      a
      b
      (show sim (Uo 0))
      (show sim (Uio 0))
      (show sim (Uio 1)));
  [%expect
    {|
    cycle  ui3 uio7 | uo0 uio0 uio1
        0   0   0   |  0   1    0
        1   1   0   |  0   1    0
        2   0   1   |  0   1    0
        3   0   0   |  1   0    0
        4   0   0   |  0   1    1
        5   0   0   |  0   1    0
    |}]
;;

let%expect_test "USB: D+ follows D-'s drive inverted, released with it; an engine drive of D+ overrides" =
  let sim = create () in
  (* engine 1: D- (pin 0) on uio 1, D+ (pin 1) on uio 0, both inout *)
  writes
    sim
    (P.bind ~engine:1 ~pin:0 (Uio 1)
     @ P.bind ~engine:1 ~pin:1 (Uio 0)
     @ P.copy ~inverted:true ~follow:true ~from:(Uio 1) (Uio 0));
  Stdio.printf "cycle  D- v en  D+ v en | after the edge: D- D+\n";
  List.iteri
    [ 0, 0, 0, 0; 0, 1, 0, 0; 1, 1, 0, 0; 0, 1, 0, 0; 0, 1, 0, 1; 0, 0, 0, 1; 0, 0, 0, 0 ]
    ~f:(fun n (vm, em, vp, ep) ->
      set sim ~engine:1 ~pin:0 ~value:vm ~enable:em;
      set sim ~engine:1 ~pin:1 ~value:vp ~enable:ep;
      Cyclesim.cycle sim;
      Stdio.printf
        "%5d      %d  %d     %d  %d |                 %s  %s\n"
        n
        vm
        em
        vp
        ep
        (show sim (Uio 1))
        (show sim (Uio 0)));
  [%expect
    {|
    cycle  D- v en  D+ v en | after the edge: D- D+
        0      0  0     0  0 |                 z  z
        1      0  1     0  0 |                 0  1
        2      1  1     0  0 |                 1  0
        3      0  1     0  0 |                 0  1
        4      0  1     0  1 |                 0  0
        5      0  0     0  1 |                 z  0
        6      0  0     0  0 |                 z  z
    |}]
;;

let%expect_test "a copy of an open-drain pin; an open-drain copy never drives high" =
  let sim = create () in
  (* engine 0 pin 0 open-drain on uio 3; uo 2 copies its drive (released
     shows 1 on an open-drain uo); uio 4 is open-drain and copies ui 1 *)
  writes
    sim
    (P.bind ~engine:0 ~pin:0 (Uio 3)
     @ P.kinds [ Uio 3; Uo 2; Uio 4 ]
     @ P.copy ~follow:true ~from:(Uio 3) (Uo 2)
     @ P.copy ~from:(Ui 1) (Uio 4));
  List.iter [ 0, 0; 1, 0; 0, 2; 1, 2 ] ~f:(fun (en, ui) ->
    set sim ~engine:0 ~pin:0 ~value:1 ~enable:en;
    (inputs sim).ui_in := Bits.of_int ~width:8 ui;
    for _ = 1 to 3 do
      Cyclesim.cycle sim
    done;
    Stdio.printf
      "e0.0 en %d ui1 %d: uio3 %s uo2 %s uio4 %s\n"
      en
      (bit ui 1)
      (show sim (Uio 3))
      (show sim (Uo 2))
      (show sim (Uio 4)));
  [%expect
    {|
    e0.0 en 0 ui1 0: uio3 z uo2 1 uio4 0
    e0.0 en 1 ui1 0: uio3 0 uo2 0 uio4 0
    e0.0 en 0 ui1 1: uio3 z uo2 1 uio4 z
    e0.0 en 1 ui1 1: uio3 0 uo2 0 uio4 z
    |}]
;;

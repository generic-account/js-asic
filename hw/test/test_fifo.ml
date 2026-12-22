open! Base
open Hardcaml

module F = Js_asic.Fifo.Make (struct
    let width = 8
    let depth = 4
  end)

module Sim = Cyclesim.With_interface (F.I) (F.O)

(* One cycle with the given inputs; prints the inputs and then the outputs
   as they are after the clock edge. *)
let step sim ?(push = None) ?(pop = false) ?(clear = false) () =
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs sim in
  i.F.I.clear := Bits.of_bool clear;
  i.push := Bits.of_bool (Option.is_some push);
  i.data_in := Bits.of_int ~width:8 (Option.value push ~default:0);
  i.pop := Bits.of_bool pop;
  Cyclesim.cycle sim;
  let input =
    String.concat
      ~sep:" "
      (List.filter_opt
         [ Option.map push ~f:(Printf.sprintf "push %02x")
         ; Option.some_if pop "pop"
         ; Option.some_if clear "clear"
         ])
  in
  (* data_out is only meaningful while has_data *)
  let data_out =
    if Bits.to_bool !(o.F.O.has_data)
    then Printf.sprintf "%02x" (Bits.to_int !(o.data_out))
    else "--"
  in
  Stdio.printf
    "%-16s -> level %d  has_data %d  has_room %d  data_out %s\n"
    input
    (Bits.to_int !(o.level))
    (Bits.to_int !(o.has_data))
    (Bits.to_int !(o.has_room))
    data_out
;;

let create () =
  let sim = Sim.create F.create in
  step sim ~clear:true ();
  sim
;;

let%expect_test "push then pop; data_out shows the oldest word ahead" =
  let sim = create () in
  step sim ~push:(Some 0x11) ();
  step sim ~push:(Some 0x22) ();
  step sim ~push:(Some 0x33) ();
  step sim ~pop:true ();
  step sim ~pop:true ();
  step sim ~pop:true ();
  [%expect
    {|
    clear            -> level 0  has_data 0  has_room 1  data_out --
    push 11          -> level 1  has_data 1  has_room 1  data_out 11
    push 22          -> level 2  has_data 1  has_room 1  data_out 11
    push 33          -> level 3  has_data 1  has_room 1  data_out 11
    pop              -> level 2  has_data 1  has_room 1  data_out 22
    pop              -> level 1  has_data 1  has_room 1  data_out 33
    pop              -> level 0  has_data 0  has_room 1  data_out --
    |}]
;;

let%expect_test "push when full is ignored; pop when empty is ignored" =
  let sim = create () in
  List.iter [ 0xa1; 0xa2; 0xa3; 0xa4; 0xee ] ~f:(fun d -> step sim ~push:(Some d) ());
  List.iter (List.range 0 5) ~f:(fun _ -> step sim ~pop:true ());
  step sim ~push:(Some 0xb1) ();
  step sim ~pop:true ();
  [%expect
    {|
    clear            -> level 0  has_data 0  has_room 1  data_out --
    push a1          -> level 1  has_data 1  has_room 1  data_out a1
    push a2          -> level 2  has_data 1  has_room 1  data_out a1
    push a3          -> level 3  has_data 1  has_room 1  data_out a1
    push a4          -> level 4  has_data 1  has_room 0  data_out a1
    push ee          -> level 4  has_data 1  has_room 0  data_out a1
    pop              -> level 3  has_data 1  has_room 1  data_out a2
    pop              -> level 2  has_data 1  has_room 1  data_out a3
    pop              -> level 1  has_data 1  has_room 1  data_out a4
    pop              -> level 0  has_data 0  has_room 1  data_out --
    pop              -> level 0  has_data 0  has_room 1  data_out --
    push b1          -> level 1  has_data 1  has_room 1  data_out b1
    pop              -> level 0  has_data 0  has_room 1  data_out --
    |}]
;;

let%expect_test "push and pop together: when full both happen, when empty only the push" =
  let sim = create () in
  step sim ~push:(Some 0xc0) ~pop:true ();
  step sim ~push:(Some 0xc1) ~pop:true ();
  List.iter [ 0xc2; 0xc3; 0xc4 ] ~f:(fun d -> step sim ~push:(Some d) ());
  step sim ~push:(Some 0xc5) ~pop:true ();
  step sim ~push:(Some 0xc6) ~pop:true ();
  List.iter (List.range 0 4) ~f:(fun _ -> step sim ~pop:true ());
  [%expect
    {|
    clear            -> level 0  has_data 0  has_room 1  data_out --
    push c0 pop      -> level 1  has_data 1  has_room 1  data_out c0
    push c1 pop      -> level 1  has_data 1  has_room 1  data_out c1
    push c2          -> level 2  has_data 1  has_room 1  data_out c1
    push c3          -> level 3  has_data 1  has_room 1  data_out c1
    push c4          -> level 4  has_data 1  has_room 0  data_out c1
    push c5 pop      -> level 4  has_data 1  has_room 0  data_out c2
    push c6 pop      -> level 4  has_data 1  has_room 0  data_out c3
    pop              -> level 3  has_data 1  has_room 1  data_out c4
    pop              -> level 2  has_data 1  has_room 1  data_out c5
    pop              -> level 1  has_data 1  has_room 1  data_out c6
    pop              -> level 0  has_data 0  has_room 1  data_out --
    |}]
;;

let%expect_test "clear empties the FIFO, even with a push in the same cycle" =
  let sim = create () in
  step sim ~push:(Some 0xd1) ();
  step sim ~push:(Some 0xd2) ();
  step sim ~push:(Some 0xd3) ~clear:true ();
  step sim ~pop:true ();
  step sim ~push:(Some 0xd4) ();
  [%expect
    {|
    clear            -> level 0  has_data 0  has_room 1  data_out --
    push d1          -> level 1  has_data 1  has_room 1  data_out d1
    push d2          -> level 2  has_data 1  has_room 1  data_out d1
    push d3 clear    -> level 0  has_data 0  has_room 1  data_out --
    pop              -> level 0  has_data 0  has_room 1  data_out --
    push d4          -> level 1  has_data 1  has_room 1  data_out d4
    |}]
;;

(* Random pushes and pops against a list model, for a few depths. *)
let random_against_model ~depth =
  let module F =
    Js_asic.Fifo.Make (struct
      let width = 8
      let depth = depth
    end)
  in
  let module Sim = Cyclesim.With_interface (F.I) (F.O) in
  let sim = Sim.create F.create in
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs sim in
  i.clear := Bits.vdd;
  Cyclesim.cycle sim;
  i.clear := Bits.gnd;
  let rand = Random.State.make [| depth |] in
  let model = ref [] in
  let errors = ref 0 in
  for n = 1 to 2000 do
    let push = Random.State.bool rand in
    let pop = Random.State.bool rand in
    let data = n % 256 in
    i.push := Bits.of_bool push;
    i.pop := Bits.of_bool pop;
    i.data_in := Bits.of_int ~width:8 data;
    Cyclesim.cycle sim;
    let popped = pop && not (List.is_empty !model) in
    let after_pop = if popped then List.tl_exn !model else !model in
    if push && (List.length !model < depth || popped)
    then model := after_pop @ [ data ]
    else model := after_pop;
    let level = List.length !model in
    let ok =
      Bits.to_int !(o.level) = level
      && Bool.equal (Bits.to_bool !(o.has_data)) (level > 0)
      && Bool.equal (Bits.to_bool !(o.has_room)) (level < depth)
      && (level = 0 || Bits.to_int !(o.data_out) = List.hd_exn !model)
    in
    if not ok then Int.incr errors
  done;
  Stdio.printf "depth %2d: %d mismatches in 2000 cycles\n" depth !errors
;;

let%expect_test "random pushes and pops match a list model" =
  List.iter [ 2; 3; 4; 5; 8; 16 ] ~f:(fun depth -> random_against_model ~depth);
  [%expect
    {|
    depth  2: 0 mismatches in 2000 cycles
    depth  3: 0 mismatches in 2000 cycles
    depth  4: 0 mismatches in 2000 cycles
    depth  5: 0 mismatches in 2000 cycles
    depth  8: 0 mismatches in 2000 cycles
    depth 16: 0 mismatches in 2000 cycles
    |}]
;;

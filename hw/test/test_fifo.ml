open! Base
open Hardcaml

module Test (Config : Js_asic.Fifo.Config) = struct
  module F = Js_asic.Fifo.Make (Config)
  module Sim = Cyclesim.With_interface (F.I) (F.O)

  let sim = ref None

  (* One cycle with the given inputs; prints the inputs and then the
     outputs as they are after the clock edge. *)
  let step ?push ?(take = false) ?(commit = false) ?(rewind = false) ?(clear = false) () =
    let sim = Option.value_exn !sim in
    let i = Cyclesim.inputs sim in
    let o = Cyclesim.outputs sim in
    i.F.I.clear := Bits.of_bool clear;
    i.push := Bits.of_bool (Option.is_some push);
    i.data_in := Bits.of_int ~width:F.entry_width (Option.value push ~default:0);
    i.take := Bits.of_bool take;
    i.commit := Bits.of_bool commit;
    i.rewind := Bits.of_bool rewind;
    Cyclesim.cycle sim;
    let input =
      String.concat
        ~sep:" "
        (List.filter_opt
           [ Option.map push ~f:(Printf.sprintf "push %x")
           ; Option.some_if take "take"
           ; Option.some_if commit "commit"
           ; Option.some_if rewind "rewind"
           ; Option.some_if clear "clear"
           ])
    in
    (* data_out is only meaningful while available *)
    let data_out =
      if Bits.to_int !(o.F.O.available) > 0 then Bits.to_constant !(o.data_out) |> Constant.to_hex_string ~signedness:Unsigned else "--"
    in
    Stdio.printf
      "%-18s -> level %d  available %d  room %d  has_data %d  has_room %d  data_out %s\n"
      input
      (Bits.to_int !(o.level))
      (Bits.to_int !(o.available))
      (Bits.to_int !(o.room))
      (Bits.to_int !(o.has_data))
      (Bits.to_int !(o.has_room))
      data_out
  ;;

  let create () =
    sim := Some (Sim.create F.create);
    step ~clear:true ()
  ;;
end

module B = Test (struct
    let width = 8
    let depth = 4
  end)

let%expect_test "push then pop (take + commit); data_out shows the oldest word ahead" =
  let open B in
  create ();
  step ~push:0x11 ();
  step ~push:0x22 ();
  step ~push:0x33 ();
  for _ = 1 to 3 do step ~take:true ~commit:true () done;
  [%expect
    {|
    clear              -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    push 11            -> level 1  available 1  room 3  has_data 1  has_room 1  data_out 11
    push 22            -> level 2  available 2  room 2  has_data 1  has_room 1  data_out 11
    push 33            -> level 3  available 3  room 1  has_data 1  has_room 1  data_out 11
    take commit        -> level 2  available 2  room 2  has_data 1  has_room 1  data_out 22
    take commit        -> level 1  available 1  room 3  has_data 1  has_room 1  data_out 33
    take commit        -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    |}]
;;

let%expect_test "full: a push is dropped, even with a pop in the cycle; empty: a take is ignored" =
  let open B in
  create ();
  List.iter [ 0xa1; 0xa2; 0xa3; 0xa4; 0xee ] ~f:(fun d -> step ~push:d ());
  step ~push:0xef ~take:true ~commit:true ();
  for _ = 1 to 4 do step ~take:true ~commit:true () done;
  step ~push:0xb1 ~take:true ~commit:true ();
  step ~take:true ~commit:true ();
  [%expect
    {|
    clear              -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    push a1            -> level 1  available 1  room 3  has_data 1  has_room 1  data_out a1
    push a2            -> level 2  available 2  room 2  has_data 1  has_room 1  data_out a1
    push a3            -> level 3  available 3  room 1  has_data 1  has_room 1  data_out a1
    push a4            -> level 4  available 4  room 0  has_data 1  has_room 0  data_out a1
    push ee            -> level 4  available 4  room 0  has_data 1  has_room 0  data_out a1
    push ef take commit -> level 3  available 3  room 1  has_data 1  has_room 1  data_out a2
    take commit        -> level 2  available 2  room 2  has_data 1  has_room 1  data_out a3
    take commit        -> level 1  available 1  room 3  has_data 1  has_room 1  data_out a4
    take commit        -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    take commit        -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    push b1 take commit -> level 1  available 1  room 3  has_data 1  has_room 1  data_out b1
    take commit        -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    |}]
;;

let%expect_test "stream cursor: takes are peeks; rewind replays, commit removes what was taken" =
  let open B in
  create ();
  List.iter [ 0x11; 0x22; 0x33 ] ~f:(fun d -> step ~push:d ());
  step ~take:true ();
  step ~take:true ();
  step ~rewind:true ();
  step ~take:true ~commit:true ~rewind:true ();
  step ~take:true ();
  step ~take:true ~commit:true ();
  step ~push:0x44 ~take:true ();
  step ~take:true ();
  step ~take:true ();
  step ~commit:true ();
  [%expect
    {|
    clear              -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    push 11            -> level 1  available 1  room 3  has_data 1  has_room 1  data_out 11
    push 22            -> level 2  available 2  room 2  has_data 1  has_room 1  data_out 11
    push 33            -> level 3  available 3  room 1  has_data 1  has_room 1  data_out 11
    take               -> level 3  available 2  room 1  has_data 1  has_room 1  data_out 22
    take               -> level 3  available 1  room 1  has_data 1  has_room 1  data_out 33
    rewind             -> level 3  available 3  room 1  has_data 1  has_room 1  data_out 11
    take commit rewind -> level 3  available 3  room 1  has_data 1  has_room 1  data_out 11
    take               -> level 3  available 2  room 1  has_data 1  has_room 1  data_out 22
    take commit        -> level 1  available 1  room 3  has_data 1  has_room 1  data_out 33
    push 44 take       -> level 2  available 1  room 2  has_data 1  has_room 1  data_out 44
    take               -> level 2  available 0  room 2  has_data 1  has_room 1  data_out --
    take               -> level 2  available 0  room 2  has_data 1  has_room 1  data_out --
    commit             -> level 0  available 0  room 4  has_data 0  has_room 1  data_out --
    |}]
;;

module W = Test (struct
    let width = 36
    let depth = 2
  end)

let%expect_test "words of 3 entries: visible whole after the last; one pushed into a full FIFO drops" =
  let open W in
  create ();
  step ~push:0x1111 ();
  step ~push:0x2222 ();
  step ~push:0x3 ();
  step ~push:0x4444 ~take:true ();
  step ~push:0x5555 ~rewind:true ();
  step ~push:0x6 ();
  step ~push:0x7777 ();
  step ~push:0x8888 ();
  step ~push:0x9 ();
  step ~take:true ~commit:true ();
  step ~clear:true ~push:0xaaaa ();
  [%expect
    {|
    clear              -> level 0  available 0  room 2  has_data 0  has_room 1  data_out --
    push 1111          -> level 0  available 0  room 1  has_data 0  has_room 1  data_out --
    push 2222          -> level 0  available 0  room 1  has_data 0  has_room 1  data_out --
    push 3             -> level 1  available 1  room 1  has_data 1  has_room 1  data_out 322221111
    push 4444 take     -> level 1  available 0  room 0  has_data 1  has_room 0  data_out --
    push 5555 rewind   -> level 1  available 1  room 0  has_data 1  has_room 0  data_out 322221111
    push 6             -> level 2  available 2  room 0  has_data 1  has_room 0  data_out 322221111
    push 7777          -> level 2  available 2  room 0  has_data 1  has_room 0  data_out 322221111
    push 8888          -> level 2  available 2  room 0  has_data 1  has_room 0  data_out 322221111
    push 9             -> level 2  available 2  room 0  has_data 1  has_room 0  data_out 322221111
    take commit        -> level 1  available 1  room 1  has_data 1  has_room 1  data_out 655554444
    push aaaa clear    -> level 0  available 0  room 2  has_data 0  has_room 1  data_out --
    |}]
;;

(* Random pushes, takes, commits and rewinds against a list model. *)
let random_against_model ~width ~depth =
  let module F =
    Js_asic.Fifo.Make (struct
      let width = width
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
  let rand = Random.State.make [| depth; width |] in
  let k = F.entries in
  let words = ref [] (* visible, oldest first *) and taken = ref 0 in
  let partial = ref [] and j = ref 0 and lost = ref false in
  let errors = ref 0 in
  for n = 1 to 3000 do
    let push = Random.State.int rand 3 > 0 in
    let take = Random.State.bool rand in
    let commit = Random.State.int rand 4 = 0 in
    let rewind = Random.State.int rand 8 = 0 in
    let data = Random.State.int rand (1 lsl F.entry_width) in
    i.push := Bits.of_bool push;
    i.data_in := Bits.of_int ~width:F.entry_width data;
    i.take := Bits.of_bool take;
    i.commit := Bits.of_bool commit;
    i.rewind := Bits.of_bool rewind;
    Cyclesim.cycle sim;
    let level = List.length !words in
    let opened = !j > 0 && not !lost in
    let room = depth - level - Bool.to_int opened in
    let completed = ref None in
    if push
    then (
      if !j = 0 then (lost := room = 0; partial := []);
      if not !lost then partial := !partial @ [ data ];
      if !j = k - 1
      then (
        if not !lost then completed := Some !partial;
        j := 0)
      else Int.incr j);
    let took = take && !taken < level in
    let after = !taken + Bool.to_int took in
    if rewind then taken := 0
    else if commit then (words := List.drop !words after; taken := 0)
    else taken := after;
    Option.iter !completed ~f:(fun w -> words := !words @ [ w ]);
    ignore n;
    let level = List.length !words in
    let opened = !j > 0 && not !lost in
    let value w =
      Bits.concat_lsb
        (List.mapi w ~f:(fun e entry -> Bits.of_int ~width:(Int.min 16 (width - (16 * e))) entry))
    in
    let ok =
      Bits.to_int !(o.level) = level
      && Bits.to_int !(o.available) = level - !taken
      && Bits.to_int !(o.room) = depth - level - Bool.to_int opened
      && (level - !taken = 0 || Bits.equal !(o.data_out) (value (List.nth_exn !words !taken)))
    in
    if not ok then Int.incr errors
  done;
  Stdio.printf "width %2d depth %2d: %d mismatches in 3000 cycles\n" width depth !errors
;;

let%expect_test "random pushes, takes, commits and rewinds match a list model" =
  List.iter [ 8, 2; 8, 3; 16, 5; 20, 8; 36, 4; 99, 2; 8, 16 ] ~f:(fun (width, depth) ->
    random_against_model ~width ~depth);
  [%expect
    {|
    width  8 depth  2: 0 mismatches in 3000 cycles
    width  8 depth  3: 0 mismatches in 3000 cycles
    width 16 depth  5: 0 mismatches in 3000 cycles
    width 20 depth  8: 0 mismatches in 3000 cycles
    width 36 depth  4: 0 mismatches in 3000 cycles
    width 99 depth  2: 0 mismatches in 3000 cycles
    width  8 depth 16: 0 mismatches in 3000 cycles
    |}]
;;

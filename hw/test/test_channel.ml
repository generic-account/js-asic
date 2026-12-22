open! Base
open Hardcaml
module Channel = Js_asic.Channel

module Test (Config : Channel.Config) = struct
  module F = Channel.Make (Config)
  module Sim = Cyclesim.With_interface (F.I) (F.O)

  let create () =
    let sim = Sim.create F.create in
    let i = Cyclesim.inputs sim in
    let o = Cyclesim.outputs sim in
    let step ?(clear = false) ?(addr = 0) ?write ?push ?(pop = false)
        ?(read = false) ?(commit = false) ?(rewind = false) () =
      i.clear := Bits.of_bool clear;
      i.bus.addr := Bits.of_int ~width:16 (Config.base + addr);
      i.bus.write := Bits.of_bool (Option.is_some write);
      i.bus.wdata := Bits.of_int ~width:8 (Option.value write ~default:0);
      i.bus.read := Bits.of_bool pop;
      i.push := Bits.of_bool (Option.is_some push);
      i.data_in := Bits.of_int ~width:Config.width (Option.value push ~default:0);
      i.read := Bits.of_bool read;
      i.commit := Bits.of_bool commit;
      i.rewind := Bits.of_bool rewind;
      Cyclesim.cycle sim
    in
    step ~clear:true ();
    step, o
  ;;
end

module Config = struct
  let entries = 256
  let width = 8
  let base = 0x300
  let direction = Channel.From_host
end

module Tx = Test (Config)
module Rx = Test (struct include Config let direction = Channel.To_host end)
module Wide = Test (struct include Config let width = 16 end)
module Wide_rx = Test (struct include Config let width = 16 let direction = Channel.To_host end)
module Small_tx = Test (struct include Config let entries = 4 end)
module Small_rx = Test (struct include Config let entries = 4 let direction = Channel.To_host end)

let n r = Bits.to_int !r

let%expect_test "abort, immediate replay, commit a prefix, append while reading" =
  let step, o = Tx.create () in
  let show () = Stdio.printf "%d/%d %02x\n" (n o.available) (n o.level) (n o.data_out) in
  List.iter [ 17; 34; 51 ] ~f:(fun write -> step ~write ());
  show ();
  step ~read:true ();
  show ();
  step ~read:true ();
  show ();
  step ~rewind:true ();
  show ();
  step ~read:true ~write:68 ();
  show ();
  step ~read:true ~commit:true ();
  show ();
  step ~rewind:true ();
  show ();
  step ~read:true ();
  show ();
  step ~read:true ();
  step ~commit:true ();
  show ();
  [%expect {|
    3/3 11
    2/3 22
    1/3 33
    3/3 11
    3/4 22
    2/2 33
    2/2 33
    1/2 44
    0/0 00 |}]
;;

let%expect_test "host preview: a pop's fetch wins over a push, which waits in the queue" =
  let step, o = Rx.create () in
  let show () = Stdio.printf "%d %02x %02x\n" (n o.level) (n o.data_out) (n o.bus.rdata) in
  step ~push:17 ();
  step ();
  step ~push:34 ();
  step ();
  show ();
  step ~pop:true ~push:51 ();
  show ();
  step ();
  show ();
  step ~pop:true ();
  show ();
  step ~pop:true ();
  show ();
  step ~pop:true ();
  step ~addr:5 ();
  show ();
  [%expect {|
    2 11 11
    2 22 11
    2 22 22
    1 33 22
    0 00 33
    0 00 02 |}]
;;

let%expect_test "full, overflow, replay across wrap and empty underrun" =
  let step, o = Tx.create () in
  for frame = 0 to 2 do
    let byte k = (k * 37 + (k / 256) + frame) land 255 in
    for k = 0 to 511 do step ~write:(byte k) () done;
    assert (n o.room = 0);
    step ~write:123 ();
    step ~addr:2 ();
    assert (n o.bus.rdata = 2);
    step ~addr:5 ();
    assert (n o.bus.rdata = 1);
    for pass = 0 to 1 do
      for k = 0 to 511 do
        assert (n o.data_out = byte k);
        step ~read:true ()
      done;
      assert (n o.available = 0 && n o.level = 512);
      step ~rewind:(pass = 0) ~commit:(pass = 1) ()
    done;
    step ~read:true ();
    step ~addr:5 ();
    assert (n o.bus.rdata = 3);
    step ~addr:5 ~write:3 ();
    step ~addr:4 ();
    assert (n o.bus.rdata = 2)
  done;
  [%expect {| |}]
;;

let%expect_test "16-bit words are atomic, low byte first" =
  let step, o = Wide.create () in
  step ~write:0xcd ();
  assert (n o.level = 0);
  step ~write:0xab ();
  assert (n o.data_out = 0xabcd);
  let step, o = Wide_rx.create () in
  step ~push:0xabcd ();
  step ~pop:true ();
  assert (n o.bus.rdata = 0xcd && n o.level = 1);
  step ~addr:6 ~pop:true ();
  assert (n o.bus.rdata = 0 && n o.level = 1);
  step ~pop:true ();
  assert (n o.bus.rdata = 0xab && n o.level = 0);
  [%expect {| |}]
;;

let%expect_test "breaking the contract: a write right after a write, with a fetch, is dropped" =
  let step, o = Tx.create () in
  for write = 1 to 5 do step ~write () done;
  step ~read:true ~write:99 ();
  assert (n o.level = 5 && n o.data_out = 2);
  step ~addr:5 ();
  assert (n o.bus.rdata = 1);
  (* every other cycle is fine, whatever the engine does *)
  step ~addr:5 ~write:1 ();
  step ~write:99 ~read:true ();
  step ~read:true ~rewind:true ();
  step ~write:100 ~read:true ();
  step ~rewind:true ();
  step ~write:101 ~read:true ();
  step ~addr:5 ~rewind:true ();
  assert (n o.bus.rdata = 0 && n o.level = 8);
  for k = 1 to 5 do
    assert (n o.data_out = k);
    step ~read:true ()
  done;
  List.iter [ 99; 100; 101 ] ~f:(fun k ->
    assert (n o.data_out = k);
    step ~read:true ());
  [%expect {| |}]
;;

let%expect_test "engine pushes every cycle until full, then the host drains every cycle" =
  let step, o = Rx.create () in
  for k = 0 to 511 do step ~push:(k land 255) () done;
  assert (n o.room = 0);
  step ~push:99 ();
  step ~addr:5 ();
  assert (n o.bus.rdata = 1);
  for k = 0 to 511 do
    step ~pop:true ();
    assert (n o.bus.rdata = k land 255)
  done;
  assert (n o.level = 0);
  [%expect {| |}]
;;

(* Random runs that keep the contract, against a model, on 8-word rings:
   writes and takes at most every other cycle. *)
let capacity = 8

let%expect_test "From_host, contract kept: no errors but misuse, data in order" =
  let step, o = Small_tx.create () in
  let rand = Random.State.make [| 7 |] in
  let words = Queue.create () in
  let head = ref 0 and cursor = ref 0 and tail = ref 0 in
  let wrote = ref false and took = ref false in
  let overflow = ref false and underrun = ref false and errors = ref 0 in
  let status = ref false and flags = ref 0 in
  for _ = 1 to 20000 do
    let level = !tail - !head and unread = !tail - !cursor in
    assert (n o.level = level && n o.available = unread);
    assert (n o.data_out = if unread > 0 then Queue.get words (!cursor - !head) else 0);
    if !status then assert (n o.bus.rdata = !flags);
    flags := Bool.to_int !overflow + (2 * Bool.to_int !underrun);
    let write = (not !wrote) && Random.State.int rand 3 = 0 in
    let rewind = Random.State.int rand 8 = 0 in
    let read = ((not !took) || rewind) && Random.State.int rand 2 = 0 in
    let commit = Random.State.int rand 6 = 0 in
    let clear_flags = (not write) && Random.State.int rand 50 = 0 in
    status := (not write) && not clear_flags;
    let data = Random.State.int rand 256 in
    if clear_flags then (overflow := false; underrun := false);
    if write && level = capacity then (overflow := true; Int.incr errors);
    if read && unread = 0 && not rewind then (underrun := true; Int.incr errors);
    let take = read && unread > 0 in
    let next = if rewind then !head else !cursor + Bool.to_int take in
    if commit && not rewind
    then (
      for _ = !head + 1 to next do ignore (Queue.dequeue_exn words : int) done;
      head := next);
    cursor := next;
    if write && level < capacity then (Queue.enqueue words data; Int.incr tail);
    wrote := write;
    took := take && not rewind;
    step ~read ~commit ~rewind
      ?write:(if write then Some data else if clear_flags then Some 3 else None)
      ~addr:(if write then 0 else 5) ()
  done;
  Stdio.printf "%d words, %d misuse errors\n" !tail !errors;
  [%expect {| 3734 words, 1471 misuse errors |}]
;;

let%expect_test "To_host, contract kept: the next byte shows the cycle after a pop" =
  let step, o = Small_rx.create () in
  let rand = Random.State.make [| 11 |] in
  let words = Queue.create () in
  let pushed = ref false and popped = ref false and preview = ref None in
  let count = ref 0 in
  for _ = 1 to 20000 do
    (match !preview with
     | Some b -> assert (n o.bus.rdata = b)
     | None -> ());
    let level = Queue.length words in
    assert (n o.level = level);
    assert (n o.data_out = Option.value (Queue.peek words) ~default:0);
    let push = (not !pushed) && Random.State.int rand 3 > 0 in
    let pop = (not !popped) && Random.State.int rand 2 = 0 in
    let data = Random.State.int rand 256 in
    preview := Some (Option.value (Queue.peek words) ~default:0);
    if pop && level > 0 then (ignore (Queue.dequeue_exn words : int); Int.incr count);
    if push && level < capacity then Queue.enqueue words data;
    pushed := push;
    popped := pop;
    step ?push:(if push then Some data else None) ~pop ()
  done;
  Stdio.printf "%d bytes read\n" !count;
  [%expect {| 6741 bytes read |}]
;;

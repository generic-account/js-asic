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

let%expect_test "host preview, concurrent push wins port, refill and pop" =
  let step, o = Rx.create () in
  let show () = Stdio.printf "%d %d %02x\n" (n o.level) (n o.host_ready) (n o.bus.rdata) in
  step ~push:17 ();
  step ~push:34 ();
  show ();
  step ();
  show ();
  step ~pop:true ~push:51 ();
  show ();
  step ~addr:5 ();
  show ();
  step ~pop:true ();
  show ();
  step ~pop:true ();
  show ();
  step ~pop:true ();
  step ~addr:5 ();
  show ();
  [%expect {|
    2 1 11
    2 1 11
    2 0 11
    2 1 00
    1 1 22
    0 0 33
    0 0 04 |}]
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
    assert (n o.bus.rdata = 2);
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
    assert (n o.bus.rdata = 7);
    step ~addr:5 ~write:6 ();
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

let%expect_test "queued write survives read and rewind contention" =
  let step, o = Tx.create () in
  for write = 1 to 5 do step ~write () done;
  step ~read:true ~write:99 ();
  assert (n o.level = 5 && n o.data_out = 2);
  step ~rewind:true ();
  assert (n o.data_out = 1);
  for k = 1 to 5 do
    assert (n o.data_out = k);
    step ~read:true ()
  done;
  step ~commit:true ();
  step ~addr:5 ();
  assert (n o.bus.rdata = 3);
  [%expect {| |}]
;;

let%expect_test "engine pushes uninterrupted until full, then host drains" =
  let step, o = Rx.create () in
  step ~push:0 ();
  step ~push:1 ();
  step ~push:2 ~pop:true ();
  for k = 3 to 512 do
    assert (n o.host_ready = 0);
    step ~push:(k land 255) ()
  done;
  assert (n o.room = 0);
  step ~push:99 ();
  step ~addr:5 ();
  assert (n o.bus.rdata = 3);
  for k = 1 to 512 do
    step ~pop:true ();
    assert (n o.bus.rdata = k land 255)
  done;
  assert (n o.level = 0);
  [%expect {| |}]
;;

open Hardcaml
module Spi = Js_asic.Host_spi
module Sim = Cyclesim.With_interface (Spi.I) (Spi.O)
open Js_asic.Host_spi_model

let exercise phase =
  let sim = Sim.create Spi.create in
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs ~clock_edge:Before sim in
  let ram = Array.make 256 0 in
  let base = 0x1200 in
  let port = 0x8000 in
  let fifo = Queue.create () in
  let accesses = ref [] in
  let value x = Bits.to_int !x in
  let pin x = if x then Bits.vdd else Bits.gnd in
  let tick selected high bit =
    i.cs_n := pin (not selected);
    i.sclk := pin high;
    i.mosi := pin bit;
    Cyclesim.cycle sim;
    if not selected then (
      assert (value o.miso_oe = 0);
      assert (value o.bus.write = 0 && value o.bus.read = 0));
    (* Registered preview, including the old head on a pop. *)
    let b = o.bus in
    let addr = value b.addr in
    let index = addr - base in
    let mapped = index >= 0 && index < 256 in
    let data =
      if mapped then ram.(index)
      else if addr = port && not (Queue.is_empty fifo) then Queue.peek fifo
      else 0
    in
    i.slave.rdata := Bits.of_int ~width:8 data;
    if value b.write = 1 then (
      let byte = value b.wdata in
      accesses := (addr, Some byte) :: !accesses;
      if mapped then ram.(index) <- byte;
      if addr = port then Queue.add byte fifo);
    if value b.read = 1 then (
      accesses := (addr, None) :: !accesses;
      if addr = port then ignore (Queue.take fifo))
  in
  let idle () = for _ = 1 to 2 do tick false false false done in
  i.clear := Bits.vdd;
  idle ();
  i.clear := Bits.gnd;
  let transfer ?(abort_high = false) bits expected =
    accesses := [];
    let result = ref [] in
    let byte = ref 0 in
    List.iteri (fun n bit ->
      for _ = 1 to phase () do tick true false bit done;
      tick true true bit;
      assert (value o.miso_oe = 1);
      byte := ((!byte lsl 1) lor value o.miso) land 255;
      if n >= 32 && n mod 8 = 7 then result := !byte :: !result;
      for _ = 2 to phase () do tick true true bit done)
      bits;
    if not abort_high then for _ = 1 to phase () do tick true false false done;
    idle ();
    assert (List.rev !accesses = expected);
    List.rev !result
  in
  let send bits expected = ignore (transfer bits expected) in
  let bytes = [ 0xa5; 0x42; 0x81; 0x7e ] in
  let writes addr = List.map (fun x -> addr, Some x) bytes in
  let reads addr n = List.init n (fun _ -> addr, None) in
  send (write base bytes) (List.mapi (fun j x -> base + j, Some x) bytes);
  assert (transfer (read base 4) (List.init 4 (fun j -> base + j, None)) = bytes);
  send (write ~fixed:true port bytes) (writes port);
  send (read port 0) [];
  for n = 1 to 39 do
    ignore (transfer ~abort_high:true (List.take n (read ~fixed:true port 1)) [])
  done;
  for n = 1 to 31 do
    send (List.take n (write base [ 0xff ])) []
  done;
  let partial = List.take 45 (read ~fixed:true port 2) in
  assert (transfer partial (reads port 1) = [ 0xa5 ]);
  assert (transfer (read ~fixed:true port 3) (reads port 3) = List.tl bytes);
  assert (Queue.is_empty fifo);
  assert (transfer (read ~fixed:true base 2) (reads base 2) = [ 0xa5; 0xa5 ]);
  send (write 65535 [ 1; 2 ]) [ 65535, Some 1; 0, Some 2 ];
  send (write base [ 3 ]) [ base, Some 3 ]
;;

let%expect_test "mode 0 bursts and truncation" =
  exercise (fun () -> 2);
  exercise (fun () -> 64);
  let rng = Random.State.make [| 17 |] in
  exercise (fun () -> 2 + Random.State.int rng 8);
  print_endline "fast, slow and jittered transfers passed";
  [%expect {| fast, slow and jittered transfers passed |}]
;;

(* The Tiny Tapeout top through its SPI host port: load the uart board's
   transmitter (dsl/examples/boards.ml [uart], its host image from the
   compiler: jsc -image transmitter uart), bind its tx to uo 0, set the
   baud divisor, push a byte and start; uo 0 must then carry the 8E1
   character as the interpreter says (dsl/interp/test/t_examples.ml,
   uart_duplex): the engine's first cycle is the one after the start's bus
   write, its start bit is on the wire 2 cycles after that, and each bit is
   the divisor long. The full co-simulation is cosim/. *)
open! Base
open Hardcaml
module Top = Js_asic.Top
module Sim = Cyclesim.With_interface (Top.I) (Top.O)

(* jsc -image transmitter uart: (address from the engine's base, byte). The
   engine is the chip's only one, at base 0. *)
let image =
  let prog =
    [ 0x02; 0xc0; 0x80; 0x00; 0x90; 0xb4; 0x00; 0x08; 0x02; 0x84; 0x1f; 0xc0
    ; 0x4f; 0x00; 0x00; 0xc0; 0x00; 0x00; 0x00; 0x00; 0x90; 0x04; 0x00; 0x10 ]
  in
  (* configuration from 0x84e, 255 bytes: these are the non-zero ones *)
  let config =
    [ 0x84e, 0xe0; 0x84f, 0xa7; 0x850, 0x40; 0x854, 0x04; 0x859, 0x10; 0x87e, 0x1c; 0x87f, 0x3c
    ; 0x89d, 0x50; 0x89e, 0x3f; 0x89f, 0x7e; 0x8cc, 0x01; 0x8cd, 0x02; 0x8ce, 0x02; 0x8cf, 0x02
    ; 0x8d0, 0x02; 0x8d1, 0x02; 0x93d, 0x07 ]
  in
  let config_bytes =
    List.init 255 ~f:(fun k ->
      Option.value (List.Assoc.find config ~equal:Int.equal (0x84e + k)) ~default:0)
  in
  [ 0x4e, prog; 0x84e, config_bytes ]
;;

(* The compiler's placement of the transmitter's registers: baud_divisor is
   RF word 3; send_bytes is entry 0; tx_data is channel 0; tx is local pin 0. *)
let p = Js_asic.Isa.default
let rf_at = (Js_asic.Core.Map.find p "rf").at
let ctrl_at = (Js_asic.Core.Map.find p "ctrl").at
let tx_data_at = List.hd_exn (Js_asic.Chan_port.regions p Top.slots)
let pin_share = Top.layout.pin_share_base

let%expect_test "uart transmitter through host SPI" =
  let sim = Sim.create ~config:Cyclesim.Config.trace_all Top.create in
  let i = Cyclesim.inputs sim in
  let o = Cyclesim.outputs ~clock_edge:Before sim in
  let strobe = Option.value_exn (Cyclesim.lookup_node_by_name sim "spi_bus_write") in
  let now = ref 0 in
  let writes = ref [] in
  let ui = ref 0x80 (* cs_n high *) in
  (* uo 0's changes: (cycle, level) *)
  let edges = ref [] and last = ref 0 in
  let cycle () =
    i.ui_in := Bits.of_int ~width:8 !ui;
    Cyclesim.cycle_check sim;
    Cyclesim.cycle_before_clock_edge sim;
    if Bits.to_bool (Cyclesim.Node.to_bits strobe) then writes := !now :: !writes;
    let uo0 = Bits.to_int !(o.uo_out) land 1 in
    if uo0 <> !last then (
      last := uo0;
      edges := (!now, uo0) :: !edges);
    Cyclesim.cycle_at_clock_edge sim;
    Cyclesim.cycle_after_clock_edge sim;
    Int.incr now
  in
  let pins ~sclk ~mosi ~cs_n =
    ui := (Bool.to_int sclk lsl Top.sclk_pin) lor (Bool.to_int mosi lsl Top.mosi_pin) lor (Bool.to_int cs_n lsl Top.cs_n_pin)
  in
  let hold n = for _ = 1 to n do cycle () done in
  (* a frame, mode 0, 2 cycles a phase; miso sampled on each rise *)
  let frame bytes =
    pins ~sclk:false ~mosi:false ~cs_n:false;
    hold 2;
    let got = ref [] in
    List.iter (Js_asic.Host_spi_model.bits bytes) ~f:(fun b ->
      pins ~sclk:false ~mosi:b ~cs_n:false;
      hold 2;
      pins ~sclk:true ~mosi:b ~cs_n:false;
      hold 1;
      got := Bits.to_bool (Bits.bit !(o.uo_out) Top.miso_pin) :: !got;
      hold 1);
    pins ~sclk:false ~mosi:false ~cs_n:false;
    hold 2;
    pins ~sclk:false ~mosi:false ~cs_n:true;
    hold 2;
    List.rev !got
  in
  let write addr bytes = ignore (frame (Js_asic.Host_spi_model.header false 0 addr @ bytes) : bool list) in
  let read addr n =
    let bits = frame ((Js_asic.Host_spi_model.header false 128 addr) @ (0 :: List.init n ~f:(fun _ -> 0))) in
    List.chunks_of (List.drop bits 32) ~length:8
    |> List.map ~f:(List.fold ~init:0 ~f:(fun a b -> (a lsl 1) lor Bool.to_int b))
  in
  (* reset, then load *)
  i.rst_n := Bits.gnd;
  hold 4;
  i.rst_n := Bits.vdd;
  hold 4;
  List.iter image ~f:(fun (a, bytes) -> write a bytes);
  let bind = 0x80 lor Js_asic.Pin_share.Phys.number (Uo 0) in
  write pin_share [ bind ];
  Stdio.printf "binding of engine pin 0 reads back 0x%02x\n" (List.hd_exn (read pin_share 1));
  write (rf_at + (2 * 3)) [ 20; 0 ];
  write tx_data_at [ 0x55 ];
  hold 8;
  Stdio.printf "uo 0 idles at %d\n" !last;
  writes := [];
  edges := [];
  write ctrl_at [ 0x80 lor 0 ];
  let s = List.hd_exn !writes in
  hold ((11 * 20) + 40);
  (* the wire from the start's bus write *)
  let got = List.rev_map !edges ~f:(fun (t, v) -> t - s, v) in
  (* the interpreter: engine cycle 0 is s + 1, the start bit from its
     cycle 2, then 8 data bits LSB first, even parity, stop; 20 a bit *)
  let levels =
    let d = List.init 8 ~f:(fun k -> (0x55 lsr k) land 1 = 1) in
    (false :: d) @ [ List.fold d ~init:false ~f:Bool.( <> ); true ]
  in
  let expected =
    List.filter_mapi levels ~f:(fun k l ->
      let prev = if k = 0 then true else List.nth_exn levels (k - 1) in
      if Bool.equal l prev then None else Some (1 + 2 + (20 * k), Bool.to_int l))
  in
  Stdio.printf "edges of uo 0 (cycles after the start's bus write):\n  %s\n"
    (String.concat ~sep:" " (List.map got ~f:(fun (t, v) -> Printf.sprintf "%d:%d" t v)));
  Stdio.printf "as the interpreter says: %b\n" ([%equal: (int * int) list] got expected);
  [%expect {|
    binding of engine pin 0 reads back 0x88
    uo 0 idles at 1
    edges of uo 0 (cycles after the start's bus write):
      3:0 23:1 43:0 63:1 83:0 103:1 123:0 143:1 163:0 203:1
    as the interpreter says: true
    |}]
;;

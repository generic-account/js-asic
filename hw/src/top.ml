(* The Tiny Tapeout top: the chip (chip_top.ml: one engine and pin_share)
   with its register bus driven by the SPI host port (host_spi.ml).

   Pins:
     ui[5]  SPI sclk     ui[6]  SPI mosi     ui[7]  SPI cs_n
     uo[7]  SPI miso (always driven: uo has no enable; 0 while cs_n is high)
     every other pin is pin_share's: ui[0..4], uo[0..6], uio[0..7]. pin_share
     sees ui[5..7] as 0, and its uo[7] is replaced by miso (bind nothing
     there).
   clear is ~rst_n through two flops; ena is ignored (TT gates the clock of
   an unselected design). The engine's debug ports go nowhere, so their
   logic is not built.

   The engine: the default (std) class, with the slots the co-simulation
   (cosim/rtl.ml) gives the uart board's transmitter: its one channel
   (tx_data: from host, 8 bits, depth 16: a flop FIFO), then each unused
   channel the smallest flop FIFO. *)
open! Base
open Hardcaml
open Signal

let name = "tt_um_generic_account_js_asic"

module I = struct
  type 'a t =
    { ui_in : 'a [@bits 8]
    ; uio_in : 'a [@bits 8]
    ; ena : 'a
    ; clk : 'a
    ; rst_n : 'a
    }
  [@@deriving hardcaml]
end

module O = struct
  type 'a t =
    { uo_out : 'a [@bits 8]
    ; uio_out : 'a [@bits 8]
    ; uio_oe : 'a [@bits 8]
    }
  [@@deriving hardcaml]
end

(* The host SPI pins (ui bits, uo bit). *)
let sclk_pin = 5
let mosi_pin = 6
let cs_n_pin = 7
let miso_pin = 7

let slots : Chan_port.slot list =
  let unused : Chan_port.slot = { dir = From_host; kind = Flop; width = 1; depth = 2 } in
  ({ dir = From_host; kind = Flop; width = 8; depth = 16 } : Chan_port.slot)
  :: List.init (Isa.default.channels - 1) ~f:(fun _ -> unused)
;;

let engines = [ { Chip_top.p = Isa.default; slots } ]
let layout = Chip_top.layout engines

let create (i : _ I.t) : _ O.t =
  let chip, _ = Chip_top.create engines in
  (* the chip's inputs, driven from here; its outputs, by name *)
  let drive name v =
    match List.find (Circuit.inputs chip) ~f:(fun s -> List.mem (names s) name ~equal:String.equal) with
    | Some s -> s <== v
    | None -> () (* an input the chip does not use *)
  in
  let out name =
    List.find_exn (Circuit.outputs chip) ~f:(fun s -> List.mem (names s) name ~equal:String.equal)
  in
  let spec = Reg_spec.create ~clock:i.clk () in
  let clear = reg spec (reg spec ~:(i.rst_n)) -- "clear_sync" in
  let rdata = wire 8 in
  let spi =
    Host_spi.create
      { Host_spi.I.clock = i.clk
      ; clear
      ; sclk = bit i.ui_in sclk_pin
      ; cs_n = bit i.ui_in cs_n_pin
      ; mosi = bit i.ui_in mosi_pin
      ; slave = { rdata }
      }
  in
  let mask = List.fold [ sclk_pin; mosi_pin; cs_n_pin ] ~init:0xff ~f:(fun m b -> m land lnot (1 lsl b)) in
  drive "clock" i.clk;
  drive "clear" clear;
  drive "bus_addr" spi.bus.addr;
  drive "bus_wdata" spi.bus.wdata;
  drive "bus_write" (spi.bus.write -- "spi_bus_write");
  drive "bus_read" (spi.bus.read -- "spi_bus_read");
  drive "ui_in" (i.ui_in &: of_int ~width:8 mask);
  drive "uio_in" i.uio_in;
  rdata <== out "bus_rdata";
  let uo = out "uo_out" in
  let uo_bits = List.mapi (bits_lsb uo) ~f:(fun k b -> if k = miso_pin then spi.miso else b) in
  { uo_out = concat_lsb uo_bits; uio_out = out "uio_out"; uio_oe = out "uio_oe" }
;;

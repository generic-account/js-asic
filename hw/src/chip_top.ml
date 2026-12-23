(* The chip: the placed engines (engine.ml, each of its class and with its
   channel slots) and pin_share (pin_share.ml) on one register bus, with
   the host's bus as a direct port (simulation; the SPI host port,
   host_spi.ml, drives the same bus on silicon).

   Host map: engine 0 from address 0, each next engine after the one before
   (its Engine size), then pin_share. Engine pins: pin_share's engine pins
   are [engine_pins] per engine (the most local pins of any engine); an
   engine with fewer leaves its last ones undriven.

   Ports: clock, clear; bus_addr (16), bus_wdata (8), bus_write, bus_read;
   ui_in, uio_in (8 each); out: bus_rdata (8), uo_out, uio_out, uio_oe; and
   per engine k debug ports "e<k>_<name>" (the current word, its pc, the
   sequencer's and the bit unit's state) for the co-simulation. *)
open! Base
open Hardcaml
open Signal

type engine =
  { p : Isa.params
  ; slots : Chan_port.slot list
  }

type layout =
  { bases : int list (* per engine *)
  ; sizes : int list
  ; pin_share_base : int
  ; engine_pins : int
  }

let layout engines =
  let sizes = List.map engines ~f:(fun e -> Chan_port.size e.p e.slots) in
  let bases, top = List.fold_map sizes ~init:0 ~f:(fun at n -> at + n, at) |> fun (top, b) -> b, top in
  let engine_pins = List.fold engines ~init:1 ~f:(fun m e -> Int.max m e.p.pins) in
  if top + Pin_share.size > 1 lsl 16 then raise_s [%message "Chip_top: host map past 16 bits" (top : int)];
  { bases; sizes; pin_share_base = top; engine_pins }
;;

let create engines =
  let lay = layout engines in
  let clock = input "clock" 1
  and clear = input "clear" 1 in
  let bus =
    { Reg_bus.Master.addr = input "bus_addr" 16
    ; wdata = input "bus_wdata" 8
    ; write = input "bus_write" 1
    ; read = input "bus_read" 1
    }
  in
  let ui_in = input "ui_in" 8
  and uio_in = input "uio_in" 8 in
  let n = List.length engines in
  let module Ps =
    Pin_share.Make (struct
      let engines = n
      let engine_pins = lay.engine_pins
      let base = lay.pin_share_base
    end)
  in
  let levels = List.init n ~f:(fun _ -> wire lay.engine_pins) in
  let outs =
    List.mapi engines ~f:(fun k e ->
      let module E =
        Engine.Make (struct
          let p = e.p
          let base = List.nth_exn lay.bases k
          let slots = e.slots
        end)
      in
      let o = E.create ~clock ~clear ~bus ~pin_level:(sel_bottom (List.nth_exn levels k) e.p.pins) in
      let dbg = List.map (E.debug_ports o.debug) ~f:(fun (nm, s) -> output (Printf.sprintf "e%d_%s" k nm) s) in
      o.rdata, uresize o.pin_value lay.engine_pins, uresize o.pin_enable lay.engine_pins, dbg)
  in
  let ps =
    Ps.create
      { Ps.I.clock
      ; clear
      ; engine_value = List.map outs ~f:(fun (_, v, _, _) -> v)
      ; engine_enable = List.map outs ~f:(fun (_, _, en, _) -> en)
      ; ui_in
      ; uio_in
      ; bus
      }
  in
  List.iter2_exn levels ps.engine_level ~f:( <== );
  let rdata = reduce ~f:( |: ) (ps.bus.rdata :: List.map outs ~f:(fun (r, _, _, _) -> r)) in
  let ports =
    [ output "bus_rdata" rdata
    ; output "uo_out" ps.uo_out
    ; output "uio_out" ps.uio_out
    ; output "uio_oe" ps.uio_oe
    ]
    @ List.concat_map outs ~f:(fun (_, _, _, d) -> d)
  in
  Circuit.create_exn ~name:"js_asic_chip" ports, lay
;;

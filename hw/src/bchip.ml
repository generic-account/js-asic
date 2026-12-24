(* The barrel chip (Tiny Tapeout top, same pins as top.ml): the barrel
   engine (barrel.ml), its program SRAM, the data SRAM with the channels'
   ring buffers (bchan.ml), one timed port per pin (tport_stub.ml, to be
   replaced by tport.ml), and the host SPI (host_spi.ml) on the reg bus.

   Memories (IHP macros on silicon, Sram.target = Silicon):
     prog_sram  RM_IHPSG13_1P_2048x32  2048 instructions, shared by all
                threads. Port A: the barrel's fetch, and the host's staged
                writes in cycles with no issue.
     data_sram  RM_IHPSG13_2P_1024x16  1024 words: the threads' pages,
                tables, the channels' rings and frame buffers (an ethernet
                frame of 1514 bytes is 757 words). Port A: the threads
                (LD/ST/PUSH/POP, one per cycle from X); port B: the host
                (raw words and the channel windows), so the host never waits
                for the threads and never delays them.

   Pins (TT):
     ui[5] SPI sclk, ui[6] mosi, ui[7] cs_n; uo[7] miso (as top.ml).
     ports 0..7    uio[0..7]   (in, out, oe)
     ports 8..14   uo[0..6]    (out; the port reads back its own output)
     ports 15..19  ui[0..4]    (in; the port's outputs go nowhere)
   Each port's aux_in is any of the 20 pins, chosen by the host (aux_sel).
   No pin_share: with a port per pin there is nothing left to share; the
   only routing idea kept from it is the per-port pin select for the
   second input.

   Host map (reg bus), besides barrel.ml's (0x0000-0x1FFF program,
   0x3000-0x30FF control) and bchan.ml's (0x3100-0x313F channel config):
     0x2000-0x27FF  data SRAM words, byte 2w low, 2w+1 high (a write of
                    the low byte is staged, the high byte writes the word)
     0x3200 + p     port p's aux_in pin select (0..19)
     0x4000 + 0x100 ch + j   channel ch's data window: even j = low byte of
                    the head word, odd j = high byte; a read of an odd byte
                    pops; a write of an even byte stages, of an odd byte
                    pushes {byte, staged}. So a 2n-byte burst (auto
                    increment) moves n words. Reads of an empty channel give
                    the stale head and do not pop; pushes into a full one are
                    dropped: the host checks count (bchan +4) first.

   Reset: rst_n through a two-flop synchroniser (asynchronous assert,
   synchronous release), whose output is the reset of every flop and latch
   (host_spi's too, through its [?reset]). *)
open! Base
open Hardcaml
open Signal

let name = Top.name

module I = Top.I
module O = Top.O

let ports = Barrel.ports
let prog_words = 1 lsl Barrel.prog_abits
let data_words = 1024
let prog_macro = Printf.sprintf "RM_IHPSG13_1P_%dx32_c2_bm_bist" prog_words
let data_macro = "RM_IHPSG13_2P_1024x16_c2_bm_bist"
let aux_base = 0x3200
let data_base = 0x2000
let win_base = 0x4000

(* [ports_blackbox]: each port an instance of a module [tport] (same
   ports as Tport_stub) instead of the stub's logic: for area numbers
   without the ports, and the way to join tport.ml as its own module. *)
let ports_blackbox = ref false

let port (inp : _ Tport_stub.I.t) =
  if !ports_blackbox
  then (
    let m =
      Instantiation.create
        ()
        ~name:"tport"
        ~inputs:(Tport_stub.I.to_list (Tport_stub.I.zip Tport_stub.I.port_names inp))
        ~outputs:(Tport_stub.O.to_list Tport_stub.O.port_names_and_widths)
    in
    Tport_stub.O.map Tport_stub.O.port_names ~f:(Map.find_exn m))
  else Tport_stub.create inp
;;

let silicon () =
  match !Sram.target with
  | Sram.Silicon -> true
  | Simulation -> false
;;

let bist_ties p ~aw ~w =
  [ p ^ "_DLY", vdd
  ; p ^ "_BIST_CLK", gnd
  ; p ^ "_BIST_EN", gnd
  ; p ^ "_BIST_MEN", gnd
  ; p ^ "_BIST_WEN", gnd
  ; p ^ "_BIST_REN", gnd
  ; p ^ "_BIST_ADDR", zero aw
  ; p ^ "_BIST_DIN", zero w
  ; p ^ "_BIST_BM", zero w
  ]
;;

type port =
  { addr : Signal.t
  ; ren : Signal.t
  ; wen : Signal.t
  ; din : Signal.t
  }

let pins p (x : port) ~clock =
  [ p ^ "_CLK", clock
  ; p ^ "_MEN", vdd
  ; p ^ "_WEN", x.wen
  ; p ^ "_REN", x.ren
  ; p ^ "_ADDR", x.addr
  ; p ^ "_DIN", x.din
  ; p ^ "_BM", ones (width x.din)
  ]
;;

let rd_port ~clock (x : port) = { Read_port.read_clock = clock; read_address = x.addr; read_enable = x.ren }
let wr_port ~clock (x : port) =
  { Write_port.write_clock = clock; write_address = x.addr; write_data = x.din; write_enable = x.wen }
;;

(* 1P program memory: registered read, holds when not read *)
let prog_mem ~clock (a : port) =
  if silicon ()
  then
    Instantiation.create
      ()
      ~name:prog_macro
      ~instance:"prog_sram"
      ~inputs:(pins "A" a ~clock @ bist_ties "A" ~aw:(width a.addr) ~w:32)
      ~outputs:[ "A_DOUT", 32 ]
    |> fun m -> Map.find_exn m "A_DOUT"
  else
    (Ram.create
       ~collision_mode:Read_before_write
       ~size:prog_words
       ~write_ports:[| wr_port ~clock a |]
       ~read_ports:[| rd_port ~clock a |]
       ()).(0)
;;

(* 2P data memory *)
let data_mem ~clock (a : port) (b : port) =
  if silicon ()
  then (
    let m =
      Instantiation.create
        ()
        ~name:data_macro
        ~instance:"data_sram"
        ~inputs:
          (pins "A" a ~clock @ pins "B" b ~clock @ bist_ties "A" ~aw:10 ~w:16 @ bist_ties "B" ~aw:10 ~w:16)
        ~outputs:[ "A_DOUT", 16; "B_DOUT", 16 ]
    in
    Map.find_exn m "A_DOUT", Map.find_exn m "B_DOUT")
  else (
    let q =
      Ram.create
        ~collision_mode:Read_before_write
        ~size:data_words
        ~write_ports:[| wr_port ~clock a; wr_port ~clock b |]
        ~read_ports:[| rd_port ~clock a; rd_port ~clock b |]
        ()
    in
    q.(0), q.(1))
;;

let create (i : _ I.t) : _ O.t =
  let clock = i.clk in
  (* reset synchroniser *)
  let nrst = ~:(i.rst_n) in
  let rspec = Reg_spec.create ~clock ~reset:nrst () in
  let reset = ~:(reg rspec (reg rspec vdd)) -- "reset" in
  let spec = Reg_spec.create ~clock ~reset () in
  let r ?enable d = reg spec ?enable d in
  (* host *)
  let rdata = wire 8 in
  let spi =
    Host_spi.create
      ~reset
      { Host_spi.I.clock
      ; clear = gnd
      ; sclk = bit i.ui_in Top.sclk_pin
      ; cs_n = bit i.ui_in Top.cs_n_pin
      ; mosi = bit i.ui_in Top.mosi_pin
      ; slave = { rdata }
      }
  in
  let bus = spi.bus in
  (* pins seen by the ports *)
  let pin_out = List.init ports ~f:(fun _ -> wire 1)
  and pin_oe = List.init ports ~f:(fun _ -> wire 1) in
  let pin_val =
    List.init ports ~f:(fun k ->
      if k < 8
      then bit i.uio_in k
      else if k < 15
      then List.nth_exn pin_out k
      else bit i.ui_in (k - 15))
  in
  let aux_sel =
    List.init ports ~f:(fun p -> r ~enable:(bus.write &: (bus.addr ==:. aux_base + p)) (sel_bottom bus.wdata 5))
  in
  (* channels and the data SRAM's host port *)
  let in_ lo hi = (bus.addr >=:. lo) &: (bus.addr <:. hi) in
  let data_r = in_ data_base (data_base + (2 * data_words)) in
  let win_r = in_ win_base (win_base + (0x100 * Bchan.channels)) in
  let odd = lsb bus.addr in
  let stage_lo = r ~enable:(bus.write &: ~:odd &: (data_r |: win_r)) bus.wdata in
  let h_ch = select bus.addr 10 8 in
  let h_push = bus.write &: odd &: win_r
  and h_pop = bus.read &: odd &: win_r in
  let b_wire = Barrel.I.map Barrel.I.port_widths ~f:wire in
  let bo = Barrel.create { b_wire with clock; reset; bus } in
  let ch =
    Bchan.create
      { clock
      ; reset
      ; bus
      ; t_push = bo.ch_push
      ; t_pop = bo.ch_pop
      ; t_ch = bo.ch_sel
      ; h_push
      ; h_pop
      ; h_ch
      }
  in
  let b_port =
    let wen = (bus.write &: odd &: data_r) |: (h_push &: ch.h_ok) in
    { addr = mux2 data_r (select bus.addr 10 1) ch.h_addr
    ; wen
    ; ren = ~:wen
    ; din = bus.wdata @: stage_lo
    }
  in
  let a_dout, b_dout =
    data_mem ~clock { addr = bo.mem_addr; ren = bo.mem_ren; wen = bo.mem_wen; din = bo.mem_din } b_port
  in
  let instr =
    prog_mem ~clock { addr = bo.prog_addr; ren = bo.prog_ren; wen = bo.prog_wen; din = bo.prog_din }
  in
  (* ports *)
  let po =
    List.init ports ~f:(fun p ->
      port
        { clock
        ; reset
        ; tbase = bo.tbase
        ; cmd_valid = bit bo.p_cmd_valid p
        ; cmd_op = bo.p_cmd_op
        ; cmd_data = bo.p_cmd_data
        ; cmd_n = bo.p_cmd_n
        ; cmd_flags = bo.p_cmd_flags
        ; cmd_aux = bo.p_cmd_aux
        ; cmd_t = bo.p_cmd_t
        ; rx_take = bit bo.p_rx_take p
        ; pin_in = List.nth_exn pin_val p
        ; aux_in = Barrel.pmux (List.nth_exn aux_sel p) pin_val ~default:gnd
        })
  in
  List.iteri po ~f:(fun p (o : _ Tport_stub.O.t) ->
    List.nth_exn pin_out p <== o.pin_out;
    List.nth_exn pin_oe p <== o.pin_oe);
  let vec f = concat_lsb (List.map po ~f) in
  let words f = concat_lsb (List.map po ~f) in
  let bi : _ Barrel.I.t =
    { clock
    ; reset
    ; bus
    ; instr
    ; mem_dout = a_dout
    ; p_tx_ready = vec (fun o -> o.tx_ready)
    ; p_rx_valid = vec (fun o -> o.rx_valid)
    ; p_rx_flag = vec (fun o -> o.rx_flag)
    ; p_event = vec (fun o -> o.events)
    ; p_watch = vec (fun o -> o.watch)
    ; p_rx_data = words (fun o -> o.rx_data)
    ; p_status = words (fun o -> o.status)
    ; ch_has_data = ch.has_data
    ; ch_has_room = ch.has_room
    ; ch_t_ok = ch.t_ok
    ; ch_t_addr = ch.t_addr
    }
  in
  Barrel.I.iter2 b_wire bi ~f:(fun w s -> if not (phys_equal w s) then w <== s);
  (* host read back *)
  let sram_d = r (data_r |: win_r) in
  let odd_d = r odd in
  let aux_rd =
    r
      (mux2
         (in_ aux_base (aux_base + ports))
         (uresize (Barrel.pmux (sel_bottom bus.addr 5) aux_sel ~default:(zero 5)) 8)
         (zero 8))
  in
  let sram_rd = mux2 sram_d (mux2 odd_d (select b_dout 15 8) (select b_dout 7 0)) (zero 8) in
  rdata <== (bo.rdata |: ch.rdata |: aux_rd |: sram_rd);
  (* pins *)
  let uo =
    concat_lsb (List.init 8 ~f:(fun k -> if k < 7 then List.nth_exn pin_out (8 + k) else spi.miso))
  in
  { uo_out = uo
  ; uio_out = concat_lsb (List.sub pin_out ~pos:0 ~len:8)
  ; uio_oe = concat_lsb (List.sub pin_oe ~pos:0 ~len:8)
  }
;;

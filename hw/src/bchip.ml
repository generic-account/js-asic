(* The barrel chip (the Tiny Tapeout top, [name]): the barrel
   engine (barrel.ml), its program SRAM, the data SRAM with the channels'
   ring buffers (bchan.ml), one timed port per pin (tport.ml), and the
   host SPI (host_spi.ml) on the reg bus.

   Memories (IHP macros on silicon, Sram.target = Silicon):
     prog_sram  RM_IHPSG13_1P_1024x32  1024 instructions (Barrel.prog_abits), shared by all
                threads. Port A: the barrel's fetch, and the host's staged
                writes in cycles with no issue.
     data_sram  RM_IHPSG13_2P_1024x16  1024 words: the threads' pages,
                tables, the channels' rings and frame buffers (an ethernet
                frame of 1514 bytes is 757 words). Port A: the threads
                (LD/ST/PUSH/POP, one per cycle from X); port B: the host
                (raw words and the channel windows), so the host never waits
                for the threads and never delays them.

   Pins (TT):
     ui[5] SPI sclk, ui[6] mosi, ui[7] cs_n; uo[7] miso (always driven:
     uo has no enable; [sclk_pin] .. [miso_pin] below).
     ports 0..7    uio[0..7]   (in, out, oe; port 0 the qspi leader,
                               driving uio[1..3] while its lanes drive)
     ports 8..14   uo[0..6]    (out; the port reads back its own output)
     ports 15..19  ui[0..4]    (in; input-only ports)
   Every pad is synchronised once (2 flops, pin_s); each port gets its own
   pin_s and the 4 chip-wide nets: net k is L, the LUT output, of
   condition entry k (k < 4; cond.ml's lut: no register, so a net that is
   a plain copy of a pin is that pin's pin_s, as the nets were before the
   condition unit). No pin_share: with a port per pin there is nothing left to
   share. Classes and features: [cls] below.

   The condition unit (cond.ml, the spec of record): 8 entries over pin_s
   (sources 0..19), the soft flags and each other (entries 0-3 with a
   12-bit counter, a 16-bit stamp of tbase and the N-cycle filter; 4-7
   plain; no pad outputs). Its command bus comes from the barrel's W stage
   (pseudo-ports 24-31, Bisa section 1) or from the host (below); a host
   command waits in a 1-deep register for a cycle with no barrel port or
   cond command (so wd_q, the silicon latches' data one cycle late, is
   the bus's: a port is never written in a host cycle). Its levels and
   fired bits are barrel event sources, its rdata the CIN result.

   Host map (reg bus), besides barrel.ml's (0x0000-0x1FFF program,
   0x3000-0x30FF control) and bchan.ml's (0x3100-0x313F channel config):
     0x2000-0x27FF  data SRAM words, byte 2w low, 2w+1 high (a write of
                    the low byte is staged, the high byte writes the word)
     0x3280 + 8k + 2f   cond command CFG entry k field f (cond.ml section
                    3; f < 4), wd low byte (staged); + 1: the high byte,
                    which commits the command
     0x32C0 / 0x32C2 / 0x32C4  CLR / SFLG / PAD, wd the same way (low,
                    high: commits). Read 0x3280: bit 0 a host command
                    pending. (0x3200-0x320F, the old nets, are free.)
     0x3400 + k     read: entry k's {fired 1, level 0}, k < 8
     0x3408/9/A     read: the level / fired / soft flag vectors
     0x3410 + 2k    read: entry k's stamp, low byte then high (+1)
     0x3420 + 2k    read: entry k's counter, low then high (the barrel's
                    CIN has the read mux first: a host read in that cycle
                    holds the byte it had)
     0x3210 + k     clock net k's source: the port (0..19) whose ck_o /
                    ck_oe (clock out, or the code table's aux) drive it, k < 4
     0x3220 + p     pin p's driver, p < 15 (uio[0..7] = 0..7, uo[0..6] =
                    8..14; ui pins can't be driven): 0 its own port, 4 + k
                    clock net k (out and oe; a uo pin takes the level only,
                    TT uo has no enable), 1 + j (j < 2) a shared clock:
                    clock nets 2j and 2j + 1 merged, 3 all four: the one
                    away from the idle level they last all agreed on
                    (data ports clocking one pin in turn: jtag's tap and
                    scan, qspi's spi tx, spi rx and quad; their words must
                    not overlap; a group's unused nets repeat a used one).
                    Reset: 0 (own port). A uo port reads back what its pad
                    drives, so also the clock.
     0x32E0 + k     read-only, the chip ID (Bhost.chip_id, k < 5): the
                    package's number (Chip_pkg.Pkg.id), then the Bhost,
                    Bisa, Tport and Cond versions. Constants; the host
                    checks them against the image before it loads
     0x4000 + 0x100 ch + j   channel ch's data window: even j = low byte of
                    the head word, odd j = high byte; a read of an odd byte
                    pops; a write of an even byte stages, of an odd byte
                    pushes {byte, staged}. So a 2n-byte burst (auto
                    increment) moves n words. Reads of an empty channel give
                    the stale head and do not pop; pushes into a full one are
                    dropped: the host checks count (bchan +4) first.

   Chip packages (hw/pkg/pkg.ml, CHIP_PKG; the above is the study package
   default, the chip before packages; the chip is package C):
   the barrel's threads, ports and ~on entries, the ports' classes and
   features ([params]: the class's set, then the package's tokens), the
   cond unit's stamps and filters, and two structures:
   - Pin mux (mux packages): [ports] ports for the 20 pins. Port p reads
     the pin of its input select (host 0x3240 + p, 5 bits: pin numbers as
     the default chip's ports; reset 0) for its pin_s, RDP and pin event
     sources, and its AT hold level (the pin's level and drive). Drivable
     pin q (q < 15) is driven by the port of its output select (0x3260 +
     q, 1 + port; 0, the reset: none, released and low), then the pin
     driver above (clock nets) and, on uio 1..3, the lead's lanes (port 0;
     its lanes are uio 1..3 wherever its own pin is). Read back at the
     same addresses. The image (Bhost "pinmux") writes both; the cond
     unit, the clock nets' pins and the pin drivers stay per pin.
   - 1P data SRAM (One_port packages): one RM_IHPSG13_1P_1024x16, its port
     arbitrated by data1p.ml: the threads' requests always go (cycle for
     cycle as the 2P chip); the host's word writes and its read buffer
     take the free cycles (the image keeps a slot entry empty, so one comes
     every 8 cycles; with token yield a blocked request is a free cycle
     too and the image shows one in every 8 instead, bchan's push conflict
     goes: Bchan [no_push_conflict]); a host channel push reaches bchan in
     the cycle its word is written; the host waits Bhost.host_gap cycles
     after each byte.
   - Host byte snapshot (token hsnap, rev-chip #5): host_spi.ml's [snap],
     fed the high byte of a channel's count, a cond stamp / counter or a
     data SRAM / window word at its even address: a 16-bit read in one
     frame is untorn (Bhost section 2).

   Reset: rst_n through a two-flop synchroniser (asynchronous assert,
   synchronous release), whose output is the reset of every flop and latch
   (host_spi's too, through its [?reset]). *)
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

let pkg = Chip_pkg.Pkg.current

module Sem = Bisa_sem.Make (Signal)
let ports = Barrel.ports
let npins = Chip_pkg.Pkg.pins (* the port pins; = ports without the mux *)
let mux_mode = pkg.mux
let one_port = Poly.(pkg.data_sram = Chip_pkg.Pkg.One_port)
(* chip tokens (hw/pkg/pkg.ml [hw]): yield (F3, 1P only), hsnap (R5) *)
let yield_ = one_port && Chip_pkg.Pkg.has pkg "yield"
let hsnap = Chip_pkg.Pkg.has pkg "hsnap"
let prog_words = 1 lsl Barrel.prog_abits
let data_words = 1024
let prog_macro = Printf.sprintf "RM_IHPSG13_1P_%dx32_c2_bm_bist" prog_words
let data_macro = if one_port then "RM_IHPSG13_1P_1024x16_c2_bm_bist" else "RM_IHPSG13_2P_1024x16_c2_bm_bist"
let data_base = Hostmap.data_base
let win_base = Hostmap.win_base

let cond_base = Hostmap.cond_base
let cond_end = Hostmap.cond_end
let cond_rd_base = Hostmap.cond_rd_base
let cond_rd_end = Hostmap.cond_rd_end
let nets = 4
let ck_src_base = Hostmap.ck_src_base
let ck_nets = 4
let pin_drv_base = Hostmap.pin_drv_base
let drive_pins = 15 (* uio[0..7], uo[0..6]: ports 0..14 *)

(* the pin mux's host registers (mux packages): port p's input pin
   (5 bits, p < ports), and drivable pin q's port (q < 15; 0 none, 1 + k
   port k) *)
let mux_in_base = Hostmap.mux_in_base
let mux_out_base = Hostmap.mux_out_base

(* the read-only chip ID (Bhost 9) *)
let id_base = Hostmap.id_base
let chip_id = Bhost.chip_id
let port_bits = Chip_pkg.Pkg.port_bits pkg

let silicon () =
  match !Sram.target with
  | Sram.Silicon -> true
  | Simulation -> false
;;

(* Port classes (tport.ml §5), d = 16, w = 12, 4 nets each; every class
   has rnet, every driving class co:
     ui    ports 15..19 (ui[0..4]): input only (no drive, od, mon, lanes, co),
           with the pattern hunt (hs: ethernet's SFD hunt on ui 0 needs it)
     uo    ports 8..14  (uo[0..6]): no od, no stamp; the pad is always
           driven (TT uo has no enable), with pin_o
     uio   ports 1..7   (uio[1..7]): everything but lanes, with the
           line-code table and the pattern hunt (hs)
     lead  port 0       (uio[0]): the same, with lanes (io1..3 =
           uio[1..3], the qspi group)
   The line features (tport.ml section 9: stuff, nrzi, lend, pair) are
   package tokens (Chip_pkg's feat: "+stuff" etc.; the mux packages give
   them to port 1, the uio class). Not built: psel. *)
type cls = Chip_pkg.Pkg.cls =
  | Ui
  | Uo
  | Uio
  | Lead

(* the package's class of port p (default: the pin plan above) *)
let cls_of p = List.nth_exn pkg.classes p

let cls_name = function
  | Ui -> "ui"
  | Uo -> "uo"
  | Uio -> "uio"
  | Lead -> "lead"
;;

(* The pin plan of the TT top, pad by pad (info.yaml's pinout keys): what
   gen.ml --info writes into info.yaml (make gen). *)
let pinout () =
  let port p =
    if mux_mode then Printf.sprintf "pin %d (%s; any port, pin mux)" p (if p < 8 then "in/out" else if p < 15 then "out" else "in")
    else Printf.sprintf "port %d (%s)" p (match cls_of p with Ui -> "in" | Uo -> "out" | Uio -> "in/out" | Lead -> "in/out, qspi lead") in
  List.init 8 ~f:(fun k ->
    Printf.sprintf "ui[%d]" k, if k = sclk_pin then "SPI SCLK" else if k = mosi_pin then "SPI MOSI" else if k = cs_n_pin then "SPI CS_N" else port (15 + k))
  @ List.init 8 ~f:(fun k -> Printf.sprintf "uo[%d]" k, if k = miso_pin then "SPI MISO" else port (8 + k))
  @ List.init 8 ~f:(fun k -> Printf.sprintf "uio[%d]" k, port k)
;;

let params ?(silicon = false) c =
  let all = Tport.all in
  let feat =
    match c with
    | Ui -> { all with drive = false; od = false; mon = false; lanes = false; co = false; hs = true }
    | Uo -> { all with od = false; stamp = false; lanes = false }
    | Uio -> { all with lanes = false; code = true; hs = true }
    | Lead -> { all with lanes = true; code = true; hs = true }
  in
  (* the package's feature tokens for this class (Chip_pkg: +f / -f) *)
  let toks = Option.value ~default:[] (List.Assoc.find pkg.feat c ~equal:Poly.( = )) in
  let feat =
    List.fold toks ~init:feat ~f:(fun f t ->
      let on = Char.( = ) t.[0] '+' in
      match String.drop_prefix t 1 with
      | "drive" -> { f with drive = on } | "od" -> { f with od = on } | "manch" -> { f with manch = on }
      | "ck" -> { f with ck = on } | "mon" -> { f with mon = on } | "rsy" -> { f with rsy = on }
      | "es" -> { f with es = on } | "stamp" -> { f with stamp = on } | "lanes" -> { f with lanes = on }
      | "co" -> { f with co = on } | "rnet" -> { f with rnet = on } | "code" -> { f with code = on }
      | "hs" -> { f with hs = on }
      (* ---- F2 line ---- *)
      | "stuff" -> { f with stuff = on } | "nrzi" -> { f with nrzi = on } | "lend" -> { f with lend = on }
      | "pair" -> { f with pair = on }
      (* ---- end F2 ---- *)
      | "odr" -> { f with odr = on } (* R6' *)
      | "ahead" -> { f with ahead = on } (* F8 + F9 *)
      | x -> invalid_arg ("Bchip.params: feature " ^ x))
  in
  { Tport.default with feat; nets; silicon }
;;

(* the features of port p *)
let port_feat p = (params (cls_of p)).feat

(* what the compiler may use on pin q (its code names pins: Bisa's port
   numbers): without the mux the pin's port's features; with it any
   port's (the image builder then gives the pin a port that has what its
   configuration uses, Barrel_image's pin allocation, or refuses) *)
let pin_feat q =
  if not mux_mode
  then port_feat q
  else (
    let fs = List.init ports ~f:port_feat in
    let any f = List.exists fs ~f in
    { Tport.drive = any (fun f -> f.drive)
    ; od = any (fun f -> f.od)
    ; manch = any (fun f -> f.manch)
    ; ck = any (fun f -> f.ck)
    ; mon = any (fun f -> f.mon)
    ; rsy = any (fun f -> f.rsy)
    ; es = any (fun f -> f.es)
    ; stamp = any (fun f -> f.stamp)
    ; lanes = q = 0 && (port_feat 0).lanes
    ; co = any (fun f -> f.co)
    ; rnet = any (fun f -> f.rnet)
    ; code = any (fun f -> f.code)
    ; stuff = any (fun f -> f.stuff)
    ; psel = any (fun f -> f.psel)
    ; hs = any (fun f -> f.hs)
    ; code_rx = any (fun f -> f.code_rx)
    ; hs1 = any (fun f -> f.hs1)
    ; nrzi = any (fun f -> f.nrzi)
    ; lend = any (fun f -> f.lend)
    ; pair = any (fun f -> f.pair)
    ; ahead = any (fun f -> f.ahead)
    ; odr = any (fun f -> f.odr)
    ; tick = List.fold fs ~init:0 ~f:(fun m f -> max m f.tick)
    })
;;

(* the condition unit (docs/studies/cond-unit.md's recommended size; the
   package's stamps and filters) *)
let cond_params () =
  if Chip_pkg.Pkg.is_default then { Cond.chip with silicon = silicon () }
  else
    { Cond.chip with
      silicon = silicon ()
    ; stamp_entries = pkg.cond_stamps
    ; filt_entries = pkg.cond_filters
    ; cascade = Chip_pkg.Pkg.has pkg "cascade"
    ; netf = Chip_pkg.Pkg.has pkg "netf"
    ; ext = (if Bchan.thresh then Bisa.thr_channels else 0)
    }

(* the port interface (the same for every class: absent features are
   constants inside) *)
module Tp = Tport.Make (struct
    let p = params Uio
  end)

(* [ports_blackbox]: each port an instance of a module tport_<class> (the
   ports of Tp.I / Tp.O, clock and reset included) instead of its logic:
   for area numbers without the ports. *)
let ports_blackbox = ref false

let port c (inp : _ Tp.I.t) : _ Tp.O.t =
  if !ports_blackbox
  then (
    let m =
      Instantiation.create
        ()
        ~name:("tport_" ^ cls_name c)
        ~inputs:(Tp.I.to_list (Tp.I.zip Tp.I.port_names inp))
        ~outputs:(Tp.O.to_list Tp.O.port_names_and_widths)
    in
    Tp.O.map Tp.O.port_names ~f:(Map.find_exn m))
  else (
    let module T =
      Tport.Make (struct
        let p = params ~silicon:(silicon ()) c
      end)
    in
    (* same field names and widths: convert by name *)
    let find l n = List.Assoc.find_exn l n ~equal:String.equal in
    let ins = Tp.I.to_list (Tp.I.zip Tp.I.port_names inp) in
    let o = T.create (T.I.map T.I.port_names ~f:(find ins)) in
    let outs = T.O.to_list (T.O.zip T.O.port_names o) in
    Tp.O.map Tp.O.port_names ~f:(find outs))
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

let pins ?bm p (x : port) ~clock =
  [ p ^ "_CLK", clock
  ; p ^ "_MEN", vdd
  ; p ^ "_WEN", x.wen
  ; p ^ "_REN", x.ren
  ; p ^ "_ADDR", x.addr
  ; p ^ "_DIN", x.din
  ; p ^ "_BM", (match bm with Some m -> m | None -> ones (width x.din))
  ]
;;

let rd_port ~clock (x : port) = { Read_port.read_clock = clock; read_address = x.addr; read_enable = x.ren }
let wr_port ~clock (x : port) =
  { Write_port.write_clock = clock; write_address = x.addr; write_data = x.din; write_enable = x.wen }
;;

(* Formal hooks (verif/e2e_hw, the chip-level miter); unset in every
   build, so the netlist is unchanged. [mem_models]: the program and data
   memories replaced by the given models (the program port; the data
   ports A, B) in place of the macros or Ram models. [probes]: set by
   [create] to internal signals the miter observes (read only). *)
type mem_models =
  { prog : clock:Signal.t -> port -> Signal.t
  ; data : clock:Signal.t -> port -> port -> Signal.t * Signal.t
  }

let mem_models : mem_models option ref = ref None

(* [port_models p]: Some [mk] replaces port p's logic by outputs
   [mk name width] (the formal miter's cut of the ports a scenario does
   not use: free outputs) *)
let port_models : (int -> (string -> int -> Signal.t) option) option ref = ref None
let probes : (string * Signal.t) list ref = ref []

(* 1P program memory: registered read, holds when not read *)
let prog_mem ~clock (a : port) =
  match !mem_models with
  | Some m -> m.prog ~clock a
  | None ->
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

(* 1P data memory (the 1P packages): registered read, holds when not read;
   [bm] the write's bit mask (the bytes token: the macro's BM pins; the
   model, two byte-wide RAMs) *)
let data_mem_1p ?bm ~clock (a : port) =
  if silicon ()
  then
    Instantiation.create
      ()
      ~name:data_macro
      ~instance:"data_sram"
      ~inputs:(pins ?bm "A" a ~clock @ bist_ties "A" ~aw:10 ~w:16)
      ~outputs:[ "A_DOUT", 16 ]
    |> fun m -> Map.find_exn m "A_DOUT"
  else if Option.is_some bm
  then (
    let m = Option.value_exn bm in
    let half k =
      let lane = { a with wen = a.wen &: bit m (8 * k); din = select a.din ((8 * k) + 7) (8 * k) } in
      (Ram.create
         ~collision_mode:Read_before_write
         ~size:data_words
         ~write_ports:[| wr_port ~clock lane |]
         ~read_ports:[| rd_port ~clock lane |]
         ()).(0)
    in
    let lo = half 0 in
    let hi = half 1 in
    hi @: lo)
  else
    (Ram.create
       ~collision_mode:Read_before_write
       ~size:data_words
       ~write_ports:[| wr_port ~clock a |]
       ~read_ports:[| rd_port ~clock a |]
       ()).(0)
;;

(* 2P data memory *)
let data_mem ~clock (a : port) (b : port) =
  match !mem_models with
  | Some m -> m.data ~clock a b
  | None ->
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
  (* hsnap: the high byte of the 16-bit value at the read address, aligned
     with rdata (host read back, below) *)
  let snap_hi = wire 8
  and snap_v = wire 1 in
  let spi =
    Host_spi.create
      ~reset
      ?snap:(if hsnap then Some { With_valid.valid = snap_v; value = snap_hi } else None)
      { Host_spi.I.clock
      ; clear = gnd
      ; sclk = bit i.ui_in sclk_pin
      ; cs_n = bit i.ui_in cs_n_pin
      ; mosi = bit i.ui_in mosi_pin
      ; slave = { rdata }
      }
  in
  let bus = spi.bus in
  (* pins seen by the ports: every pad synchronised once (2 flops); a uo
     port sees its own output *)
  let pin_out = List.init npins ~f:(fun _ -> wire 1)
  and pin_oe = List.init npins ~f:(fun _ -> wire 1) in
  let pad =
    List.init npins ~f:(fun k ->
      if k < 8
      then bit i.uio_in k
      else if k < 15
      then List.nth_exn pin_out k
      else bit i.ui_in (k - 15))
  in
  let pin_s = List.mapi pad ~f:(fun k x -> r (r x) -- Printf.sprintf "pin_s%d" k) in
  (* channels and the data SRAM's host port *)
  let in_ lo hi = (bus.addr >=:. lo) &: (bus.addr <:. hi) in
  let data_r = in_ data_base (data_base + (2 * data_words)) in
  let win_r = in_ win_base (win_base + (Hostmap.win_stride * Bchan.channels)) in
  let odd = lsb bus.addr in
  let stage_lo = r ~enable:(bus.write &: ~:odd &: (data_r |: win_r)) bus.wdata in
  let bus_ch = select bus.addr 10 8 in
  let bus_push = bus.write &: odd &: win_r
  and h_pop = bus.read &: odd &: win_r in
  let b_wire = Barrel.I.map Barrel.I.port_widths ~f:wire in
  let bo = Barrel.create { b_wire with clock; reset; bus } in
  (* 1P packages: the data SRAM's arbiter (data1p.ml); its push goes to
     the channels in the cycle it writes the ring word *)
  let module D1 = Data1p.Make (struct let aw = 10 let dw = 16 let bm = Bchan.bytes end) in
  let d1_in = if one_port then Some (D1.I.map D1.I.port_widths ~f:wire) else None in
  let d1 = Option.map d1_in ~f:D1.create in
  (* names for the chip-level checks of the 1P contract (hw/test_pkg:
     no host write replaces a pending one; the host's SRAM read is a hit
     when its SPI bit 7 is sampled) *)
  Option.iter (Option.both d1 d1_in) ~f:(fun ((d : _ D1.O.t), (di : _ D1.I.t)) ->
    List.iter
      [ d.hit, "d1_hit"; d.pend, "d1_pend"; d.service, "d1_service"; di.h_wr, "d1_h_wr" ]
      ~f:(fun (x, n) -> ignore (x -- n : Signal.t)));
  let hw_ch = if one_port then Some (r ~enable:bus_push bus_ch) else None in
  let h_push, h_ch =
    match d1, hw_ch with
    | Some d, Some c when yield_ ->
      (* yield: push is late (data1p's service follows the thread's t_ok),
         so the channel select takes the pending write's, which push
         implies (no host pop in its cycle) *)
      d.push, mux2 (d.pend &: d.wp &: ~:h_pop) c bus_ch
    | Some d, Some c -> d.push, mux2 d.push c bus_ch
    | _ -> bus_push, bus_ch
  in
  let ch, chm =
    Bchan.create_with_monitor
      ~no_push_conflict:yield_
      { clock
      ; reset
      ; bus
      ; t_push = bo.ch_push
      ; t_pop = bo.ch_pop
      ; t_ch = bo.ch_sel
      ; t_cur = bo.ch_cur
      ; h_push
      ; h_pop
      ; h_ch
      }
  in
  let a_dout, host_word =
    match d1 with
    | None ->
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
      a_dout, `Registered b_dout
    | Some d ->
      let x = { addr = d.addr; ren = d.ren; wen = d.wen; din = d.din } in
      let dout = data_mem_1p ?bm:(if Bchan.bytes then Some d.bm else None) ~clock x in
      let w = bus.write &: odd &: (data_r |: win_r) in
      (* bytes: a thread push's byte in its lane; a host window push of a
         bytes channel, its staged (even) byte *)
      let t_din, t_bm =
        if Bchan.bytes
        then (
          let by = bo.ch_push &: ch.t_bytes in
          Sem.ring_push ~bytes:by bo.mem_din, Sem.ring_mask ~bytes:by ~lane:ch.t_lane)
        else bo.mem_din, ones 16
      in
      let h_wdata =
        if Bchan.bytes
        then Sem.ring_host_push ~bytes:(win_r &: mux bus_ch (bits_lsb ch.bytes_v)) ~staged:stage_lo ~byte:bus.wdata
        else bus.wdata @: stage_lo
      in
      let ch_bm =
        if Bchan.bytes then Sem.ring_mask ~bytes:(mux h_ch (bits_lsb ch.bytes_v)) ~lane:ch.h_lane else ones 16
      in
      D1.I.iter2 (Option.value_exn d1_in)
        { D1.I.clock
        ; reset
        ; t_req = bo.mem_req
        ; t_addr = bo.mem_addr
        ; t_ren = bo.mem_ren
        ; t_wen = bo.mem_wen
        ; t_din
        ; t_bm
        ; h_wr = w
        ; h_push = win_r
        ; h_waddr = select bus.addr 10 1
        ; h_wdata
        ; h_pop
        ; want = data_r |: win_r
        ; ra = mux2 data_r (select bus.addr 10 1) ch.h_addr
        ; ch_addr = ch.h_addr
        ; ch_ok = ch.h_ok
        ; ch_bm
        ; dout
        }
        ~f:( <== );
      dout, `Buffered d.q
  in
  let instr =
    prog_mem ~clock { addr = bo.prog_addr; ren = bo.prog_ren; wen = bo.prog_wen; din = bo.prog_din }
  in
  (* ports: the barrel's bus in W, and its copy one cycle late (wd_q, f_q:
     the silicon latches' data) *)
  let p_f = uresize bo.p_f (Tp.I.port_widths.f) in
  (* the cond unit: the barrel's command (W) or the host's, which waits
     for a cycle with neither a barrel cond command nor a port command *)
  let c_cmd = in_ cond_base cond_end in
  let h_lo = r ~enable:(bus.write &: c_cmd &: ~:odd) bus.wdata in
  let h_set = bus.write &: c_cmd &: odd in
  let barrel_cmd = bo.c_wr |: (bo.p_wr <>:. 0) in
  let h_pend = wire 1 in
  let h_go = h_pend &: ~:barrel_cmd in
  h_pend <== r (h_set |: (h_pend &: ~:h_go));
  (* op 7:6, entry 5:3, field 2:0 *)
  let h_j =
    let a = bus.addr in
    let op = mux2 (bit a 6) (select a 2 1 +:. 1) (zero 2) in
    r ~enable:h_set (op @: select a 5 3 @: gnd @: select a 2 1)
  in
  let h_wd = r ~enable:h_set (bus.wdata @: h_lo) in
  let c_wd = mux2 h_go h_wd bo.p_wd in
  let wd_q = r c_wd
  and f_q = r p_f in
  let module Cu =
    Cond.Make (struct
      let p = cond_params ()
    end)
  in
  let c_host_rd = in_ (cond_rd_base + 0x10) cond_rd_end in
  let cu =
    Cu.create
      { clock
      ; reset
      ; pin_s = concat_lsb pin_s
      ; tbase = bo.tbase
      ; wr = bo.c_wr |: h_go
      ; op = mux2 h_go (select h_j 7 6) bo.c_op
      ; k = mux2 h_go (select h_j 5 3) bo.c_k
      ; fld = mux2 h_go (select h_j 2 0) bo.c_fld
      ; wd = c_wd
      ; wd_q
      ; rsel = mux2 bo.c_rd bo.c_rsel (select bus.addr 3 1)
      ; rcnt = mux2 bo.c_rd bo.c_rcnt (bit bus.addr 5)
      ; ext = (if Bchan.thresh then ch.thr else gnd)
      }
  in
  let net_v = sel_bottom cu.lut nets in
  let ps k = List.nth_exn pin_s k in
  (* the pin mux (mux packages): port p's pin, a 5-bit select written by
     the host (Bhost "pinmux"; reset 0, uio 0) *)
  let mux_reg addr bits = r ~enable:(bus.write &: (bus.addr ==:. addr)) (sel_bottom bus.wdata bits) in
  let mux_in = if mux_mode then List.init ports ~f:(fun p -> mux_reg (mux_in_base + p) 5) else [] in
  let port_pin p = if mux_mode then Barrel.pmux (List.nth_exn mux_in p) pin_s ~default:gnd else ps p in
  let po =
    List.init ports ~f:(fun p ->
      match Option.bind !port_models ~f:(fun f -> f p) with
      | Some mk -> Tp.O.map Tp.O.port_names_and_widths ~f:(fun (n, w) -> mk n w)
      | None ->
      port
        (cls_of p)
        { clock
        ; reset
        ; tbase = bo.tbase
        ; pin_s = port_pin p
        ; lane_s = (if p = 0 then concat_lsb [ ps 1; ps 2; ps 3 ] else zero 3)
        ; nets = net_v
        ; wr = bit bo.p_wr p
        ; op = bo.p_op
        ; f = p_f
        ; wd = bo.p_wd
        ; wd_q
        ; f_q
        ; rd = bit bo.p_rd p
        })
  in
  (* io1..3 of the qspi group: the leader's lane outputs while it drives
     them (lane_oe), else their own ports' *)
  let lead = List.hd_exn po in
  (* the clock nets: clock net k is port ck_src[k]'s ck output *)
  let hreg addr bits = r ~enable:(bus.write &: (bus.addr ==:. addr)) (sel_bottom bus.wdata bits) in
  let ck_src = List.init ck_nets ~f:(fun k -> hreg (ck_src_base + k) 5) in
  let ck_net f = List.map ck_src ~f:(fun s -> Barrel.pmux s (List.map po ~f) ~default:gnd) in
  let ck_o = ck_net (fun (o : _ Tp.O.t) -> o.ck_o)
  and ck_oe = ck_net (fun (o : _ Tp.O.t) -> o.ck_oe) in
  (* shared clock pins: a group of clock nets merged, nets 2j and 2j + 1
     (pin driver 1 + j) or all four (3). Each net's port sits at its
     clock's idle level (cpol, or released) outside its words, so at most
     one of a group is away from the level they last all agreed on
     (agree, one flop per group for the level and one for the enable,
     constant while the lines take turns); the merged net is the one away
     from it: agree ? AND : OR, written as AND | (OR & ~agree). No select,
     no added latency, one input changing per cycle (hazard-free). *)
  let merged x =
    List.map [ [ 0; 1 ]; [ 2; 3 ]; [ 0; 1; 2; 3 ] ] ~f:(fun g ->
      let x = List.map g ~f:(List.nth_exn x) in
      let all_ = reduce ~f:( &: ) x
      and any = reduce ~f:( |: ) x in
      let agree = wire 1 in
      agree <== r ~enable:(all_ |: ~:any) all_;
      all_ |: (any &: ~:agree))
  in
  let ck_m = merged ck_o
  and ck_moe = merged ck_oe in
  (* each drivable pin's driver: 0 its own port, 4 + k clock net k, 1 + j
     the shared clock of nets 2j and 2j + 1, 3 of all four *)
  let pin_drv = List.init drive_pins ~f:(fun p -> hreg (pin_drv_base + p) 3) in
  (* mux packages: drivable pin q's port, from its output select (0 none:
     low and released; 1 + k port k) *)
  let mux_out = if mux_mode then List.init drive_pins ~f:(fun q -> mux_reg (mux_out_base + q) port_bits) else [] in
  let pin_src =
    if not mux_mode
    then po
    else (
      let none = { lead with pin_o = gnd; pin_oe = gnd } in
      List.init npins ~f:(fun q ->
        if q >= drive_pins
        then none
        else (
          let s = List.nth_exn mux_out q in
          let pk f = Barrel.pmux s (gnd :: List.map po ~f) ~default:gnd in
          { lead with pin_o = pk (fun (o : _ Tp.O.t) -> o.pin_o); pin_oe = pk (fun (o : _ Tp.O.t) -> o.pin_oe) })))
  in
  List.iteri pin_src ~f:(fun p (o : _ Tp.O.t) ->
    let own_o, own_oe =
      if p >= 1 && p <= 3
      then mux2 lead.lane_oe (bit lead.lane_o (p - 1)) o.pin_o, lead.lane_oe |: o.pin_oe
      else o.pin_o, o.pin_oe
    in
    let out, oe =
      if p < drive_pins
      then (
        let s = List.nth_exn pin_drv p in
        let k = sel_bottom s 2 in
        let drv ck m own = mux2 (msb s) (mux k ck) (mux k (own :: m)) in
        drv ck_o ck_m own_o, drv ck_oe ck_moe own_oe)
      else own_o, own_oe
    in
    List.nth_exn pin_out p <== out;
    List.nth_exn pin_oe p <== oe);
  let vec f = concat_lsb (List.map po ~f) in
  let bi : _ Barrel.I.t =
    { clock
    ; reset
    ; bus
    ; instr
    ; mem_dout =
        (if Bchan.bytes
         then (
           (* a thread pop of a bytes channel: its byte (X's lane, held
              with the SRAM's output) *)
           let by = r ~enable:bo.mem_ren (bo.ch_pop &: ch.t_bytes)
           and lane = r ~enable:bo.mem_ren ch.t_lane in
           Sem.ring_pop ~bytes:by ~lane a_dout)
         else a_dout)
    ; p_txr = vec (fun o -> o.txr)
    ; p_rxv = vec (fun o -> o.rxv)
    ; p_busy = vec (fun o -> o.busy)
    ; p_flags = vec (fun o -> o.flags) -- "port_flags" (* named for the e2e's late-port check *)
    ; p_q = vec (fun o -> o.q)
    ; p_lvl = (if mux_mode then concat_lsb (List.map mux_in ~f:(fun s -> Barrel.pmux s pin_out ~default:gnd)) else concat_lsb pin_out)
    ; p_drv = (if mux_mode then concat_lsb (List.map mux_in ~f:(fun s -> Barrel.pmux s pin_oe ~default:gnd)) else concat_lsb pin_oe)
    ; p_watch = (if mux_mode then concat_lsb (List.init ports ~f:(fun p -> ~:(port_pin p))) else concat_lsb (List.map pin_s ~f:( ~: )))
    ; c_level = cu.level
    ; c_fired = cu.fired
    ; c_q = cu.rdata
    ; ch_has_data = ch.has_data
    ; ch_has_room = ch.has_room
    ; ch_t_ok = ch.t_ok
    ; ch_t_addr = ch.t_addr
    ; ch_thr = ch.thr
    }
  in
  Barrel.I.iter2 b_wire bi ~f:(fun w s -> if not (phys_equal w s) then w <== s);
  (* host read back *)
  let sram_d = r (data_r |: win_r) in
  if one_port then ignore (sram_d -- "d1_sram_rd" : Signal.t);
  let odd_d = r odd in
  (* the cond unit's stamp / counter byte: held while the barrel reads *)
  let c_byte = r ~enable:~:(bo.c_rd) (mux2 odd (select cu.rdata 15 8) (select cu.rdata 7 0)) in
  let c_rd_d = r c_host_rd in
  let k3 = select bus.addr 2 0 in
  let net_rd =
    r
      (priority_select_with_default
         ~default:(zero 8)
         ([ { With_valid.valid = bus.addr ==:. cond_base; value = uresize h_pend 8 }
         ; { valid = in_ cond_rd_base (cond_rd_base + 8)
           ; value = uresize (mux k3 (bits_lsb cu.fired) @: mux k3 (bits_lsb cu.level)) 8
           }
         ; { valid = bus.addr ==:. cond_rd_base + 8; value = cu.level }
         ; { valid = bus.addr ==:. cond_rd_base + 9; value = cu.fired }
         ; { valid = bus.addr ==:. cond_rd_base + 10; value = cu.flags }
         ; { valid = in_ ck_src_base (ck_src_base + ck_nets)
           ; value = uresize (mux (sel_bottom bus.addr 2) ck_src) 8
           }
         ; { valid = in_ pin_drv_base (pin_drv_base + drive_pins)
           ; value = uresize (Barrel.pmux (sel_bottom bus.addr 4) pin_drv ~default:(zero 3)) 8
           }
         ; { valid = in_ id_base (id_base + List.length chip_id)
           ; value = Barrel.pmux (sel_bottom bus.addr 3) (List.map chip_id ~f:(of_int ~width:8)) ~default:(zero 8)
           }
         ]
       @
       if not mux_mode
       then []
       else
         [ { With_valid.valid = in_ mux_in_base (mux_in_base + ports)
           ; value = uresize (Barrel.pmux (sel_bottom bus.addr 5) mux_in ~default:(zero 5)) 8
           }
         ; { valid = in_ mux_out_base (mux_out_base + drive_pins)
           ; value = uresize (Barrel.pmux (sel_bottom bus.addr 4) mux_out ~default:(zero port_bits)) 8
           }
         ]))
  in
  (* the byte a host read of the data SRAM / a window gets ([odd]: address
     bit 0); a window read of a bytes channel: the head byte (even), 0
     (odd). hsnap's high byte is the [~odd:vdd] one *)
  let host_byte =
    match host_word with
    | `Registered b_dout -> fun odd -> mux2 odd (select b_dout 15 8) (select b_dout 7 0)
    | `Buffered q when Bchan.bytes ->
      let by = r (win_r &: mux bus_ch (bits_lsb ch.bytes_v))
      and lane = r (mux bus_ch (bits_lsb ch.lane_v)) in
      fun odd -> Sem.ring_host_read ~bytes:by ~lane ~odd q
    | `Buffered q -> fun odd -> mux2 odd (select q 15 8) (select q 7 0)
  in
  let sram_rd = mux2 sram_d (host_byte odd_d) (zero 8) in
  rdata <== (bo.rdata |: ch.rdata |: net_rd |: mux2 c_rd_d c_byte (zero 8) |: sram_rd);
  probes
  := [ "p_flags", bi.p_flags
     ; "p_busy", bi.p_busy
     ; "running", bo.running
     ; "ch_has_data", ch.has_data
     ; "ch_has_room", ch.has_room
     ; "pin_s", concat_lsb pin_s
     ; "tbase", bo.tbase
     ; "t_pop", bo.ch_pop &: ch.t_ok
     ; "t_push", bo.ch_push &: ch.t_ok
     ; "t_ch", bo.ch_sel
     ];
  (* hsnap: the 16-bit values a host polls, at their even address: a
     channel's count, a cond stamp / counter (held as c_byte is), a data
     SRAM or window word (its 1P buffer or 2P output, as sram_rd) *)
  if hsnap
  then (
    let c_hi = r ~enable:~:(bo.c_rd) (select cu.rdata 15 8) in
    let ch_v = r (in_ Hostmap.chan_base (Hostmap.chan_base + (Hostmap.chan_stride * Bchan.channels)) &: (select bus.addr 2 0 ==:. 4)) in
    let c_v = c_rd_d &: ~:odd_d
    and s_v = sram_d &: ~:odd_d in
    let s_hi = host_byte vdd in
    snap_hi <== (chm.rdata_hi |: mux2 c_v c_hi (zero 8) |: mux2 s_v s_hi (zero 8));
    snap_v <== (ch_v |: c_v |: s_v));
  (* pins *)
  let uo =
    concat_lsb (List.init 8 ~f:(fun k -> if k < 7 then List.nth_exn pin_out (8 + k) else spi.miso))
  in
  { uo_out = uo
  ; uio_out = concat_lsb (List.sub pin_out ~pos:0 ~len:8)
  ; uio_oe = concat_lsb (List.sub pin_oe ~pos:0 ~len:8)
  }
;;

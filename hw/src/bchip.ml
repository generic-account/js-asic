(* The barrel chip (Tiny Tapeout top, same pins as top.ml): the barrel
   engine (barrel.ml), its program SRAM, the data SRAM with the channels'
   ring buffers (bchan.ml), one timed port per pin (tport.ml), and the
   host SPI (host_spi.ml) on the reg bus.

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
let data_base = 0x2000
let win_base = 0x4000

let cond_base = 0x3280
let cond_end = 0x32C6
let cond_rd_base = 0x3400
let cond_rd_end = 0x3430
let nets = 4
let ck_src_base = 0x3210
let ck_nets = 4
let pin_drv_base = 0x3220
let drive_pins = (match Stdlib.Sys.getenv_opt "BP_MUX" with Some v when String.(v <> "") -> 15 | _ -> min 15 Barrel.ports) (* uio[0..7], uo[0..6]: ports 0..14 *)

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
   Not built (generator flags, A/B in .hub/tmp/T_report.md): stuff, psel. *)
type cls =
  | Ui
  | Uo
  | Uio
  | Lead

let cls_of p = if p = 0 then Lead else if p < 8 then Uio else if p < 15 then Uo else Ui

(* area study: BP_MUX=cls,cls,... (lead first): that many ports, port 0 the
   lead on uio[0..3], each other port on any of the 20 pins (a 5-bit pin
   select), each drivable pin from any port (a port select) *)
let mux_cls =
  match Stdlib.Sys.getenv_opt "BP_MUX" with
  | None | Some "" -> None
  | Some v ->
    Some
      (List.map (String.split ~on:',' v) ~f:(function
         | "lead" -> Lead | "uio" -> Uio | "uo" -> Uo | "ui" -> Ui | x -> failwith x))

let npins = match mux_cls with Some _ -> 20 | None -> ports
let cls_of p = match mux_cls with Some l -> List.nth_exn l p | None -> cls_of p

let cls_name = function
  | Ui -> "ui"
  | Uo -> "uo"
  | Uio -> "uio"
  | Lead -> "lead"
;;

(* The pin plan of the TT top, pad by pad (info.yaml's pinout keys): what
   gen.ml writes next to the Verilog (pinout_barrel.yaml). *)
let pinout () =
  let port p = Printf.sprintf "port %d (%s)" p (match cls_of p with Ui -> "in" | Uo -> "out" | Uio -> "in/out" | Lead -> "in/out, qspi lead") in
  List.init 8 ~f:(fun k ->
    Printf.sprintf "ui[%d]" k, if k = Top.sclk_pin then "SPI SCLK" else if k = Top.mosi_pin then "SPI MOSI" else if k = Top.cs_n_pin then "SPI CS_N" else port (15 + k))
  @ List.init 8 ~f:(fun k -> Printf.sprintf "uo[%d]" k, if k = Top.miso_pin then "SPI MISO" else port (8 + k))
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
  (* area study: BP_<CLS>=tok,tok (+f / -f feature on/off, tick=N, d=N, w=N) *)
  let env = Stdlib.Sys.getenv_opt ("BP_" ^ String.uppercase (cls_name c)) |> Option.value ~default:"" in
  let envall = Stdlib.Sys.getenv_opt "BP_ALL" |> Option.value ~default:"" in
  let toks = List.filter ~f:(fun t -> not (String.is_empty t)) (String.split ~on:',' envall @ String.split ~on:',' env) in
  let p = { Tport.default with feat; nets; silicon } in
  List.fold toks ~init:p ~f:(fun (p : Tport.params) t ->
    let on = Char.( <> ) t.[0] '-' in
    let n = if Char.( = ) t.[0] '-' || Char.( = ) t.[0] '+' then String.drop_prefix t 1 else t in
    let f = p.feat in
    match String.lsplit2 n ~on:'=' with
    | Some ("tick", v) -> { p with feat = { f with tick = Int.of_string v } }
    | Some ("d", v) -> { p with d = Int.of_string v }
    | Some ("w", v) -> { p with w = Int.of_string v }
    | Some _ -> failwith t
    | None ->
      let feat =
        match n with
        | "drive" -> { f with drive = on } | "od" -> { f with od = on } | "manch" -> { f with manch = on }
        | "ck" -> { f with ck = on } | "mon" -> { f with mon = on } | "rsy" -> { f with rsy = on }
        | "es" -> { f with es = on } | "stamp" -> { f with stamp = on } | "lanes" -> { f with lanes = on }
        | "co" -> { f with co = on } | "rnet" -> { f with rnet = on } | "code" -> { f with code = on }
        | "hs" -> { f with hs = on } | "code_rx" -> { f with code_rx = on } | "hs1" -> { f with hs1 = on }
        | _ -> failwith t
      in
      { p with feat })
;;

(* the condition unit (docs/studies/cond-unit.md's recommended size) *)
let cond_params () =
  let c = { Cond.chip with silicon = silicon (); pins = npins } in
  let c = { c with silicon = c.silicon } in
  let env = Stdlib.Sys.getenv_opt "BP_COND" |> Option.value ~default:"" in
  List.fold (String.split ~on:',' env) ~init:c ~f:(fun (c : Cond.params) t ->
    match String.lsplit2 t ~on:'=' with
    | None -> c
    | Some (k, v) ->
      let v = Int.of_string v in
      (match k with
       | "entries" -> { c with entries = v } | "cnt_bits" -> { c with cnt_bits = v }
       | "cnt_entries" -> { c with cnt_entries = v } | "stamp_entries" -> { c with stamp_entries = v }
       | "filt_entries" -> { c with filt_entries = v } | "filt_bits" -> { c with filt_bits = v }
       | "srcs" -> { c with srcs = v } | "pins" -> { c with pins = v }
       | _ -> failwith t))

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
  if silicon () && Option.is_some (Stdlib.Sys.getenv_opt "BP_DATA1P")
  then (
    (* area study: one 1P macro; the host's port B takes cycles the threads
       leave free (functionally incomplete: the host is not held off) *)
    let use_a = a.ren |: a.wen in
    let x = { addr = mux2 use_a a.addr b.addr; ren = mux2 use_a a.ren b.ren; wen = mux2 use_a a.wen b.wen; din = mux2 use_a a.din b.din } in
    let m =
      Instantiation.create
        ()
        ~name:"RM_IHPSG13_1P_1024x16_c2_bm_bist"
        ~instance:"data_sram"
        ~inputs:(pins "A" x ~clock @ bist_ties "A" ~aw:10 ~w:16)
        ~outputs:[ "A_DOUT", 16 ]
    in
    let q = Map.find_exn m "A_DOUT" in
    q, q)
  else if silicon ()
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
      }
  in
  let net_v = sel_bottom cu.lut nets in
  let ps k = List.nth_exn pin_s k in
  let hreg0 addr bits = r ~enable:(bus.write &: (bus.addr ==:. addr)) (sel_bottom bus.wdata bits) in
  (* mux mode: port p's pin (p > 0), from a 5-bit select *)
  let psel = List.init ports ~f:(fun p -> if Option.is_some mux_cls && p > 0 then Some (hreg0 (0x3240 + p) 5) else None) in
  let port_pin p = match List.nth_exn psel p with Some s -> Barrel.pmux s pin_s ~default:gnd | None -> ps p in
  let po =
    List.init ports ~f:(fun p ->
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
  let pin_src p =
    match mux_cls with
    | None -> List.nth_exn po p
    | Some _ ->
      if p = 0 then lead
      else (
        let s = hreg0 (0x3260 + p) 4 in
        let pk f = Barrel.pmux s (List.map po ~f) ~default:gnd in
        { lead with pin_o = pk (fun (o : _ Tp.O.t) -> o.pin_o); pin_oe = pk (fun (o : _ Tp.O.t) -> o.pin_oe) })
  in
  List.iteri (List.init npins ~f:pin_src) ~f:(fun p (o : _ Tp.O.t) ->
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
    ; mem_dout = a_dout
    ; p_txr = vec (fun o -> o.txr)
    ; p_rxv = vec (fun o -> o.rxv)
    ; p_busy = vec (fun o -> o.busy)
    ; p_flags = vec (fun o -> o.flags) -- "port_flags" (* named for the e2e's late-port check *)
    ; p_q = vec (fun o -> o.q)
    ; p_lvl = (match mux_cls with None -> concat_lsb pin_out | Some _ -> vec (fun o -> o.pin_o))
    ; p_drv = (match mux_cls with None -> concat_lsb pin_oe | Some _ -> vec (fun o -> o.pin_oe))
    ; p_watch = concat_lsb (List.init ports ~f:(fun p -> ~:(port_pin p)))
    ; c_level = uresize cu.level Barrel.cond_entries
    ; c_fired = uresize cu.fired Barrel.cond_entries
    ; c_q = cu.rdata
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
  (* the cond unit's stamp / counter byte: held while the barrel reads *)
  let c_byte = r ~enable:~:(bo.c_rd) (mux2 odd (select cu.rdata 15 8) (select cu.rdata 7 0)) in
  let c_rd_d = r c_host_rd in
  let k3 = select bus.addr 2 0 in
  let net_rd =
    r
      (priority_select_with_default
         ~default:(zero 8)
         [ { With_valid.valid = bus.addr ==:. cond_base; value = uresize h_pend 8 }
         ; { valid = in_ cond_rd_base (cond_rd_base + 8)
           ; value = uresize (mux k3 (bits_lsb cu.fired) @: mux k3 (bits_lsb cu.level)) 8
           }
         ; { valid = bus.addr ==:. cond_rd_base + 8; value = uresize cu.level 8 }
         ; { valid = bus.addr ==:. cond_rd_base + 9; value = uresize cu.fired 8 }
         ; { valid = bus.addr ==:. cond_rd_base + 10; value = cu.flags }
         ; { valid = in_ ck_src_base (ck_src_base + ck_nets)
           ; value = uresize (mux (sel_bottom bus.addr 2) ck_src) 8
           }
         ; { valid = in_ pin_drv_base (pin_drv_base + drive_pins)
           ; value = uresize (Barrel.pmux (sel_bottom bus.addr 4) pin_drv ~default:(zero 3)) 8
           }
         ])
  in
  let sram_rd = mux2 sram_d (mux2 odd_d (select b_dout 15 8) (select b_dout 7 0)) (zero 8) in
  rdata <== (bo.rdata |: ch.rdata |: net_rd |: mux2 c_rd_d c_byte (zero 8) |: sram_rd);
  (* pins *)
  let uo =
    concat_lsb (List.init 8 ~f:(fun k -> if k < 7 && 8 + k < npins then List.nth_exn pin_out (8 + k) else if k < 7 then gnd else spi.miso))
  in
  { uo_out = uo
  ; uio_out = concat_lsb (List.sub pin_out ~pos:0 ~len:8)
  ; uio_oe = concat_lsb (List.sub pin_oe ~pos:0 ~len:8)
  }
;;

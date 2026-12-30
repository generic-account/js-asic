(* Chip packages: the one description of the barrel chip's size, shared by
   the RTL generator (hw/src: barrel.ml, bchip.ml, bhost.ml), the checker
   (dsl/src/proto.ml's Barrel, barrel_model.ml) and the compiler and image
   builder (compile/barrel_lower.ml, barrel_image.ml). Plain OCaml, no
   dependencies.

   The package is chosen once per process by CHIP_PKG (default: [default],
   today's chip; the RTL, images and jsc output at [default] are those of
   the chip before packages). The routability study
   (docs/studies/area-levers.md, docs/studies/packages.md) found the
   packages below; each is a real, functional chip:

   | package | threads | ports | pin mux | ~on | cond stamps/filters | data SRAM | channels |
   | default | 8       | 20    | no (port p on pin p) | 4 | 4 / 4 | 2P_1024x16 | 8 |
   | A       | 8       | 10    | yes      | 2   | 0 / 0               | 1P_1024x16 | 8 |
   | A8      | 8       | 8     | yes      | 2   | 0 / 0               | 1P | 8 |
   | B       | 6       | 6     | yes      | 2   | 0 / 0               | 1P | 8 |
   | B8      | 6       | 8     | yes      | 2   | 0 / 0               | 1P | 8 |
   | C       | 4       | 6     | yes      | 2   | 0 / 0               | 1P | 6 |
   | R5      | 4       | 6     | yes      | 2   | 0 / 0               | 1P | 6 | (C, line coder on every port)

   Channels (hw/src/bchan.ml): FIFO rings of 2^k 16-bit words in the data
   SRAM; C and R5 have 6 (docs/arch.md section 7 d).

   Pins: always the 20 port pins of the TT top, numbered as the default
   chip's ports: uio[k] = k (0..7), uo[k] = 8 + k (0..6), ui[k] = 15 + k
   (0..4) (Bisa.port_of_pin). Without the mux port p is pin p (ports = 20).
   With the mux (bchip.ml, "Pin mux"), port p reads the pin of its 5-bit
   input select and each drivable pin (uio, uo) is driven by the port of
   its output select; the image (Bhost "pinmux") gives both, and the image
   builder allocates the ports to the pins the threads use.

   Port classes ([classes], one per port) and their features
   (hw/src/tport.ml's features; bchip.ml [params] starts from the class's
   default set and applies [feat]'s tokens, "+f" / "-f"). In the mux
   packages: port 0 the lead (lanes and the hunt; its lanes drive uio 1..3
   wherever its own pin is), port 1 a uio port (the hunt), the rest uo ports with od and
   stamp added (a uo port can sit on a uio pin). R5 adds the line coder
   (tport section 7) on every port. *)

type cls =
  | Ui
  | Uo
  | Uio
  | Lead

type sram =
  | Two_port (* RM_IHPSG13_2P_1024x16: the host on port B, never waits *)
  | One_port (* RM_IHPSG13_1P_1024x16: the host in cycles no thread uses (bchip.ml, "1P") *)

type t =
  { name : string
  ; threads : int (* 1..8; the slot table keeps 8 entries, thread ids 3 bits *)
  ; ports : int (* timed ports, <= 20 *)
  ; mux : bool (* the any-pin mux; false: port p on pin p, ports = 20 *)
  ; classes : cls list (* per port *)
  ; feat : (cls * string list) list (* feature tokens per class *)
  ; on_entries : int (* ~on entries per thread, 1..4 *)
  ; cond_stamps : int (* condition entries with a stamp (of the 4 with a counter) *)
  ; cond_filters : int (* ... with the N-cycle filter *)
  ; data_sram : sram
  ; channels : int (* bchan's FIFOs, 1..8 (the ISA's channel field is 3 bits) *)
  ; hw : string list
      (* chip-level hardware tokens: each a structure the RTL builds only
         when listed (so dropping one is an edit of this list, or
         CHIP_PKG=C-yield: [find]); [hw_tokens] *)
  }

(* the chip-level tokens (docs/arch.md sections 3.1, 3.3, 3.5; r4-intC's
   Tier 1, ported in r5 W3b):
   yield    1P: the threads' data SRAM request is an op that goes, so a
            blocked one leaves the port to the host; no slot entry is kept
            empty when the image shows a free cycle in every 8
            (Issue_rule.Yield; barrel.ml [mem_req]) (F3)
   cascade  cond: tick select 3 of a counter entry counts the previous
            entry's wraps: a held time of up to 4095 x 4096 ticks, exact,
            in two entries (cond.ml section 1, Cond_spec) (F4)
   hsnap    host SPI: the high byte of a 16-bit value read low byte then
            high in one frame is the one of the low byte's cycle (untorn;
            host_spi.ml [snap], Bhost section 2) (R5) *)
let hw_tokens = [ "yield"; "cascade"; "hsnap" ]

let has p tok = List.mem tok p.hw

let pins = 20

(* the timed port's start delay: an item written to an idle port has its
   E_change this many cycles later (hw/src/tport.ml section 3; proved of
   the RTL by tport_props through hw/src/port_spec.ml; the compiler's
   and checker's timing, dsl/src/barrel_model.ml, read it here) *)
let port_accept = 2

(* a thread's op reaches its port this many cycles after it issues (the
   barrel's F to W), and an IN sees a read bit this long after the bit's
   read (the port's result register and the IN's X); the schedule checks'
   figures (compile/core/core_time.ml, dsl/src/barrel_model.ml) *)
let port_pipe = 4
let port_sync = 3

(* an item's first level on the pad after the cycle its command is written
   to an idle port (W; its E_change port_accept later, the pad a cycle
   after): Core.Window.start's latency *)
let port_start = port_accept + 1

(* where in a thread's op the barrel reads or writes time, cycles after
   its issue (F; hw/src/barrel.ml "Stages"): TIME's value and ADDT's now
   are the time in X; a port command (AT's delay) is written in W *)
let x_stage = 2
let w_stage = port_pipe - 1

(* an item exact at T (the barrel's AT, the @T guard H3; Port_spec.at_seg):
   written in cycle w, its delay segment T - w - port_start is exact from 2
   (the item queued behind it is accepted in time) to the port's 12-bit
   count (4095): T - w in at_min..at_max, else the port's flag late. The one
   definition: Port_spec.at_seg, Core.Window.at (the reference: w is the
   Put's now), the schedule check (compile/core/core_time.ml: w is the AT's
   W, T from the TIME that stamped it) *)
let at_min = port_start + 2
let at_max = port_start + 4095

(* a Get's take (Core.Window.take): the reference ends a Get the cycle it
   may (its result valid, or the Get's now if later); the target's IN takes
   the result after the code between the Get's event and the IN, which
   the reference runs in zero time. The semantics lets the take lag by up
   to [take_lag] cycles: [take_ops] ops at the slowest thread's grid (1
   slot entry, an op every 8 cycles), a deposit inside the window may or
   may not overrun. The one figure: Core.Window.take (the interpreter, the
   e2e reference), the schedule check (compile/core/core_time.ml holds
   every IN to it, from the reference's take on every path, the event's
   phase adversarial) and the validator (verif/cert/cc.ml's obligation).
   16: the longest such code of the ported boards at their slot counts is
   107 cycles (dmx512.receiver at 1 slot; usb_ls 90 at 4, i2s audio_rx
   100 at 1, spi_target 59 at 1); docs/studies/certify.md section 3 *)
let take_ops = 16
let take_lag = take_ops * 8

(* the thread timer: T at most this far ahead of the ADDT that sets it (T
   reached is a 16-bit compare: under 2^15, less a margin) *)
let timer_max = 32768 - 64
let drive_pins = 15 (* uio[0..7] = 0..7, uo[0..6] = 8..14 *)

let fixed_cls p = if p = 0 then Lead else if p < 8 then Uio else if p < 15 then Uo else Ui

let default =
  { name = "default"
  ; threads = 8
  ; ports = 20
  ; mux = false
  ; classes = List.init 20 fixed_cls
  ; feat = []
  ; on_entries = 4
  ; cond_stamps = 4
  ; cond_filters = 4
  ; data_sram = Two_port
  ; channels = 8
  ; hw = []
  }

let mux_pkg name ~threads ~ports =
  { name
  ; threads
  ; ports
  ; mux = true
  ; classes = Lead :: Uio :: List.init (ports - 2) (fun _ -> Uo)
  ; feat = [ (Uo, [ "+od"; "+stamp" ]) ]
  ; on_entries = 2
  ; cond_stamps = 0
  ; cond_filters = 0
  ; data_sram = One_port
  ; channels = 8
  ; hw = []
  }

let a = mux_pkg "A" ~threads:8 ~ports:10
let a8 = mux_pkg "A8" ~threads:8 ~ports:8
let b = mux_pkg "B" ~threads:6 ~ports:6
let b8 = mux_pkg "B8" ~threads:6 ~ports:8
let tier1 = [ "yield"; "cascade"; "hsnap" ]
(* odr (tport.ml: an open-drain pin's oe from the next state, no static
   hazard) on every od class of C and R5 *)
let c =
  { (mux_pkg "C" ~threads:4 ~ports:6) with
    channels = 6;
    hw = tier1;
    feat = [ (Lead, [ "+odr" ]); (Uio, [ "+odr" ]); (Uo, [ "+od"; "+stamp"; "+odr" ]) ]
  }
(* R5, the chip (docs/arch.md): C with the line coder (linecode-2.md
   design S) on all 6 ports: token +coder (tport.ml section 7: x15 and a
   row mux from the chip's bank, bchip 0x3300); +alt (the second rate
   pair, tport 7: CAN FD's bit rate switch) and +shadow (shadow words,
   tport 7: TDC by composition) on all 6 (docs/studies/canfd-brs.md A);
   +ifol (the idle level follows net 3, tport 7: a copy from load, C1) *)
let r5 =
  { (mux_pkg "R5" ~threads:4 ~ports:6) with
    channels = 6;
    hw = tier1;
    feat = [ (Lead, [ "+coder"; "+odr"; "+alt"; "+shadow"; "+ifol" ]); (Uio, [ "+coder"; "+odr"; "+alt"; "+shadow"; "+ifol" ]); (Uo, [ "+od"; "+stamp"; "+coder"; "+odr"; "+alt"; "+shadow"; "+ifol" ]) ]
  }

let all = [ default; a; a8; b; b8; c; r5 ]

(* a package's number in the chip ID (bchip's ID register, Bhost
   [chip_id]): its place in [all]. Append new packages; never reorder *)
let id p =
  let rec go k = function [] -> invalid_arg ("Chip_pkg.id: " ^ p.name) | q :: r -> if String.equal q.name p.name then k else go (k + 1) r in
  go 0 all

let check p =
  let bad fmt = Printf.ksprintf (fun s -> invalid_arg ("Chip_pkg " ^ p.name ^ ": " ^ s)) fmt in
  if p.threads < 1 || p.threads > 8 then bad "threads %d (1..8)" p.threads;
  if p.ports < 1 || p.ports > pins then bad "ports %d (1..%d)" p.ports pins;
  if List.length p.classes <> p.ports then bad "%d classes for %d ports" (List.length p.classes) p.ports;
  if (not p.mux) && p.ports <> pins then bad "without the pin mux every pin has its port (%d)" pins;
  if (not p.mux) && p.classes <> List.init pins fixed_cls then bad "without the pin mux the classes are the pins'";
  if p.mux && List.hd p.classes <> Lead then bad "port 0 is the lead";
  if p.on_entries < 1 || p.on_entries > 4 then bad "on_entries %d (1..4)" p.on_entries;
  if p.channels < 1 || p.channels > 8 then bad "channels %d (1..8)" p.channels;
  if p.cond_stamps < 0 || p.cond_stamps > 4 || p.cond_filters < 0 || p.cond_filters > 4 then bad "cond stamps / filters 0..4";
  List.iter (fun t -> if not (List.mem t hw_tokens) then bad "hw token %s (%s)" t (String.concat ", " hw_tokens)) p.hw;
  if has p "yield" && p.data_sram <> One_port then bad "yield is a 1P token";
  p

let find n =
  (* "C-yield-hsnap": package C without those chip tokens (an item's
     before / after: hw/pkg_area.sh, e2e) *)
  let n, drop = match String.split_on_char '-' n with n :: d -> (n, d) | [] -> (n, []) in
  match List.find_opt (fun p -> String.equal (String.lowercase_ascii p.name) (String.lowercase_ascii n)) all with
  | Some p ->
      List.iter (fun t -> if not (List.mem t p.hw) then invalid_arg (Printf.sprintf "CHIP_PKG=%s: %s has no token %s" n p.name t)) drop;
      if drop = [] then p else { p with hw = List.filter (fun t -> not (List.mem t drop)) p.hw }
  | None -> invalid_arg (Printf.sprintf "CHIP_PKG=%s: no such package (%s)" n (String.concat ", " (List.map (fun p -> p.name) all)))

(* the package of this process *)
let current =
  check (match Sys.getenv_opt "CHIP_PKG" with None | Some "" -> default | Some n -> find n)

let is_default = current == default || current.name = "default"

(* the slot table entries a program's threads may use: a 1P package
   keeps one empty for the host (bchip.ml, "1P"), unless it has yield:
   then all 8, and the image builder shows a free data SRAM cycle in
   every 8 (Issue_rule.Yield, compile/barrel_image.ml) or keeps the entry
   empty after all; the checker, the fit table and the image builder read
   this *)
let yields p = p.data_sram = One_port && has p "yield"
let slot_entries p = match p.data_sram with One_port when not (yields p) -> 7 | One_port | Two_port -> 8

(* bits of a port number in the mux selects *)
let port_bits p = let rec go b = if 1 lsl b >= p.ports + 1 then b else go (b + 1) in go 1

(* one line, for reports *)
let describe p =
  Printf.sprintf "%s: %d threads, %d ports%s, ~on %d, cond stamps %d filters %d, data SRAM %s" p.name p.threads p.ports
    (if p.mux then " (any-pin mux)" else " (port p on pin p)")
    p.on_entries p.cond_stamps p.cond_filters
    (match p.data_sram with Two_port -> "2P" | One_port -> "1P (host waits)")
  ^ if p.hw = [] then "" else ", hw " ^ String.concat " " p.hw

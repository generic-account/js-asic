(* Chip packages: the one description of the barrel chip's size, shared by
   the RTL generator (hw/src: barrel.ml, bchip.ml, bhost.ml), the checker
   (dsl/src/proto.ml's Barrel, barrel_model.ml) and the compiler and image
   builder (compile/barrel_lower.ml, barrel_image.ml). Plain OCaml, no
   dependencies.

   The package is chosen once per process by CHIP_PKG (unset: [c], the
   chip, owner decision 2026-12-29; CHIP_PKG=default is the 8-thread
   chip before packages, kept as a study package: it does not route).
   The routability study
   (docs/studies/area-levers.md, docs/studies/packages.md) found the
   packages below; each is a real, functional chip:

   | package | threads | ports | pin mux | ~on | cond stamps/filters | data SRAM |
   | default | 8       | 20    | no (port p on pin p) | 4 | 4 / 4 | 2P_1024x16 | (study)
   | A       | 8       | 10    | yes      | 2   | 0 / 2               | 1P_1024x16 |
   | A8      | 8       | 8     | yes      | 2   | 0 / 2               | 1P |
   | B       | 6       | 6     | yes      | 2   | 0 / 2               | 1P |
   | B8      | 6       | 8     | yes      | 2   | 0 / 2               | 1P |
   | C       | 4       | 6     | yes      | 2   | 0 / 2               | 1P | (the chip)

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
   wherever its own pin is), port 1 a uio port (the hunt, and the line
   coding: tokens +stuff +nrzi +lend +pair, tport.ml section 9), the rest
   uo ports with od and stamp added (a uo port can sit on a uio pin); no
   line-code table. *)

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
  ; hw : string list
      (* chip-level hardware tokens (docs/studies/freeze.md's Tier 1; each one
         a structure the RTL builds only when listed, so dropping one after a
         failed GDS run is an edit of this list): [hw_tokens] *)
  }

(* the chip-level tokens (freeze.md item in brackets):
   yield    1P: a blocked thread request yields the data port to a pending
            host write; no slot entry is kept empty (F3)
   cascade  cond: tick select 3 counts the next entry's wraps (F4)
   hsnap    host SPI: a multi-byte read is snapshotted at its first byte (R5)
   netf     cond: the nets carry a filtered entry's filtered level f, not
            its LUT output L (F10, with cond_filters)
   Tier 2, channels (bchan.ml, bisa.ml version 6; package C only, owner
   decision 2026-12-29):
   cursor   channels 0 and 1: a take cursor; CHK's MARK / COMMIT / REWIND
            (take / rewind, stream ~keep / commit, peek) (F6)
   bytes    every channel: the bytes bit (size high bit 7), a ring of
            bytes, two to a data SRAM word; 1P packages (the macro's bit
            mask through data1p) (F7)
   thresh   channels 2 and 3: a room threshold (host 0x3140 + 2j), its
            flag count < thr an event source (20 + j) and a cond source
            (40 + j) (F5) *)
let hw_tokens = [ "yield"; "cascade"; "hsnap"; "netf"; "cursor"; "bytes"; "thresh" ]

let has p tok = List.mem tok p.hw

let pins = 20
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
  ; hw = []
  }

let mux_pkg name ~threads ~ports =
  { name
  ; threads
  ; ports
  ; mux = true
  ; classes = Lead :: Uio :: List.init (ports - 2) (fun _ -> Uo)
  ; feat =
      [ (Lead, [ "-code"; "+odr" ])
      ; (* F2 (freeze.md): port 1's line coding (tport.ml section 9); pair
           is its own token (USB's D-; owner decision 2) *)
        (Uio, [ "-code"; "+odr"; "+stuff"; "+nrzi"; "+lend"; "+pair" ])
      ; (Uo, [ "+od"; "+stamp"; "+odr" ])
      ]
  ; on_entries = 2
  ; cond_stamps = 0
  ; cond_filters = 2 (* the I2C spike filter (F10, with netf) *)
  ; data_sram = One_port
  ; hw = [ "yield"; "cascade"; "hsnap"; "netf" ]
  }

let a = mux_pkg "A" ~threads:8 ~ports:10
let a8 = mux_pkg "A8" ~threads:8 ~ports:8
let b = mux_pkg "B" ~threads:6 ~ports:6
let b8 = mux_pkg "B8" ~threads:6 ~ports:8
(* C: Tier 1 + Tier 2 (freeze.md): F8 + F9, port 1's lookahead: token
   +ahead on the uio class (tport.ml section 10); the channel tokens
   cursor / bytes / thresh (F5-F7) *)
let c =
  let p = mux_pkg "C" ~threads:4 ~ports:6 in
  { p with feat = List.map (fun (k, t) -> if k = Uio then (k, t @ [ "+ahead" ]) else (k, t)) p.feat; hw = p.hw @ [ "cursor"; "bytes"; "thresh" ] }
;;
let all = [ default; a; a8; b; b8; c ]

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
  List.iter (fun t -> if not (List.mem t hw_tokens) then bad "hw token %s (%s)" t (String.concat ", " hw_tokens)) p.hw;
  if (has p "yield") && p.data_sram <> One_port then bad "yield is a 1P token";
  if (has p "bytes") && p.data_sram <> One_port then bad "bytes is a 1P token (the 1P macro's bit mask, through data1p)";
  if p.on_entries < 1 || p.on_entries > 4 then bad "on_entries %d (1..4)" p.on_entries;
  if p.cond_stamps < 0 || p.cond_stamps > 4 || p.cond_filters < 0 || p.cond_filters > 4 then bad "cond stamps / filters 0..4";
  p

let find n =
  (* "B-yield-hsnap": package B without those chip tokens (the package
     edit that drops an item, for its before / after) *)
  let n, drop = match String.split_on_char '-' n with n :: d -> (n, d) | [] -> (n, []) in
  match List.find_opt (fun p -> String.equal (String.lowercase_ascii p.name) (String.lowercase_ascii n)) all with
  | Some p ->
      List.iter (fun t -> if not (List.mem t p.hw) then invalid_arg (Printf.sprintf "CHIP_PKG=%s: %s has no token %s" n p.name t)) drop;
      if drop = [] then p else { p with hw = List.filter (fun t -> not (List.mem t drop)) p.hw }
  | None -> invalid_arg (Printf.sprintf "CHIP_PKG=%s: no such package (%s)" n (String.concat ", " (List.map (fun p -> p.name) all)))

(* the package of this process *)
(* CHIP_HW="-tok +tok ..." edits the package's hw tokens (an area
   measurement of one item, a GDS run without it); unset: the package's *)
let edit_hw p =
  match Sys.getenv_opt "CHIP_HW" with
  | None | Some "" -> p
  | Some s ->
      let hw =
        List.fold_left
          (fun hw w ->
            let n = String.length w in
            if n < 2 then hw
            else
              let t = String.sub w 1 (n - 1) in
              match w.[0] with
              | '+' -> if List.mem t hw then hw else hw @ [ t ]
              | '-' -> List.filter (fun x -> x <> t) hw
              | _ -> invalid_arg ("CHIP_HW: " ^ w ^ " (+tok or -tok)"))
          p.hw (String.split_on_char ' ' s)
      in
      { p with hw }

let current =
  check (edit_hw (match Sys.getenv_opt "CHIP_PKG" with None | Some "" -> c | Some n -> find n))

let is_default = current == default || current.name = "default"

(* the slot table entries a program's threads may use: a 1P package
   keeps one empty for the host (bchip.ml, "1P"), unless it has "yield"
   (a blocked thread request leaves the port to the host): then all 8,
   and the image builder shows a free data SRAM cycle in every 8
   (barrel_image.ml, [free_cycle]) or keeps the entry empty after all;
   the checker, the fit table and the image builder read this *)
let slot_entries p = match p.data_sram with One_port when not (has p "yield") -> 7 | One_port | Two_port -> 8

(* bits of a port number in the mux selects *)
let port_bits p = let rec go b = if 1 lsl b >= p.ports + 1 then b else go (b + 1) in go 1

(* one line, for reports *)
let describe p =
  Printf.sprintf "%s: %d threads, %d ports%s, ~on %d, cond stamps %d filters %d, data SRAM %s%s" p.name p.threads p.ports
    (if p.mux then " (any-pin mux)" else " (port p on pin p)")
    p.on_entries p.cond_stamps p.cond_filters
    (match p.data_sram with Two_port -> "2P" | One_port -> "1P (host waits)")
    (if p.hw = [] then "" else ", hw " ^ String.concat " " p.hw)

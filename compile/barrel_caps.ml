(* Target capabilities beyond the version-5 chip (hw/src/bchip.ml): the
   compiler side of the hardware asks (docs/flow.md section 4, "hardware
   asks"; docs/studies/freeze.md). A package's hw tokens (hw/pkg/pkg.ml,
   Bisa version 6) give the chip three of them: cursor -> rewind, bytes
   -> bytes, thresh -> thresh (package C); there the images use them and
   load. Elsewhere they are off, so those images are unchanged;
   JS_BARREL_CAPS=copy,rewind,bytes,thresh (or all) turns them on for a
   look at what the compiler would do with them. An image built with one
   the package lacks needs that hardware: it does not load on that chip,
   and the e2e is not meant to run with it.

   - copy (a copy path): a pin copy (Ir.copy: [pin] shows [from], inverted
     if asked, where no port drives [pin]) becomes an entry of a copy table
     in bchip's pin muxes instead of an image gap. [copy_table] checks and
     numbers the entries.
   - rewind (channel take / rewind): a send's stream from a host channel
     that the program can cut (an ~on of its machine, a monitored or
     arbitrated frame) must give the words it took back on the cut and
     remove them only when the frame ends (the DSL's takes, proto.mli
     Stream). [rewind_sites] finds those streams: per site its channel and
     what can cut it; each needs MARK before the stream, COMMIT at the
     frame's end and REWIND on the cut path (3 channel ops; bchan's pop
     is final today).
   - bytes (byte rings): a FIFO of w <= 8 bits takes a byte a ring entry
     whatever the code moves (bchan counts bytes; a thread POP or the host
     window gets the byte at the head), so ethernet's 1514-byte frame takes
     757 ring words without whole-word pairs (its odd first stream and
     run-time count rule out the pair POPs that pack today). The image
     builder sizes those rings at ceil(depth / 2) words and sets their
     bytes bit.
   - thresh (room thresholds): [has_room ch ~words:k], k a constant > 1,
     on a channel that is not packed: the channel's threshold flag
     (Bisa.src_thr; the image writes thr = (depth - k) * entries + 1, so
     the flag is "room >= k"), at most [Bisa.thr_channels] channels a
     board; else (and without it) as today, "not full". *)
open Protodsl

type t = { copy : bool; rewind : bool; bytes : bool; thresh : bool }

let none = { copy = false; rewind = false; bytes = false; thresh = false }

let of_string s =
  List.fold_left
    (fun c w ->
      match String.trim w with
      | "copy" -> { c with copy = true }
      | "rewind" -> { c with rewind = true }
      | "bytes" -> { c with bytes = true }
      | "thresh" -> { c with thresh = true }
      | "all" -> { copy = true; rewind = true; bytes = true; thresh = true }
      | "" | "none" -> c
      | x -> invalid_arg ("JS_BARREL_CAPS: unknown capability " ^ x ^ " (copy, rewind, bytes, thresh, all)"))
    none (String.split_on_char ',' s)

(* the package's (its hw tokens) *)
let of_pkg (p : Chip_pkg.Pkg.t) =
  let h = Chip_pkg.Pkg.has p in
  { copy = false; rewind = h "cursor"; bytes = h "bytes"; thresh = h "thresh" }

let chip = of_pkg Chip_pkg.Pkg.current

(* the package's, and what JS_BARREL_CAPS adds *)
let current () =
  let e = match Sys.getenv_opt "JS_BARREL_CAPS" with Some s -> of_string s | None -> none in
  { copy = e.copy || chip.copy; rewind = e.rewind || chip.rewind; bytes = e.bytes || chip.bytes; thresh = e.thresh || chip.thresh }

(* ---------------- copy ---------------- *)

let pin_index = function Ir.Ui k -> k | Uo k -> 8 + k | Uio k -> 16 + k
let pin_name = function Ir.Ui k -> Printf.sprintf "ui%d" k | Uo k -> Printf.sprintf "uo%d" k | Uio k -> Printf.sprintf "uio%d" k

(* the copy table: per entry (destination port, source pin, inverted,
   whether the source is a pin the program drives: then the source is that
   port's drive, not the synchronised input), or the reasons it cannot be
   built. The destination must be a port pin that can drive (uo0..6,
   uio); the source any port pin (ui0..4, uo0..6, uio). *)
let copy_table (p : Ir.program) =
  let driven x = List.exists (fun (i : Ir.instance) -> List.exists (fun ((q : Ir.pin), y) -> y = x && q.kind <> Ir.Input) i.pins) p.instances in
  let errs = ref [] in
  let tbl =
    List.filter_map
      (fun (c : Ir.copy) ->
        let dst = Js_asic.Bhost.port_of_phys (pin_index c.pin) and src = Js_asic.Bhost.port_of_phys (pin_index c.from) in
        match (c.pin, dst, src) with
        | Ir.Ui _, _, _ -> errs := Printf.sprintf "copy to %s: an input pin" (pin_name c.pin) :: !errs; None
        | _, None, _ -> errs := Printf.sprintf "copy to %s: the host SPI's pin" (pin_name c.pin) :: !errs; None
        | _, _, None -> errs := Printf.sprintf "copy from %s: the host SPI's pin" (pin_name c.from) :: !errs; None
        | _, Some d, Some s -> Some (d, s, c.inverted, driven c.from))
      p.copies
  in
  (tbl, List.rev !errs)

let show_copy (d, s, inv, drv) =
  Printf.sprintf "%s <- %s%s%s" (Trace.pin_name (Js_asic.Bhost.phys_of_port d)) (if inv then "~" else "") (Trace.pin_name (Js_asic.Bhost.phys_of_port s)) (if drv then " (its drive)" else "")

(* ---------------- rewind ---------------- *)

(* the host channels a send's items stream from *)
let rec streams acc = function
  | Ir.Stream { ch; _ } when not ch.Ir.to_host -> ch :: acc
  | Ir.Expect (_, l) | Crc { over = l; _ } | By_receiver l -> List.fold_left streams acc l
  | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> List.fold_left streams acc (over @ Option.value else_ ~default:[])
  | Monitored { over; else_ } -> List.fold_left streams acc (over @ else_)
  | Arbitration { over; _ } -> List.fold_left streams acc over
  | Branch (_, a, b) -> List.fold_left streams acc (a @ b)
  | _ -> acc

let stream_chans (items : Ir.node list) = List.sort_uniq (fun (a : Ir.channel) b -> compare a.chan_id b.chan_id) (List.fold_left streams [] items)

(* the streams of host channels inside sends a cut can stop: per instance,
   (channel, what cuts it) *)
let rewind_chans (i : Ir.instance) =
  let out = ref [] in
  let add _ (ch : Ir.channel) why = if not (List.exists (fun ((c : Ir.channel), w) -> c.chan_id = ch.chan_id && w = why) !out) then out := (ch, why) :: !out in
  let rec walk inst cut = function
    | Ir.Send (_, items) ->
        let own = List.exists (function Ir.Monitored _ -> true | Ir.Arbitration _ -> true | _ -> false) items in
        List.iter
          (fun ch -> match (cut, own) with Some why, _ -> add inst ch why | None, true -> add inst ch "a monitored / arbitrated frame" | None, false -> ())
          (List.fold_left streams [] items)
    | Ir.Machine { states; on; _ } ->
        let cut = if on <> [] then Some (Printf.sprintf "%d ~on" (List.length on)) else cut in
        List.iter (fun (_, body) -> List.iter (walk inst cut) body) states
    | Branch (_, a, b) -> List.iter (walk inst cut) (a @ b)
    | Wait (_, _, _, steps) -> List.iter (walk inst cut) steps
    | Receive (_, _, items) -> List.iter (walk inst cut) items
    | _ -> ()
  in
  List.iter (fun (t : Ir.transaction) -> List.iter (walk i.i_name None) t.body) i.process.transactions;
  List.rev !out

(* the same over a program: (instance, channel name, what cuts it) *)
let rewind_sites (p : Ir.program) =
  List.concat_map (fun (i : Ir.instance) -> List.map (fun ((c : Ir.channel), why) -> (i.i_name, c.chan_name, why)) (rewind_chans i)) p.instances

(* ---------------- what an image built with them asks ---------------- *)

(* the asks of a program at these capabilities (empty with none): one
   line each, for the fit report *)
let asks caps (p : Ir.program) =
  (if caps.copy && p.copies <> [] then
     let tbl, errs = copy_table p in
     [ Printf.sprintf "copy path: %d entr%s (%s)%s" (List.length tbl) (if List.length tbl = 1 then "y" else "ies") (String.concat ", " (List.map show_copy tbl)) (if errs = [] then "" else "; refused: " ^ String.concat "; " errs) ]
   else [])
  @
  if caps.rewind && not chip.rewind then
    List.map (fun (i, ch, why) -> Printf.sprintf "rewind: %s.%s (MARK before the stream, COMMIT at the frame's end, REWIND on the cut: %s)" i ch why) (rewind_sites p)
  else []

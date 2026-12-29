(* The barrel target (jsc -target barrel): every instance of
   a program lowered (Barrel_lower), laid out as ISA A
   (Barrel_code), each word checked to encode and decode the same
   (hw/src/bisa.ml), and each transfer's slots found (Barrel_time). Then
   per board and per combo: threads, slots, ports and program bits against
   the program SRAM sizes. *)
open Protodsl
module B = Js_asic.Bisa
module L = Barrel_lower
module Tm = Barrel_time

(* ops by identity (the lowering's tables: construct, timed) *)
module PH = Hashtbl.Make (struct
  type t = B.op

  let equal = ( == )
  let hash = Hashtbl.hash
end)


type inst = {
  board : string;
  name : string;
  process : string;
  lowered : L.result option;
  error : string option;
  a_words : int;
  slots_a : int option;
  alone_a : int option; (* ISA A, each transfer alone (no junction): what an image runs with when slots_a is None *)
  hot_a : Tm.xresult option; (* the transfer that needs the most slots *)
  roundtrip : string list; (* words that do not decode to themselves *)
}

let bits n = n * B.a_bits
let words i = i.a_words
let slots i = i.slots_a

(* the binding transfer: the most slots, then the most work per bit *)
let worst (rs : Tm.xresult list) =
  List.fold_left
    (fun acc (r : Tm.xresult) ->
      match acc with
      | None -> Some r
      | Some (a : Tm.xresult) ->
          let k = function None -> 99 | Some s -> s in
          if k r.slots > k a.slots || (k r.slots = k a.slots && r.ops_bit *. float a.x.x_p > a.ops_bit *. float r.x.x_p) then Some r else acc)
    None rs

let roundtrip_a (ops : B.op array) =
  Array.to_list ops
  |> List.filter_map (fun o ->
         match B.encode_a o with
         | exception Invalid_argument m -> Some (B.show o ^ ": " ^ m)
         | w -> if B.encode_a (B.decode_a w) <> w then Some (B.show o) else None)

let max_promote = 6

(* a CRC configuration's width > 16 (Barrel_check's ~crc_wide) *)
let crc_wide_of (r : L.result) i = match List.nth_opt r.polys i with Some (w, _) -> w > 16 | None -> false

(* a lowering's cost: the slots ISA A needs (9: more than 8), then the slots its transfers need alone, then its A words *)
let score (r : L.result) =
  let rs = List.map Tm.analyse r.xfers in
  let need f = List.fold_left (fun acc (x : Tm.xresult) -> match f x with Some s -> max acc s | None -> 9) 1 rs in
  (* then the transfers alone: the better lowering when junctions miss in both *)
  (need (fun x -> x.slots), need (fun x -> x.slots_alone), List.length (Barrel_code.ops_of r.code))

(* Which var words live in registers: greedy over the most used, a word
   kept if the program still lowers and its (slots, words) gets better (a
   promoted word has no page home, so the host cannot read it: none
   without a gain); against the old rule (the [max_promote] most used that
   lower). *)
let promotion_search inst =
  let try_ chosen =
    match L.lower ~chosen inst with
    | r -> Some r
    | exception L.Out_of_regs m ->
        if Sys.getenv_opt "BPROMO" <> None then prerr_endline (inst.i_name ^ ": " ^ m);
        None
  in
  let rec go k =
    match L.lower ~promote:k inst with
    | r -> Ok r
    | exception L.Out_of_regs m -> if k > 0 then go (k - 1) else Error ("registers: " ^ m)
    | exception Target.Unsupported m -> Error m
  in
  match go max_promote with
  | Error m -> Error m
  | Ok old ->
      let cands = List.filteri (fun i _ -> i < 16) (L.candidates inst) in
      let best = ref (match try_ [] with Some r -> r | None -> old) in
      let chosen = ref [] in
      List.iter
        (fun c ->
          if List.length !chosen < 7 then
            match try_ (!chosen @ [ c ]) with
            | Some r when score r < score !best ->
                best := r;
                chosen := !chosen @ [ c ]
            | _ -> ())
        cands;
      Ok (if score old < score !best then old else !best)

(* the outliner over the chosen lowering (Barrel_outline), off the timed paths *)
let outline (r : L.result) =
  if not !L.optimize then r
  else
    let orig = PH.create 256 and tset = PH.create 1024 in
    List.iter (fun (n, o) -> PH.replace orig n o) r.origin;
    List.iter (fun o -> PH.replace tset o ()) r.timed_ops;
    let timed o = PH.mem tset (match PH.find_opt orig o with Some x -> x | None -> o) in
    { r with code = Barrel_code.optimize ~keep:(List.map snd r.entries) (Barrel_outline.run ~timed r.code) }

let rec compile_instance board (inst : Ir.instance) =
  (* the cursor token: an instance whose code with the cursor ops does not
     fit the program SRAM and fits without them is compiled without (its
     cuts keep the words taken, as on a chip without the token) *)
  let r = compile_instance1 board inst in
  match r.lowered with
  | Some l when l.layout.cursor <> [] && r.a_words > 1 lsl Js_asic.Barrel.prog_abits && not !L.no_cursor ->
      let o = !L.no_cursor in
      L.no_cursor := true;
      let r' = Fun.protect ~finally:(fun () -> L.no_cursor := o) (fun () -> compile_instance board inst) in
      if r'.error = None && r'.a_words < r.a_words then r' else r
  | _ -> r

and compile_instance1 board (inst : Ir.instance) =
  (* both temp orders (Barrel_lower.lowest_first), each promotion-searched
     and outlined: the better *)
  let with_order lo =
    let o = !L.lowest_first in
    L.lowest_first := lo;
    Fun.protect ~finally:(fun () -> L.lowest_first := o) (fun () -> Result.map outline (promotion_search inst))
  in
  let best =
    match (with_order false, with_order true) with
    | Ok a, Ok b -> Ok (if score b < score a then b else a)
    | Ok a, Error _ | Error _, Ok a -> Ok a
    | (Error _ as e), Error _ -> e
  in
  match best with
  | Error m ->
      { board; name = inst.i_name; process = inst.process.p_name; lowered = None; error = Some m; a_words = 0; slots_a = None; alone_a = None; hot_a = None;
        roundtrip = [] }
  | Ok r ->
      let la = Barrel_code.layout_a r.code in
      let ra = List.map Tm.analyse r.xfers in
      let need rs = List.fold_left (fun acc (x : Tm.xresult) -> match (acc, x.slots) with Some a, Some s -> Some (max a s) | _ -> None) (Some 1) rs in
      (* lx-timing: the anchors' and min_gap checks (Barrel_model: from the IR) *)
      let aslots = match Protodsl.Barrel_model.build inst.i_name inst.process with b -> b.b_aslots | exception _ -> 1 in
      let need rs = match need rs with Some s when aslots <= 8 -> Some (max s aslots) | _ -> None in
      (* /lx-timing *)
      {
        board;
        name = inst.i_name;
        process = inst.process.p_name;
        lowered = Some r;
        error = None;
        a_words = Array.length la.a_ops;
        slots_a = need ra;
        alone_a = List.fold_left (fun acc (x : Tm.xresult) -> match (acc, x.slots_alone) with Some a, Some s -> Some (max a s) | _ -> None) (Some 1) ra;
        hot_a = worst ra;
        roundtrip = roundtrip_a la.a_ops;
      }

let compile_program board (p : Ir.program) =
  (* r4-usbfs: the pin copies (a pair port drives an inverted one) *)
  L.copies := p.copies;
  (* F2: with the pin mux, the line features go to the program's first
     line-coded pins, as many as ports have them (Barrel_lower.line_pins) *)
  let cands = List.concat_map L.line_candidates p.instances in
  let cands = List.fold_left (fun acc k -> if List.mem k acc then acc else acc @ [ k ]) [] cands in
  let n = L.line_ports () in
  L.line_pins := (if Js_asic.Bchip.mux_mode && List.length cands > n then Some (List.filteri (fun i _ -> i < n) cands) else None);
  Fun.protect ~finally:(fun () -> L.copies := []; L.eop_latch := None; L.line_pins := None) (fun () -> List.map (fun i -> L.eop_latch := None; compile_instance board i) p.instances)

(* r4-h3fix: the checker's words over the SRAM: the compiled count *)
(* r4-fuzzfix (fuzz D10): and its slots (the image's check, fit_problems);
   one compile an instance for both (the last few, by the instance) *)
let checked : (Ir.instance * inst option) list ref = ref []

let checker_compile (i : Ir.instance) =
  match List.assq_opt i !checked with
  | Some r -> r
  | None ->
      let r = match compile_instance "checker" i with { error = None; _ } as c -> Some c | _ -> None | exception _ -> None in
      checked := (i, r) :: List.filteri (fun k _ -> k < 15) !checked;
      r

let () =
  Protodsl.Proto.Barrel.compiled_words := Some (fun inst -> Option.map (fun c -> c.a_words) (checker_compile inst));
  Protodsl.Proto.Barrel.compiled_slots := Some (fun inst -> Option.map (fun c -> c.slots_a) (checker_compile inst))
(* /r4-h3fix *)

(* ---------------- Fit ---------------- *)

let ports i = match i.lowered with Some r -> r.ports | None -> 0
let clocks i = match i.lowered with Some r -> r.clocks | None -> 0
let nets i = match i.lowered with Some r -> r.nets | None -> 0

(* an instance alone: slots <= 8, ports <= 8, ~on <= 4, watches <= 8 *)
let fit_problems i =
  match i.lowered with
  | None -> [ "not compiled" ]
  | Some r ->
      (match slots i with
      | None -> (
          match i.hot_a with
          | Some h when h.x.x_mode = L.Tours -> [ "slots > 8 (our clock: runs, below top speed)" ]
          | Some h when h.slots_alone <> None -> [ "slots > 8 (between transfers)" ]
          | _ -> [ "slots > 8" ])
      | Some _ -> [])
      @ (if r.ports > B.ports then [ "ports" ] else [])
      @ (if r.nets > 4 then [ Printf.sprintf "nets %d > 4" r.nets ] else [])
      @ (if r.ons > Js_asic.Barrel.on_entries then [ Printf.sprintf "~on %d > %d" r.ons Js_asic.Barrel.on_entries ] else [])
      @ (if r.watches > 8 then [ Printf.sprintf "condition entries %d > 8" r.watches ] else [])
      @ (if r.lows > 4 then [ Printf.sprintf "condition entries with a counter or a net %d > 4" r.lows ] else [])
      @ (if r.sflags > 8 then [ "soft flags" ] else [])
      @ if i.roundtrip <> [] then [ "encoding" ] else []

let sram_sizes = [ (512, 32); (1024, 32); (2048, 32) ]

type group = { g_name : string; members : inst list }

(* The image's copy rule (barrel_image.ml), the one definition: two
   instances share one copy of the code only when the code is the same op
   for op (the same process lowered at the same pins: port numbers are in
   the code), with the same LDX tables, and it has no host channels,
   condition entries or soft flags (the image gives each copy its own: they
   are in the code too). [code_key i] is None for an instance that needs its
   own copy, else the key equal instances share. *)
let code_key (i : inst) =
  match i.lowered with
  | Some r when r.L.layout.chans = [] && r.layout.conds = [] && r.layout.flags = 0 -> Some (i.process, (Barrel_code.layout_a r.code).a_ops, r.layout.tables)
  | _ -> None

(* program bits: one copy per instance, but one for the instances that
   share code ([code_key]); data is page-relative *)
let program_bits (g : group) =
  let seen = Hashtbl.create 8 in
  List.fold_left
    (fun s i ->
      match code_key i with
      | Some k when Hashtbl.mem seen k -> s
      | k ->
          Option.iter (fun k -> Hashtbl.replace seen k ()) k;
          s + bits (words i))
    0 g.members

let group_slots g = List.fold_left (fun acc i -> match (acc, slots i) with Some a, Some s -> Some (a + s) | _ -> None) (Some 0) g.members

(* The condition entries a group of threads takes chip-wide, as
   barrel_image.ml allocates them (equal entries no thread owns are
   shared; soft flags are each thread's): (entries, of those in 0-3,
   soft flags). *)
let group_conds (members : inst list) =
  let cents = ref [] and flags = ref 0 in
  List.iter
    (fun i ->
      match i.lowered with
      | None -> ()
      | Some r ->
          let lay = r.L.layout in
          let f0 = !flags in
          flags := !flags + lay.flags;
          let emap = Array.make (List.length lay.conds) 0 in
          List.iteri
            (fun k (c : Barrel_layout.cond) ->
              let src : Barrel_layout.csrc -> _ = function Cpin p -> `P p | Cflag j -> `F (f0 + j) | Cent j -> `E emap.(j) | Czero -> `Z in
              let key = (src c.a, src c.b, c.lut, c.held, c.thr, c.ts) in
              let rec find j = function [] -> None | (k', _, o) :: rest -> if k' = key && (not o) && not c.owned then Some j else find (j + 1) rest in
              emap.(k) <-
                (match find 0 !cents with
                | Some j ->
                    cents := List.mapi (fun j' (k', l, o) -> if j' = j then (k', l || c.low, o) else (k', l, o)) !cents;
                    j
                | None ->
                    cents := !cents @ [ (key, c.low, c.owned) ];
                    List.length !cents - 1))
            lay.conds)
    members;
  (List.length !cents, List.length (List.filter (fun (_, l, _) -> l) !cents), !flags)

let group_fit g =
  let th = List.length g.members in
  let sl = group_slots g in
  let po = List.fold_left (fun s i -> s + ports i) 0 g.members in
  let ck = List.fold_left (fun s i -> s + nets i) 0 g.members in
  let probs =
    (if th > Js_asic.Barrel.threads then [ Printf.sprintf "threads %d" th ] else [])
    @ (match sl with None -> [ "a thread > 8 slots" ] | Some s when s > Chip_pkg.Pkg.slot_entries Chip_pkg.Pkg.current -> [ Printf.sprintf "slots %d" s ] | _ -> [])
    @ (if po > B.ports then [ Printf.sprintf "ports %d" po ] else [])
    @ (if ck > 4 then [ Printf.sprintf "nets %d" ck ] else [])
    (* the condition unit is the chip's *)
    @ (let ne, nl, nf = group_conds g.members in
       let over what n lim = if n > lim then [ Printf.sprintf "%s %d > %d" what n lim ] else [] in
       over "condition entries" ne 8 @ over "condition entries with a counter or a net" nl 4 @ over "soft flags" nf 8)
    @ List.concat_map (fun i -> List.map (fun p -> i.name ^ ": " ^ p) (List.filter (fun p -> not (String.starts_with ~prefix:"slots > 8" p)) (fit_problems i))) g.members
  in
  (th, sl, po, ck, probs)

(* The study's combos (section 4, after 0ce374dd), as boards' instances. *)
let combos : (string * (string * string list) list) list =
  let all b = (b, []) in
  let only b l = (b, l) in
  [
    ("jtag + uart x2 + 4 dshot", [ all "jtag"; all "uart"; all "dshot" ]);
    ("4 dshot_bidir", [ all "dshot_bidir" ]);
    ("8 uart tx", List.init 8 (fun _ -> only "uart" [ "transmitter" ]));
    ("8 dshot", [ all "dshot"; all "dshot" ]);
    ("eth + can + uart x2 + i2c", [ all "ethernet"; only "probe_and_can" [ "can_node" ]; all "uart"; only "i2c_pair" [ "i2c_node#1" ] ]);
    ("swd + can + usb + dmx x2", [ all "probe_and_can"; all "usb_ls"; all "dmx512" ]);
    ("i2s_slave + can_fd + usb + ws2812 x2", [ all "i2s_slave"; all "can_fd"; all "usb_ls"; all "ws2812" ]);
    ("8 x can", List.init 8 (fun _ -> only "probe_and_can" [ "can_node" ]));
    ("8 x usb", List.init 8 (fun _ -> all "usb_ls"));
    ( "qspi + 8 slow",
      [ all "qspi"; all "uart"; all "i2c_pair"; all "onewire"; all "ps2"; all "ir_nec" ] );
    ("sd + uart x2 + i2c x2 + onewire + ps2 + ir x2", [ all "sd"; all "uart"; all "i2c_pair"; all "onewire"; all "ps2"; all "ir_nec" ]);
    ("spi x2 + i2c x2 + ws2812 x2 + 4 dshot", [ all "spi_pair"; all "i2c_pair"; all "ws2812"; all "dshot" ]);
    ( "eth + 8 others",
      [ all "ethernet"; only "probe_and_can" [ "can_node" ]; only "probe_and_can" [ "swd_host" ]; all "usb_ls"; all "dmx512"; all "ws2812"; all "jtag" ] );
  ]

let combo_groups (insts : inst list) =
  List.map
    (fun (name, parts) ->
      let members =
        List.concat_map
          (fun (b, only) ->
            List.filter (fun i -> i.board = b && (only = [] || List.mem i.name only)) insts)
          parts
      in
      { g_name = name; members })
    combos

let board_groups (insts : inst list) =
  let names = List.sort_uniq compare (List.map (fun i -> i.board) insts) in
  let order = List.filter (fun b -> List.mem b names) (List.map (fun i -> i.board) insts) |> List.fold_left (fun acc b -> if List.mem b acc then acc else acc @ [ b ]) [] in
  List.map (fun b -> { g_name = b; members = List.filter (fun i -> i.board = b) insts }) order

(* ---------------- Report ---------------- *)

let pr = Printf.printf
let so = function None -> ">8" | Some s -> string_of_int s

let line_name (x : L.xfer) = match x.x_mode with L.Tperiod -> "period" | Tours -> "our clock" | Ttheirs -> "their clock" | Tsoft -> "pulses"

let hot_cols i =
  match i.hot_a with
  | None -> ("-", "-", "-", "-")
  | Some h ->
      let k = match h.slots with Some k -> k | None -> 8 in
      let g = Tm.gap k in
      ( Printf.sprintf "%.2f" h.ops_bit,
        Printf.sprintf "%.1f" (8. *. h.ops_bit),
        Printf.sprintf "%d/%d" (h.win_bits * h.x.x_p) ((h.win_ops * g) + Tm.pipe),
        Printf.sprintf "P=%d %s" h.x.x_p (line_name h.x) )

let instance_table insts =
  pr "--- ISA A: per instance (program words, bits; the hottest transfer: ops per bit time and per byte, cycles available/needed over its >=32-bit window at the slots found)\n";
  pr "%-14s %-20s %6s %7s %5s %7s %7s %13s %-18s %s\n" "board" "instance" "words" "bits" "slots" "op/bit" "op/byte" "avail/need" "line" "fit";
  List.iter
    (fun i ->
      match i.error with
      | Some m -> pr "%-14s %-20s NOT COMPILED: %s\n" i.board i.name m
      | None ->
          let a, b, c, d = hot_cols i in
          let probs = fit_problems i in
          pr "%-14s %-20s %6d %7d %5s %7s %7s %13s %-18s %s\n" i.board i.name (words i) (bits (words i)) (so (slots i)) a b c d
            (if probs = [] then "yes" else String.concat ", " probs))
    insts

let group_table title groups =
  let sizes = sram_sizes in
  pr "--- ISA A: %s (program bits, one copy per process; SRAM %s)\n" title (String.concat ", " (List.map (fun (d, w) -> Printf.sprintf "%dx%d" d w) sizes));
  pr "%-42s %3s %5s %3s %3s %8s %s  %s\n" "" "thr" "slots" "prt" "clk" "bits" (String.concat " " (List.map (fun (d, w) -> Printf.sprintf "%9s" (Printf.sprintf "%dx%d" d w)) sizes)) "fit (resources)";
  List.iter
    (fun g ->
      let th, sl, po, ck, probs = group_fit g in
      let pb = program_bits g in
      pr "%-42s %3d %5s %3d %3d %8d %s  %s\n" g.g_name th (so sl) po ck pb
        (String.concat " " (List.map (fun (d, w) -> Printf.sprintf "%9s" (if pb <= d * w then "yes" else "no")) sizes))
        (if probs = [] then "yes" else String.concat "; " probs))
    groups

(* ---------------- Where the words go ---------------- *)

(* the A words of an instance by the construct that emitted them; with
   the words that are data-page loads and stores, LDI constants and
   branches / jumps *)
let category (r : L.result) =
  let orig = PH.create 256 and attr = PH.create 1024 in
  List.iter (fun (n, o) -> PH.replace orig n o) r.origin;
  List.iter (fun (o, c) -> PH.replace attr o c) r.attr;
  fun (o : B.op) ->
    let o0 = match PH.find_opt orig o with Some x -> x | None -> o in
    match PH.find_opt attr o0 with Some c -> c | None -> if B.jumps o then "branches and jumps" else "other"

let breakdown (r : L.result) =
  let cat = category r in
  let tbl = Hashtbl.create 16 in
  let add c = Hashtbl.replace tbl c (1 + Option.value ~default:0 (Hashtbl.find_opt tbl c)) in
  let ld = ref 0 and ldi = ref 0 and ctl = ref 0 in
  List.iter
    (fun (o : B.op) ->
      (match o with Ld _ | St _ -> incr ld | Ldi _ -> incr ldi | B _ | Bi _ | Jmp _ -> incr ctl | _ -> ());
      add (cat o))
    (Barrel_code.ops_of r.code);
  let l = Hashtbl.fold (fun c n acc -> (c, n) :: acc) tbl [] |> List.sort (fun (_, a) (_, b) -> compare b a) in
  (l, !ld, !ldi, !ctl)

let details i =
  match i.lowered with
  | None -> ()
  | Some r ->
      pr "%s %s (%s): %d words; ports %d, nets %d, watches %d, soft flags %d, ~on %d, page %d words, tables %d, promoted %d, CRC polys %d\n" i.board i.name "A"
        (words i) r.ports r.nets r.watches r.sflags r.ons r.page r.tables r.promoted (List.length r.polys);
      List.iter (fun m -> pr "    ISSUE %s\n" m) r.issues;
      List.iteri
        (fun n (x : L.xfer) ->
          let a = Tm.analyse x in
          let evs = Tm.group_soft ~flush:(Tm.cost x.x_flush) ~first:x.x_soft_first (Tm.flat (List.rev x.x_trace)) in
          pr "    transfer %d: %s %s P=%d sample %d: slots %s; at 1 slot: %s%s; events:" n (line_name x) (if x.x_recv then "receive" else "send") x.x_p x.x_sample (so a.slots)
            (if a.why1 = "" then "ok" else a.why1) (if a.pause1 > 0 then Printf.sprintf " (pause %d)" a.pause1 else "");
          List.iteri (fun j (e : Tm.fev) -> if j < 40 then pr " %s%d/%d" (Tm.ev_name e.k) e.bits e.c) evs;
          pr "\n";
          if a.slots = None then pr "      at 8 slots: %s; alone: slots %s\n" (if a.why8 = "" then "ok" else a.why8) (so a.slots_alone);
          List.iter
            (fun ((x0 : L.xfer), gap) ->
              let n0 = match List.find_index (fun y -> y == x0) r.xfers with Some j -> j | None -> -1 in
              let ops = List.length (List.filter (function L.Gop _ -> true | L.Ghold _ | L.Gdue _ -> false) gap) in
              let holds = List.filter_map (function L.Ghold d -> Some (string_of_int d) | L.Gdue d -> Some ("+" ^ string_of_int d) | L.Gop _ -> None) gap in
              pr "      after transfer %d (same port): %d ops between%s\n" n0 ops (if holds = [] then "" else ", holds " ^ String.concat "," holds))
            x.x_from)
        r.xfers;
      List.iter (fun m -> pr "    ENCODING %s\n" m) i.roundtrip

let listing i =
  match i.lowered with
  | None -> ()
  | Some r ->
      let la = Barrel_code.layout_a r.code in
      let cat = category r in
      Array.iteri (fun k o -> pr "    %4d %08x %-32s %s\n" k (B.encode_a o) (B.show o) (cat o)) la.a_ops

let where_table insts =
  pr "--- ISA A: where the words go (one copy per process; by the construct that emitted them; then the words that are data-page LD/ST, LDI and branches)\n";
  let seen = Hashtbl.create 8 in
  List.iter
    (fun i ->
      match i.lowered with
      | Some r when not (Hashtbl.mem seen i.process) ->
          Hashtbl.replace seen i.process ();
          let l, ld, ldi, ctl = breakdown r in
          pr "%-18s %5d: %s; LD/ST %d, LDI %d, branch/jump %d\n" i.process i.a_words (String.concat ", " (List.map (fun (c, n) -> Printf.sprintf "%s %d" c n) l)) ld ldi ctl
      | _ -> ())
    insts

let report ?(words_of = []) ?(verbose = false) ?(where = false) insts =
  if where then where_table insts;
  instance_table insts;
  group_table "multi-process boards" (List.filter (fun g -> List.length g.members > 1) (board_groups insts));
  group_table "combos (the study's 13)" (combo_groups insts);
  List.iter (fun i -> if verbose && not (List.mem i.name words_of) then details i) insts;
  List.iter (fun i -> if List.mem i.name words_of then (details i; listing i)) insts

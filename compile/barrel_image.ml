(* The image builder: a board's (or combo's) compiled barrel instances
   (barrel.ml) into the chip's program image (hw/src/bhost.ml, version 2),
   with the check that it fits.

   One thread per instance, in the board's order. Code: one copy per
   process, laid out back to back from word 0 (ISA A, Bisa.encode_a), its
   branch targets relocated; a process whose instances use host channels
   gets one copy per instance (channel numbers are in the code). Per copy
   the code's channel indexes become chip channels (PUSH, POP, CHK and the
   channel event sources), its CRC table indexes the chip's (equal (width,
   poly) entries merged), its LDX table offsets the copy's own tables, and
   its condition entries (pseudo-ports 24-31, the level / fired sources,
   SFLG and CLR masks) and soft flags the image's, and its nets (PCFGI
   mode csel, extended rnet: net k = cond entry k < 4) with them.
   Condition entries: chip-wide (8, Cond_net), each thread's in its
   order; one that no thread owns (clears its fired bit or counter,
   writes its thr) is shared by threads with the same configuration;
   those with a counter or a net take 0-3. Their configuration is host
   writes in the image (Bhost: cond records), loaded before the threads
   start: no setup code. Soft flags: chip-wide, each thread's own. Port numbers are chip ports already
   (one port per pin, Bisa.port_of_pin). Clock-out: each data port that
   drives a clock pin gets a clock net, and the clock pin's driver takes
   it. Boot: a program after the threads' code that sets every port's
   idle level (and clock-out's clock idle) before cycle 0. Data SRAM: the pages from word 0 (16-word pages, each thread
   ceil(page/16) of them, zeroed), then the LDX tables, then the channel
   rings (a FIFO of w <= 8 bits whose code moves pairs is packed: two
   values a ring word; otherwise one value per 16 bits of w). Slot table:
   each thread its slot count (the compiler's, ISA A), spread over the 8
   entries.

   [problems]: what makes the image unloadable (program or data SRAM
   overflow, threads, slot entries, channels, CRC entries, a pin on the
   host SPI, a word that does not encode). [gaps] (in the image): what the
   chip v1 cannot take yet (Bhost section 3). *)
open Protodsl
module B = Js_asic.Bisa
module H = Js_asic.Bhost
module L = Barrel_lower
module Lay = Barrel_layout

type built = { image : H.image; problems : string list; words : int; data_words : int; slots_used : int }

let prog_words = 1 lsl Js_asic.Barrel.prog_abits
let data_words = Js_asic.Bchip.data_words
let max_threads = 8
let max_chans = Js_asic.Bchan.channels
let max_polys = 4

(* every reg the process names: (kind, name, id, width) *)
let regs_of (p : Ir.process) =
  let tbl = Hashtbl.create 16 in
  Target.process_nodes p (fun n ->
      List.iter
        (Target.iter_expr (fun (x : Ir.expr) ->
             match x.e with Reg (k, name, id) -> if not (Hashtbl.mem tbl id) then Hashtbl.replace tbl id (k, name, x.width) | _ -> ()))
        (Target.node_exprs n));
  Hashtbl.fold (fun id (k, n, w) acc -> (k, n, id, w) :: acc) tbl [] |> List.sort compare

let chans_of (p : Ir.process) =
  let tbl = Hashtbl.create 8 in
  Target.process_nodes p (fun n ->
      match n with
      | Pop (c, _) | Push (c, _) | Stream { ch = c; _ } -> Hashtbl.replace tbl c.chan_id c
      | _ -> ());
  Target.process_nodes p (fun n -> List.iter (Target.iter_expr (fun (x : Ir.expr) -> match x.e with Has_data (c, _) | Has_room (c, _) -> Hashtbl.replace tbl c.chan_id c | _ -> ())) (Target.node_exprs n));
  tbl

(* the chip slot table: thread t gets [k] entries, spread (largest first) *)
let slot_table (want : (int * int) list) =
  let tbl = Array.make 8 (-1) in
  let free () = List.filter (fun i -> tbl.(i) < 0) (List.init 8 Fun.id) in
  List.iter
    (fun (t, k) ->
      let k = max 1 (min 8 k) in
      for j = 0 to k - 1 do
        match free () with
        | [] -> ()
        | l ->
            (* the free entry closest (cyclically) to the ideal position *)
            let ideal = j * 8 / k in
            let d i = min (abs (i - ideal)) (8 - abs (i - ideal)) in
            let best = List.fold_left (fun b i -> if d i < d b then i else b) (List.hd l) l in
            tbl.(best) <- t
      done)
    (List.sort (fun (_, a) (_, b) -> compare b a) want);
  tbl

(* the channel event sources (Bisa.src_chan): has data 24..31, has room 56..63 *)
let chan_src s = if s >= 24 && s < 32 then Some (s - 24, 24) else if s >= 56 && s < 64 then Some (s - 56, 56) else None
let pm_ck = Barrel_lower.Pm.ck
let x_rnet = Barrel_lower.Pm.x_rnet

let build ~board (members : (Ir.instance * Barrel.inst) list) ~(copies : Ir.copy list) =
  let problems = ref [] and gaps = ref [] in
  let problem fmt = Printf.ksprintf (fun s -> if not (List.mem s !problems) then problems := !problems @ [ s ]) fmt in
  let gap fmt = Printf.ksprintf (fun s -> if not (List.mem s !gaps) then gaps := !gaps @ [ s ]) fmt in
  if List.length members > max_threads then problem "threads %d > %d" (List.length members) max_threads;
  if copies <> [] then gap "copies: %d pin copies (bchip has no copy path)" (List.length copies);
  let polys = ref [] in
  let poly_of wp =
    let rec ix i = function [] -> None | x :: r -> if x = wp then Some i else ix (i + 1) r in
    match ix 0 !polys with
    | Some i -> i
    | None ->
        polys := !polys @ [ wp ];
        let i = List.length !polys - 1 in
        if i >= max_polys then problem "CRC table entries %d > %d" (i + 1) max_polys;
        i
  in
  let next_ch = ref 0 in
  (* condition entries: (key, low, owned), in allocation order (a
     position; numbers after all threads: [cond_num]) *)
  let cents = ref [] and cflags = ref 0 in
  let cond_fix = ref [] (* (base, length, local entry -> position, local flag -> chip flag, local net -> local entry) *) in
  let cond_pos (c : Lay.cond) key =
    let rec find i = function
      | [] -> None
      | (k, _, owned) :: r -> if k = key && (not owned) && not c.owned then Some i else find (i + 1) r
    in
    match find 0 !cents with
    | Some i ->
        cents := List.mapi (fun j (k, l, o) -> if j = i then (k, l || c.low, o) else (k, l, o)) !cents;
        i
    | None ->
        cents := !cents @ [ (key, c.low, c.owned) ];
        List.length !cents - 1
  in
  (* clock nets (data ports driving a clock pin) and pin drivers *)
  let cknets = ref [] and pindrv = ref [] in
  let ck_of dp =
    match List.find_index (( = ) dp) !cknets with
    | Some k -> k
    | None ->
        cknets := !cknets @ [ dp ];
        let k = List.length !cknets - 1 in
        if k >= Js_asic.Bchip.ck_nets then problem "clock nets %d > %d" (k + 1) Js_asic.Bchip.ck_nets;
        k land 3
  in
  let boot = ref [] (* (port, mode idle bits, co ext) *) in
  let chans = ref [] (* chip ch, Ir.channel *) in
  let code = ref [] (* reversed blocks *) and pc = ref 0 in
  let shared = Hashtbl.create 8 (* process -> (entries, chip chans) *) in
  let tables = ref [] (* (copy's table base placeholder id, words) *) and table_words = ref 0 in
  let table_fix = ref [] (* (pc of an LDX, offset into the table region) *) in
  let threads =
    List.mapi
      (fun tid ((ii : Ir.instance), (bi : Barrel.inst)) ->
        match bi.lowered with
        | None ->
            problem "%s: not compiled (%s)" bi.name (Option.value ~default:"?" bi.error);
            None
        | Some r ->
            let lay = r.layout in
            let pchans = chans_of ii.process in
            let has_chans = lay.chans <> [] in
            let key = bi.process in
            let entries, chmap =
              match Hashtbl.find_opt shared key with
              | Some x when (not has_chans) && lay.conds = [] -> x
              | _ ->
                  (* a new copy of the code *)
                  let chmap =
                    List.map
                      (fun id ->
                        let c = !next_ch in
                        incr next_ch;
                        (match Hashtbl.find_opt pchans id with Some ch -> chans := !chans @ [ (c, ch, tid) ] | None -> ());
                        c)
                      lay.chans
                  in
                  let la = Barrel_code.layout_a r.code in
                  let base = !pc in
                  let tbase = !table_words in
                  List.iter (fun (off, ws) -> tables := (tbase + off, ws) :: !tables) lay.tables;
                  table_words := !table_words + r.tables;
                  let crc_wide = Barrel.crc_wide_of r in
                  ignore crc_wide;
                  let ch c = match List.nth_opt chmap c with Some x -> x land 7 | None -> problem "%s: channel index %d unmapped" bi.name c; 0 in
                  let src s = match chan_src s with Some (c, b) -> b + ch c | None -> s in
                  (* the code's condition entries and soft flags -> the image's *)
                  let fmap = Array.init lay.flags (fun j -> !cflags + j) in
                  cflags := !cflags + lay.flags;
                  let emap = Array.make (List.length lay.conds) 0 in
                  List.iteri
                    (fun k (c : Lay.cond) ->
                      let src : Lay.csrc -> _ = function Cpin p -> `P p | Cflag j -> `F fmap.(j) | Cent j -> `E emap.(j) | Czero -> `Z in
                      emap.(k) <- cond_pos c (src c.a, src c.b, c.lut, c.held, c.thr))
                    lay.conds;
                  let reloc k (o : B.op) : B.op =
                    let o = Barrel_code.retarget (fun t -> t + base) o in
                    match o with
                    | Push x -> Push { x with ch = ch x.ch }
                    | Pop x -> Pop { x with ch = ch x.ch }
                    | Chk { ch = c } -> Chk { ch = ch c }
                    | Outc x -> Outc { x with ch = ch x.ch }
                    | Inc x -> Inc { x with ch = ch x.ch }
                    | Wait x -> Wait { x with src0 = src x.src0; src1 = src x.src1 }
                    | On x -> On { x with src = src x.src }
                    | Evt x -> Evt { x with src = src x.src }
                    | Crc x -> Crc { x with poly = (match List.nth_opt r.polys x.poly with Some wp -> poly_of wp land 3 | None -> x.poly) }
                    | Ldx x when x.off >= Lay.table_base ->
                        table_fix := (base + k, tbase + (x.off - Lay.table_base)) :: !table_fix;
                        Ldx x
                    | o -> o
                  in
                  let ops = Array.mapi reloc la.a_ops in
                  cond_fix := (base, Array.length ops, emap, fmap, Array.of_list lay.nets, bi.name) :: !cond_fix;
                  code := ops :: !code;
                  pc := !pc + Array.length ops;
                  let entries = List.map (fun (n, l) -> (n, base + Barrel_code.resolve la.a_label l)) r.entries in
                  let x = (entries, chmap) in
                  if not has_chans then Hashtbl.replace shared key x;
                  x
            in
            ignore chmap;
            let homes = lay.homes in
            let regs =
              List.map
                (fun (k, name, id, w) ->
                  let offs =
                    List.init (H.words_of_width w) (fun j ->
                        match List.assoc_opt (id, j) homes with Some (Lay.Page o) -> o | Some (Reg _) -> -2 | None -> -1)
                  in
                  { H.r_name = name; r_kind = (match k with Ir.Param -> H.Param | Result -> Result | Var -> Var); r_width = w; r_offs = offs })
                (regs_of ii.process)
            in
            (* the thread's line k -> its chip ports (one port per pin) *)
            let ports = List.mapi (fun k (tx, rx, ck) -> (k, List.filter (fun p -> p >= 0) (List.sort_uniq compare (tx @ rx @ Option.to_list ck)))) lay.ports in
            (* clock-out: the clock pin takes the data port's clock net. The
               pin driver is loaded by the host, not switched by the
               thread, so a clock pin that two lines' data ports clock
               (JTAG's tap and scan, QSPI's spi and quad) is a problem. *)
            List.iter
              (fun (cp, dp) ->
                if cp >= Js_asic.Bchip.drive_pins then problem "%s: clock pin %s cannot be driven" bi.name (Trace.pin_name (H.phys_of_port cp))
                else
                  let v = 4 + ck_of dp in
                  match List.assoc_opt cp !pindrv with
                  | Some v' when v' <> v -> problem "%s: clock pin %s driven by two ports" bi.name (Trace.pin_name (H.phys_of_port cp))
                  | Some _ -> ()
                  | None -> pindrv := !pindrv @ [ (cp, v) ])
              lay.co;
            List.iter (fun (p, m, x) -> if not (List.mem_assoc p !boot) then boot := !boot @ [ (p, (m, x)) ]) lay.boot;
            List.iter
              (fun ((_ : Ir.pin), ph) ->
                let i = match ph with Ir.Ui i -> i | Uo i -> 8 + i | Uio i -> 16 + i in
                if H.port_of_phys i = None then problem "%s: pin %s is the host SPI's" bi.name (Trace.pin_name i))
              ii.pins;
            let slots = match bi.slots_a with Some s -> s | None -> problem "%s: slots > 8" bi.name; 8 in
            Some (tid, ii, bi, r, entries, regs, ports, slots))
      members
  in
  let threads = List.filter_map Fun.id threads in
  if !next_ch > max_chans then problem "channels %d > %d" !next_ch max_chans;
  (* condition entries: those needing a counter or a net in 0-3 *)
  let ne = List.length !cents in
  let lows = List.filter (fun i -> let _, l, _ = List.nth !cents i in l) (List.init ne Fun.id) in
  let rest = List.filter (fun i -> not (List.mem i lows)) (List.init ne Fun.id) in
  if ne > Cond_net.entries then problem "condition entries %d > %d" ne Cond_net.entries;
  if List.length lows > Cond_net.low_entries then problem "condition entries with a counter or a net %d > %d" (List.length lows) Cond_net.low_entries;
  if !cflags > 8 then problem "soft flags %d > 8" !cflags;
  let cond_num = Array.make ne 0 in
  List.iteri (fun n i -> cond_num.(i) <- n land 7) (lows @ rest);
  let conds_img =
    let by_num = List.sort compare (List.mapi (fun i _ -> (cond_num.(i), i)) !cents) in
    List.map
      (fun (_, i) ->
        let (a, b, lut, held, thr), _, _ = List.nth !cents i in
        let s = function `P p -> p | `F f -> Js_asic.Cond.src_flag + (f land 7) | `E j -> Js_asic.Cond.src_entry + cond_num.(j) | `Z -> 40 in
        (Js_asic.Cond.src_word (s a) (s b), lut, (if held then Js_asic.Cond.ctl_word ~mode:Js_asic.Cond.m_held ~n:1 else 0), thr))
      by_num
  in
  (* the boot program: each port's idle (mode idle bits; clock-out's ext
     register; a STOP puts the pin there), then DONE; run by the host
     before cycle 0 (Bhost section 2) *)
  let boot_ops =
    List.concat_map
      (fun (p, (m, x)) ->
        (* the mode, the clock-out register, then STOP: the port's level and
           drive go to the idle ones only at an item's end or a STOP *)
        if m = 0 && x = [] then []
        else
          (if m <> 0 then [ B.Pcfg { p; reg = 0; sub = 0; b = I m } ] else [])
          @ List.map (fun (k, v) -> B.Pcfg { p; reg = 3; sub = k; b = I v }) x
          @ [ B.Pabort { p } ])
      !boot
  in
  let boot_pc = if boot_ops = [] then None else Some !pc in
  if boot_ops <> [] then code := Array.of_list (boot_ops @ [ B.Done ]) :: !code;
  let prog = Array.concat (List.rev !code) in
  (* the code's entries, soft flags and nets, numbered *)
  List.iter
    (fun (base, len, emap, fmap, nets, name) ->
      let e k = if k < Array.length emap then cond_num.(emap.(k)) else (problem "%s: condition entry %d unmapped" name k; k) in
      let f j = if j < Array.length fmap then fmap.(j) land 7 else (problem "%s: soft flag %d unmapped" name j; j) in
      let net k = if k < Array.length nets then (let g = e nets.(k) in if g >= 4 then problem "%s: net %d in entry %d" name k g; g land 3) else k in
      let masks m g = List.fold_left (fun acc j -> if m land (1 lsl j) <> 0 then acc lor (1 lsl g j) else acc) 0 (List.init 8 Fun.id) in
      let src s =
        if s >= 120 then B.src_level (e (s - 120))
        else if s >= 84 && s < 88 then B.src_fired (e (s - 84))
        else if s >= 116 && s < 120 then B.src_fired (e (s - 112))
        else s
      in
      let cp p = B.cond_port (e (p - 24)) in
      for k = base to base + len - 1 do
        prog.(k) <-
          (match prog.(k) with
          | Wait x -> Wait { x with src0 = src x.src0; src1 = src x.src1 }
          | On x -> On { x with src = src x.src }
          | Evt x -> Evt { x with src = src x.src }
          | Pcfg ({ p; reg; b = I m; _ } as x) when B.is_cond_port p && reg = B.ca_sflg -> Pcfg { x with b = I (masks m f lor (masks (m lsr 8) f lsl 8)) }
          | Pcfg ({ p; reg; b = I m; _ } as x) when B.is_cond_port p && reg = B.ca_clr -> Pcfg { x with b = I (masks m e lor (masks (m lsr 8) e lsl 8)) }
          | Pcfg { p; reg; b = R _; _ } when B.is_cond_port p && (reg = B.ca_sflg || reg = B.ca_clr) ->
              problem "%s: a register-form SFLG / CLR (the image cannot renumber its masks)" name;
              prog.(k)
          | Pcfg ({ p; _ } as x) when B.is_cond_port p -> Pcfg { x with p = cp p }
          | Pstat ({ p; _ } as x) when B.is_cond_port p -> Pstat { x with p = cp p }
          | Pabort { p } when B.is_cond_port p -> Pabort { p = cp p }
          | Cin x -> Cin { x with k = e x.k }
          | Pcfg ({ reg = 0; b = I v; _ } as x) when v land pm_ck <> 0 -> Pcfg { x with b = I ((v land lnot 0xC0) lor (net ((v lsr 6) land 3) lsl 6)) }
          | Pcfg ({ reg = 3; sub; b = I v; _ } as x) when sub = x_rnet && v land 1 = 1 -> Pcfg { x with b = I ((v land lnot 6) lor (net ((v lsr 1) land 3) lsl 1)) }
          | Pcfg { reg; sub; b = R _; _ } when (reg = 0 || (reg = 3 && sub = x_rnet)) && Array.length nets > 0 ->
              problem "%s: a register-form PCFG of a net field (the image cannot renumber its nets)" name;
              prog.(k)
          | o -> o)
      done)
    !cond_fix;
  if Array.length prog > prog_words then problem "program %d words > %d" (Array.length prog) prog_words;
  (* data: pages, tables, rings *)
  let next = ref 0 in
  let pages =
    List.map
      (fun (tid, _, _, (r : L.result), _, _, _, _) ->
        let n = max 1 ((r.page + H.page_words - 1) / H.page_words) in
        let p = !next / H.page_words in
        next := !next + (n * H.page_words);
        (tid, p, n))
      threads
  in
  let tables_at = !next in
  next := !next + !table_words;
  (* packing: a byte FIFO whose code moves pairs *)
  let packed = Hashtbl.create 8 in
  Array.iter (fun (o : B.op) -> match o with Push { ch; pair = true; _ } | Pop { ch; pair = true; _ } -> Hashtbl.replace packed ch () | _ -> ()) prog;
  let rings =
    List.map
      (fun (c, (ch : Ir.channel), tid) ->
        let pk = Hashtbl.mem packed c && ch.chan_width <= 8 in
        let size = if pk then (ch.chan_depth + 1) / 2 else ch.chan_depth * H.words_of_width ch.chan_width in
        let size = max 1 size in
        let base = !next in
        next := !next + size;
        (c, ch, tid, pk, { H.ch = c; base = base land 1023; size }))
      !chans
  in
  if !next > data_words then problem "data SRAM %d words > %d (pages %d, tables %d, rings %d)" !next data_words tables_at !table_words (!next - tables_at - !table_words);
  (* the LDX offsets, now that the table region is placed *)
  List.iter (fun (k, off) -> match prog.(k) with Ldx x -> prog.(k) <- Ldx { x with off = tables_at + off } | _ -> ()) !table_fix;
  let words =
    Array.mapi
      (fun k o ->
        match B.encode_a o with
        | w -> w
        | exception Invalid_argument m ->
            problem "word %d (%s) does not encode: %s" k (B.show o) m;
            0)
      prog
  in
  let data =
    List.map (fun (_, p, n) -> (p * H.page_words, Array.make (n * H.page_words) 0)) pages
    @ List.map (fun (off, ws) -> (tables_at + off, Array.of_list ws)) (List.rev !tables)
  in
  let threads_img =
    List.map
      (fun (tid, (ii : Ir.instance), (bi : Barrel.inst), _, entries, regs, ports, slots) ->
        let _, page, _ = List.find (fun (t, _, _) -> t = tid) pages in
        let fifos =
          List.filter_map
            (fun (c, (ch : Ir.channel), t, pk, _) ->
              if t = tid then Some { H.f_name = ch.chan_name; f_ch = c; f_width = ch.chan_width; f_depth = ch.chan_depth; f_to_host = ch.to_host; f_packed = pk } else None)
            rings
        in
        ignore ii;
        { H.tid; inst = bi.name; process = bi.process; page; t_slots = slots; entries; regs; fifos; ports })
      threads
  in
  let want = List.map (fun (t : H.thread) -> (t.tid, t.t_slots)) threads_img in
  let used = List.fold_left (fun s (_, k) -> s + k) 0 want in
  if used > 8 then problem "slot entries %d > 8" used;
  let image =
    {
      H.board;
      prog = words;
      data;
      slot_table = slot_table want;
      threads = threads_img;
      chans = List.map (fun (_, _, _, _, c) -> c) rings;
      polys = !polys;
      conds = conds_img;
      cknets = !cknets;
      pindrv = !pindrv;
      boot = boot_pc;
      gaps = !gaps;
    }
  in
  { image; problems = !problems; words = Array.length words; data_words = !next; slots_used = used }

(* a whole board: its program compiled (Barrel.compile_program) *)
let of_program ~board (p : Ir.program) (insts : Barrel.inst list) = build ~board (List.combine p.instances insts) ~copies:p.copies


(* ---------------- jsc -emit ---------------- *)

let file_name s = String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' -> c | _ -> '_') s

(* [compiled]: (board, IR, its instances). Each board's image, then each of
   Barrel.combos', as DIR/<name>.img; the fit table on stdout and in
   DIR/fit.txt: "fit <name> <ok|NO> words <n> data <n> threads <n> slots
   <n> | problems | gaps" *)
let emit_all ~dir (compiled : (string * Ir.program * Barrel.inst list) list) =
  (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
  let pairs = List.concat_map (fun (b, (p : Ir.program), l) -> List.map (fun (ii, bi) -> (b, ii, bi)) (List.combine p.instances l)) compiled in
  let boards = List.map (fun (b, (p : Ir.program), l) -> (b, build ~board:b (List.combine p.instances l) ~copies:p.copies)) compiled in
  let combos =
    List.map
      (fun (name, parts) ->
        let members =
          List.concat_map
            (fun (b, only) -> List.filter_map (fun (b', ii, (bi : Barrel.inst)) -> if b' = b && (only = [] || List.mem bi.name only) then Some (ii, bi) else None) pairs)
            parts
        in
        let copies = List.concat_map (fun (b, _) -> match List.find_opt (fun (b', _, _) -> b' = b) compiled with Some (_, p, _) -> p.copies | None -> []) parts in
        ("combo " ^ name, build ~board:name members ~copies:(List.sort_uniq compare copies)))
      Barrel.combos
  in
  let fit = Buffer.create 4096 in
  Printf.bprintf fit "--- images (hw/src/bhost.ml v%d): words <= %d, data SRAM <= %d, threads <= %d, slot entries <= 8\n" Js_asic.Bhost.version prog_words data_words max_threads;
  List.iter
    (fun (name, b) ->
      let f = file_name name in
      Out_channel.with_open_text (Filename.concat dir (f ^ ".img")) (fun oc -> output_string oc (Js_asic.Bhost.to_string b.image));
      Printf.bprintf fit "fit %s %s words %d data %d threads %d slots %d | %s | %s\n" f (if b.problems = [] then "ok" else "NO") b.words b.data_words
        (List.length b.image.threads) b.slots_used (String.concat "; " b.problems) (String.concat "; " b.image.gaps))
    (boards @ combos);
  List.iter (fun (b, (p : Ir.program), _) -> Printf.bprintf fit "program %s %s\n" b p.prog_name) compiled;
  Out_channel.with_open_text (Filename.concat dir "fit.txt") (fun oc -> Buffer.output_buffer oc fit);
  print_string (Buffer.contents fit)

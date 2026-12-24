(* The image builder: a board's (or combo's) compiled barrel instances
   (barrel.ml) into the chip's program image (hw/src/bhost.ml, version 1),
   with the check that it fits.

   One thread per instance, in the board's order. Code: one copy per
   process, laid out back to back from word 0 (ISA A, Bisa.encode_a), its
   branch targets relocated; a process whose instances use host channels
   gets one copy per instance (channel numbers are in the code). Per copy
   the code's channel indexes become chip channels (PUSH, POP, CHK and the
   channel event sources), its CRC table indexes the chip's (equal (width,
   poly) entries merged), its LDX table offsets the copy's own tables, and
   its pin numbers (DRV, TSMP, RDP: the IR's pin index) chip ports
   (Bhost.port_of_phys). Data SRAM: the pages from word 0 (16-word pages, each thread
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

let is_chan_src s = s >= 0x20 && s < 0x30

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
  let watches = ref 0 and tports = ref 0 and multi = ref 0 in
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
              | Some x when not has_chans -> x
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
                  let src s = if is_chan_src s then 0x20 + (2 * ch ((s - 0x20) / 2)) + (s land 1) else s in
                  let chip_pin p = match H.port_of_phys p with Some c -> c | None -> problem "%s: pin %s is the host SPI's" bi.name (Trace.pin_name p); 0 in
                  let reloc k (o : B.op) : B.op =
                    let o = Barrel_code.retarget (fun t -> t + base) o in
                    match o with
                    | Push x -> Push { x with ch = ch x.ch }
                    | Pop x -> Pop { x with ch = ch x.ch }
                    | Chk { ch = c } -> Chk { ch = ch c }
                    | Wait { src0; src1 } -> Wait { src0 = src src0; src1 = src src1 }
                    | On x -> On { x with src = src x.src }
                    | Evt x -> Evt { x with src = src x.src }
                    | Drv x -> Drv { x with pin = chip_pin x.pin }
                    | Tsmp x -> Tsmp { x with pin = chip_pin x.pin }
                    | Rdp x -> Rdp { x with pin = chip_pin x.pin }
                    | Crc x -> Crc { x with poly = (match List.nth_opt r.polys x.poly with Some wp -> poly_of wp land 3 | None -> x.poly) }
                    | Ldx x when x.off >= Lay.table_base ->
                        table_fix := (base + k, tbase + (x.off - Lay.table_base)) :: !table_fix;
                        Ldx x
                    | o -> o
                  in
                  let ops = Array.mapi reloc la.a_ops in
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
            let ports =
              List.mapi
                (fun k (tx, rx, ck) ->
                  let ps = List.sort_uniq compare (tx @ rx @ Option.to_list ck) in
                  let chip =
                    List.filter_map
                      (fun p ->
                        match H.port_of_phys p with
                        | Some c -> Some c
                        | None ->
                            problem "%s: pin %s is the host SPI's" bi.name (Trace.pin_name p);
                            None)
                      ps
                  in
                  (k, chip))
                lay.ports
            in
            List.iter
              (fun ((_ : Ir.pin), ph) ->
                let i = match ph with Ir.Ui i -> i | Uo i -> 8 + i | Uio i -> 16 + i in
                if H.port_of_phys i = None then problem "%s: pin %s is the host SPI's" bi.name (Trace.pin_name i))
              ii.pins;
            watches := !watches + r.watches;
            tports := !tports + List.length ports;
            multi := !multi + List.length (List.filter (fun (_, ps) -> List.length ps > 1) ports);
            let slots = match bi.slots_a with Some s -> s | None -> problem "%s: slots > 8" bi.name; 8 in
            Some (tid, ii, bi, r, entries, regs, ports, slots))
      members
  in
  let threads = List.filter_map Fun.id threads in
  if !next_ch > max_chans then problem "channels %d > %d" !next_ch max_chans;
  if !tports > 0 then
    gap "port binding: %d thread ports (%d over several pins), no thread -> chip port map in chip v1" !tports !multi;
  if !watches > 0 then gap "watch slots: %d named by condition, no configuration emitted" !watches;
  let prog = Array.concat (List.rev !code) in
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
      nets = [];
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

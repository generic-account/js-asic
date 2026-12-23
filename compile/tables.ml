(* The configuration tables and the host register map (isa.ml section 10):
   each entry's fields packed from bit 0 up, padded to whole bytes, low
   byte first; the host image is the byte writes that load the program
   store and the configuration. *)
open Protodsl
open Ir
open Target
module I = Js_asic.Isa

let clog2 = I.clog2

(* Fields (value, bits) into bytes. *)
let pack fields =
  let bits = List.fold_left (fun n (_, w) -> n + w) 0 fields in
  let b = Bytes.make ((bits + 7) / 8) '\000' in
  let set i = Bytes.set b (i / 8) (Char.chr (Char.code (Bytes.get b (i / 8)) lor (1 lsl (i mod 8)))) in
  ignore
    (List.fold_left
       (fun pos (v, w) ->
         if w < 62 && (v < 0 || v >= 1 lsl w) then invalid_arg (Printf.sprintf "field value %d in %d bits" v w);
         for i = 0 to w - 1 do
           if i < 62 && (v lsr i) land 1 = 1 then set (pos + i)
         done;
         pos + w)
       0 fields);
  List.init (Bytes.length b) (fun i -> Char.code (Bytes.get b i))

let b2i b = if b then 1 else 0
let level_code = function Low -> 0 | High -> 1 | Released -> 2

let const_time what = function
  | Cycles k -> k
  | Cycles_of _ -> unsupported "%s: a run-time length where the line slot holds a constant" what

(* ---------------- Entries ---------------- *)

type table = { name : string; entry_bytes : int; entries : int list list (* bytes per entry, all entries *) }

(* A time for L0 / L1: its constant (a run-time one's floor) and R. *)
let slot_time env (p : I.params) t =
  let cb = I.copy_bits p in
  match t with
  | None -> [ (0, p.timer_bits) ], [ (0, 2 + cb) ]
  | Some (Cycles k) -> [ (k, p.timer_bits) ], [ (0, 2 + cb) ]
  | Some (Cycles_of (x, b)) ->
      let floor = match b with Some (Cycles k) -> k | _ -> 0 in
      let i = Cond.copy env x in
      [ (floor, p.timer_bits) ], [ (1, 1); (b2i (x.width > 16), 1); (i, cb) ]

let line_entry env (p : I.params) (l : line) =
  let pb = clog2 p.pins in
  let pin_f = function
    | None -> [ (0, 1); (0, pb) ]
    | Some (q : pin) -> (
        (* a pin this instance does not place (a receiver's tx): none *)
        match Hashtbl.find_opt env.pin_ix (List.hd (members q)).pin_id with Some i -> [ (1, 1); (i, pb) ] | None -> [ (0, 1); (0, pb) ])
  in
  let tim, ck, l0, l1, tp =
    match l.timing with
    | Period { bit; sample; resync } ->
        let smp = match sample with Some _ -> 0 | None -> if l.coding = Manchester then 2 else 1 in
        let sjw = match resync with None -> 0 | Some t -> const_time "~resync" t in
        (0, None, Some bit, sample, [ (smp, 2); (sjw, 8) ])
    | Clocked { clock; sample; idle; t_low; t_high; t_hold } ->
        (1, Some clock, Some t_low, Some t_high, [ (b2i (sample = Fall), 1); (level_code idle, 2); (const_time "t_hold" t_hold, 16) ])
    | Clocked_by { clock; sample; t_hold; min_period } ->
        (2, Some clock, Some min_period, None, [ (b2i (sample = Fall), 1); (const_time "t_hold" t_hold, 16) ])
    | Pulses { zero; one; read } ->
        let sym l =
          if List.length l > 2 then unsupported "a pulse symbol of %d phases (the slot holds 2)" (List.length l);
          List.concat_map (fun (lv, t) -> [ (level_code lv, 2); (const_time "a pulse" t, 20) ]) l @ List.concat (List.init (2 - List.length l) (fun _ -> [ (0, 2); (0, 20) ]))
        in
        (3, None, read, None, sym zero @ sym one)
  in
  let tpw = List.fold_left (fun n (_, w) -> n + w) 0 tp in
  let tp = tp @ [ (0, 88 - tpw) ] in
  let l0, r0 = slot_time env p l0 and l1, r1 = slot_time env p l1 in
  pack
    ([ (tim, 2) ] @ pin_f l.tx @ pin_f l.rx @ pin_f ck
    @ [ (lanes_of l - 1, 2); (level_code l.idle, 2); (b2i (l.bit_order = Lsb_first), 1); ((match l.coding with Nrz -> 0 | Nrzi -> 1 | Manchester -> 2), 2) ]
    @ l0 @ l1 @ r0 @ r1 @ tp)

let frame_buffer (ch : channel) = ch.chan_depth * chunks ch.chan_width > Chip.fifo_entries || ch.chan_depth < 2

let channel_entry env (p : I.params) i (ch : channel) =
  let cb = I.copy_bits p in
  let thr0, tr =
    match List.assoc_opt i env.thresholds with
    | None -> (0, [ (0, 1); (0, cb) ])
    | Some w -> ( match const_value w with Some k -> (k, [ (0, 1); (0, cb) ]) | None -> (0, [ (1, 1); (Cond.copy env w, cb) ]))
  in
  pack ([ (b2i ch.to_host, 1); (b2i (frame_buffer ch), 1); (ch.chan_width - 1, 8); (ch.chan_depth - 1, I.depth_bits p); (thr0, 16) ] @ tr)

let context_entry (p : I.params) (c : I.context) =
  let fb = I.flag_bits p in
  let opt_flag = function None -> (0, fb) | Some f -> (f, fb) in
  pack
    ([ (c.line, clog2 p.lines) ]
    @ (match c.crc with None -> [ (0, 1); (0, clog2 p.crc_configs) ] | Some i -> [ (1, 1); (i, clog2 p.crc_configs) ])
    @ (match c.parity with None -> [ (0, 3) ] | Some (a, b) -> [ (1, 1); (b2i a, 1); (b2i b, 1) ])
    @ (match c.stuff with
      | None -> [ (0, 6) ]
      | Some (after, v) -> [ (1, 1); (after, 3); ((match v with None -> 0 | Some false -> 1 | Some true -> 2), 2) ])
    @ (match c.chars with
      | None -> [ (0, 6); (0, fb) ]
      | Some (par, stop, ok) ->
          [ (1, 1); ((match par with None -> 0 | Some `Even -> 1 | Some `Odd -> 2), 2); (stop, 2); (b2i (ok <> None), 1); opt_flag ok ])
    @ [ (b2i c.mon, 1); (b2i c.arb, 1); (b2i c.mon_in, 1) ]
    @ (match c.won with None -> [ (0, 1); (0, fb) ] | Some f -> [ (1, 1); (f, fb) ])
    @ [ (Option.value c.h_reg ~default:0, p.pc_bits); (Option.value c.h_mon ~default:0, p.pc_bits) ])

(* Each pin's rest level (proto.mli Pins): a line's tx and a clock we
   drive idle (an open-drain clock released), any other output low, other
   pins released. *)
let pin_entries env (p : I.params) =
  let rest = Array.make p.pins Released in
  let od = Array.make p.pins false in
  Array.iteri
    (fun i (q : pin) ->
      od.(i) <- q.kind = Open_drain;
      rest.(i) <- (match q.kind with Output -> Low | _ -> Released))
    env.pins;
  process_nodes env.inst.process (function
    | Send (l, _) | Receive (l, _, _) ->
        Option.iter (fun t -> List.iter (fun m -> match Hashtbl.find_opt env.pin_ix m.pin_id with Some i -> rest.(i) <- l.idle | None -> ()) (members t)) l.tx;
        (match l.timing with
        | Clocked { clock; idle; _ } -> (
            match Hashtbl.find_opt env.pin_ix clock.pin_id with Some i -> rest.(i) <- (if clock.kind = Open_drain then Released else idle) | None -> ())
        | _ -> ())
    | _ -> ());
  List.init p.pins (fun i -> pack [ (level_code rest.(i), 2); (b2i od.(i), 1) ])

(* RESIDUE: the CRC register after feeding XOR_OUT's bits from 0. *)
let residue (w, poly, _, xor_out) =
  let m = (1 lsl w) - 1 in
  let r = ref 0 in
  for i = w - 1 downto 0 do
    let b = (xor_out lsr i) land 1 in
    let f = b lxor ((!r lsr (w - 1)) land 1) in
    r := ((!r lsl 1) lxor if f = 1 then poly else 0) land m
  done;
  !r

let crc_entry (p : I.params) ((w, poly, init, xor_out) as k) =
  pack [ (w - 1, 5); (poly, p.crc_bits); (init, p.crc_bits); (xor_out, p.crc_bits); (residue k, p.crc_bits) ]

(* ---------------- All tables, and the host map ---------------- *)

type image = {
  tables : table list; (* config, in host map order *)
  regions : (string * int * int) list; (* name, first byte, bytes *)
  writes : (int * int) list; (* address, byte *)
}

let fill n entry used = List.init n (fun i -> if i < List.length used then List.nth used i else entry)

(* A line slot's size: fields only (values 0). *)
let line_entry_zero (p : I.params) =
  let pb = clog2 p.pins and cb = I.copy_bits p in
  pack [ (0, 2 + (3 * (1 + pb)) + 2 + 2 + 1 + 2 + (2 * p.timer_bits) + (2 * (2 + cb))); (0, 88) ]

let build env (p : I.params) ~(words : int64 list) ~(contexts : I.context list) ~(ons : (I.cond * int) list) ~(sets : int list) ~(entries : int list) =
  let sb = I.src_bits p and cb = I.cond_bits p and cpb = I.copy_bits p in
  let mk name n used zero = { name; entry_bytes = List.length zero; entries = fill n zero used } in
  let lines = List.map (line_entry env p) env.lines in
  let zero_line = List.map (fun _ -> 0) (line_entry_zero p) in
  let chans = List.mapi (channel_entry env p) env.chans in
  let zero_of l = List.map (fun _ -> 0) l in
  let ctx_zero = zero_of (context_entry p { I.line = 0; crc = None; parity = None; stuff = None; chars = None; mon = false; arb = false; mon_in = false; inst = 0; won = None; h_reg = None; h_mon = None }) in
  let slots =
    List.map
      (fun (_, inputs, lut) ->
        let ins = List.map (I.source_index p) inputs @ List.init (4 - List.length inputs) (fun _ -> I.source_index p I.False) in
        pack (List.map (fun i -> (i, sb)) ins @ [ (lut, 16) ]))
      env.slots
  in
  let stables =
    List.map
      (fun (_, input, t) ->
        let sl0, sr = match t with Cycles k -> (k, [ (0, 2 + cpb) ]) | Cycles_of (x, _) -> (0, [ (1, 1); (b2i (x.width > 16), 1); (Cond.copy env x, cpb) ]) in
        pack ([ (I.cond_value p input, cb); (sl0, p.stable_bits) ] @ sr))
      env.stables
  in
  let ons_e = List.map (fun (c, t) -> pack [ (I.cond_value p c, cb); (t, p.pc_bits) ]) ons in
  let sets_e = List.map (fun m -> pack [ (m, p.on_entries) ]) sets in
  let crcs = List.map (crc_entry p) env.crcs in
  (* the copies last: line slots, channels and stables add theirs *)
  let copies =
    List.concat_map (fun x -> List.map (fun r -> pack [ (1, 1); (I.reg_index p r, p.reg_bits) ]) (Cond.copy_sources env x)) env.copies
  in
  if List.length copies > p.copies then unsupported "%d CP copies; the engine has %d" (List.length copies) p.copies;
  let entries_e = List.map (fun a -> pack [ (a, p.pc_bits) ]) entries in
  let tables =
    [
      mk "line slots" p.lines lines zero_line;
      mk "channels" p.channels chans (zero_of (channel_entry env p 0 { chan_name = ""; chan_id = -1; chan_width = 1; chan_depth = 2; to_host = false }));
      mk "contexts" p.contexts (List.map (context_entry p) contexts) ctx_zero;
      mk "pins" p.pins (pin_entries env p) [ 0 ];
      mk "crc" p.crc_configs crcs (zero_of (crc_entry p (1, 0, 0, 0)));
      mk "slots" p.slots slots (zero_of (pack [ (0, (4 * sb) + 16) ]));
      mk "stables" p.stables stables (zero_of (pack [ (0, cb + p.stable_bits + 2 + cpb) ]));
      mk "~on" p.on_entries ons_e (zero_of (pack [ (0, cb + p.pc_bits) ]));
      mk "sets" p.on_sets sets_e (zero_of (pack [ (0, p.on_entries) ]));
      mk "copies" p.copies copies (zero_of (pack [ (0, 1 + p.reg_bits) ]));
      mk "entries" p.transactions entries_e (zero_of (pack [ (0, p.pc_bits) ]));
    ]
  in
  let regions = ref [] and at = ref 0 in
  let region name n =
    regions := !regions @ [ (name, !at, n) ];
    let a = !at in
    at := !at + n;
    a
  in
  ignore (region "CTRL" 1);
  ignore (region "STATUS" 2);
  ignore (region "CHAN" p.channels);
  ignore (region "RF" (p.rf_words * 2));
  ignore (region "FL" ((p.flags + 7) / 8));
  let prog = region "PROG" ((1 lsl p.pc_bits) * 8) in
  let writes = ref [] in
  List.iteri
    (fun i w ->
      for b = 0 to 7 do
        writes := (prog + (8 * i) + b, Int64.to_int (Int64.logand (Int64.shift_right_logical w (8 * b)) 0xffL)) :: !writes
      done)
    words;
  List.iter
    (fun t ->
      let base = region t.name (t.entry_bytes * List.length t.entries) in
      List.iteri (fun i e -> List.iteri (fun j b -> writes := (base + (i * t.entry_bytes) + j, b) :: !writes) e) t.entries)
    tables;
  { tables; regions = !regions; writes = List.rev !writes }


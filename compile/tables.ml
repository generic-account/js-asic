(* The configuration tables and the host register map (isa.ml section 10):
   each entry's fields packed from bit 0 up, padded to whole bytes, low
   byte first; the host image is the byte writes that load the program
   store and the configuration. *)
open Protodsl
open Ir
open Target
module I = Js_asic.Isa
module Bc = Js_asic.Bit_config
module M = Js_asic.Core.Map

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
let slot_time env t =
  match t with
  | None -> (0, None)
  | Some (Cycles k) -> (k, None)
  | Some (Cycles_of (x, b)) ->
      let floor = match b with Some (Cycles k) -> k | _ -> 0 in
      (floor, Some { Bc.cp = Cond.copy env x; two = x.width > 16 })

let isa_level : level -> I.level = function Low -> Low | High -> High | Released -> Released

(* A line slot: Bit_config's layout (isa.ml section 10). *)
let line_entry env (p : I.params) (l : line) =
  let pin_i = function
    | None -> None
    | Some (q : pin) ->
        (* a pin this instance does not place (a receiver's tx): none *)
        Hashtbl.find_opt env.pin_ix (List.hd (members q)).pin_id
  in
  let timing, ck, l0, l1 =
    match l.timing with
    | Period { bit; sample; resync } ->
        let smp = match sample with Some _ -> `L1 | None -> if l.coding = Manchester then `Three_quarters else `Half in
        let sjw = match resync with None -> 0 | Some t -> const_time "~resync" t in
        (Bc.Period { smp; sjw }, None, Some bit, sample)
    | Clocked { clock; sample; idle; t_low; t_high; t_hold; read = _ } ->
        (Bc.Clocked { fall = sample = Fall; cki = isa_level idle; hold = const_time "t_hold" t_hold }, Some clock, Some t_low, Some t_high)
    | Clocked_by { clock; sample; t_hold; min_period = _; _ } ->
        (* min_period is the checker's: the slot does not hold it *)
        (Bc.Clocked_by { fall = sample = Fall; hold = const_time "t_hold" t_hold }, Some clock, None, None)
    | Pulses { zero; one; read } ->
        let sym l =
          if List.length l > 2 then unsupported "a pulse symbol of %d phases (the slot holds 2)" (List.length l);
          match List.map (fun (lv, t) -> (isa_level lv, const_time "a pulse" t)) l with
          | [ a; b ] -> (a, b)
          | [ a ] -> (a, (I.Low, 0))
          | _ -> unsupported "an empty pulse symbol"
        in
        (Bc.Pulses { zero = sym zero; one = sym one }, None, read, None)
    | Symbols _ -> unsupported "IR version 2: symbols (engine target)"
  in
  let l0, r0 = slot_time env l0 and l1, r1 = slot_time env l1 in
  Bc.line_bytes p
    {
      Bc.timing;
      tx = pin_i l.tx;
      rx = pin_i l.rx;
      ck = pin_i ck;
      lanes = lanes_of l;
      idle = isa_level l.idle;
      lsb_first = l.bit_order = Lsb_first;
      coding = (match l.coding with Nrz -> Bc.Nrz | Nrzi -> Bc.Nrzi | Manchester -> Bc.Manchester | Cells _ -> unsupported "IR version 2: Coding.cells (engine target)");
      l0;
      l1;
      r0;
      r1;
    }

let frame_buffer (ch : channel) = ch.chan_depth * chunks ch.chan_width > Chip.fifo_entries || ch.chan_depth < 2

(* Fields padded to region [name]'s entry bits (Core.Map). *)
let pack_to (p : I.params) name fields =
  let used = List.fold_left (fun n (_, w) -> n + w) 0 fields and bits = (M.find p name).bits in
  if used > bits then invalid_arg (Printf.sprintf "%s: %d bits in %d" name used bits);
  pack (fields @ [ (0, bits - used) ])

(* DIR FB WB DEPTH TR_EN, then THR0 or TR's CP i *)
let channel_entry env (p : I.params) i (ch : channel) =
  let thr =
    match List.assoc_opt i env.thresholds with
    | None -> [ (0, 1); (0, 16) ]
    | Some w -> ( match const_value w with Some k -> [ (0, 1); (k, 16) ] | None -> [ (1, 1); (Cond.copy env w, I.copy_bits p) ])
  in
  pack_to p "channel" ([ (b2i ch.to_host, 1); (b2i (frame_buffer ch), 1); (ch.chan_width - 1, 8); (ch.chan_depth - 1, I.depth_bits p) ] @ thr)

let context_entry (p : I.params) (c : I.context) = Bc.context_bytes p c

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
  (* several lines on a pin: the first with it as tx, else the first with
     it as our clock (the interpreter's rule) *)
  let as_tx = Array.make p.pins None and as_ck = Array.make p.pins None in
  let first a i v = if a.(i) = None then a.(i) <- Some v in
  process_nodes env.inst.process (function
    | Send (l, _) | Receive (l, _, _) ->
        Option.iter (fun t -> List.iter (fun m -> match Hashtbl.find_opt env.pin_ix m.pin_id with Some i -> first as_tx i l.idle | None -> ()) (members t)) l.tx;
        (match l.timing with
        | Clocked { clock; idle; _ } -> (
            match Hashtbl.find_opt env.pin_ix clock.pin_id with Some i -> first as_ck i (if clock.kind = Open_drain then Released else idle) | None -> ())
        | _ -> ())
    | _ -> ());
  Array.iteri (fun i t -> match t, as_ck.(i) with Some l, _ | None, Some l -> rest.(i) <- l | None, None -> ()) as_tx;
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
let line_entry_zero (p : I.params) = List.init (Bc.stride (Bc.line_fields p)) (fun _ -> 0)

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
        (* IN, SR_EN, then SL0 or SR's TWO, CP i *)
        let l = match t with Cycles k -> [ (0, 1); (k, p.stable_bits) ] | Cycles_of (x, _) -> [ (1, 1); (b2i (x.width > 16), 1); (Cond.copy env x, cpb) ] in
        pack_to p "stable" ((I.cond_value p input, cb) :: l))
      env.stables
  in
  let ons_e = List.map (fun (c, t) -> pack [ (I.cond_value p c, cb); (t, p.pc_bits) ]) ons in
  let sets_e = List.map (fun m -> pack [ (m, p.on_entries) ]) sets in
  let crcs = List.map (crc_entry p) env.crcs in
  (* the copies last: line slots, channels and stables add theirs *)
  let copies =
    List.concat_map (fun x -> List.map (fun r -> pack_to p "copy" [ (1, 1); (I.reg_index p r, clog2 p.rf_words) ]) (Cond.copy_sources env x)) env.copies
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
      mk "stables" p.stables stables (zero_of (pack_to p "stable" []));
      mk "~on" p.on_entries ons_e (zero_of (pack [ (0, cb + p.pc_bits) ]));
      mk "sets" p.on_sets sets_e (zero_of (pack [ (0, p.on_entries) ]));
      mk "copies" p.copies copies (zero_of (pack_to p "copy" []));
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


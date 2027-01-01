(* A core process placed for the image builder (Barrel.inst): either a
   core board's instance (Jscore.Board, W10a: its pins' chip pins, its own
   regs and channels as the host interface) or, until W10c, an old
   instance (the old process's pins and IR ids, by name). The core process
   gives the code (core_lower.ml), the schedule check (core_time.ml) its
   slots. *)
open Protodsl
module B = Js_asic.Bisa
module Co = Jscore.Core

let port_of_phys = function Ir.Ui i -> B.port_of_pin ~bank:0 i | Uo i -> B.port_of_pin ~bank:1 i | Uio i -> B.port_of_pin ~bank:2 i
let port_of_index i = if i < 8 then B.port_of_pin ~bank:0 i else if i < 16 then B.port_of_pin ~bank:1 (i - 8) else B.port_of_pin ~bank:2 (i - 16)

(* a pin's chip pin: Core_interp.placement (a copy's source too) *)
let placement ~copies ii (p : Co.pin) = Option.map snd (Jscore.Core_interp.placement ~copies ii p.p_name)

let place ?(min_period = []) ?(copies = []) (ii : Ir.instance) : Core_lower.place =
  let regs = Jscompile.Barrel_image.regs_of ii.process in
  let chans = Jscompile.Barrel_image.chans_of ii.process in
  {
    port =
      (fun (p : Co.pin) ->
        match placement ~copies ii p with
        | Some ph -> port_of_phys ph
        | None -> raise (Core_lower.Unsupported (Printf.sprintf "pin %s: not placed by %s" p.p_name ii.i_name)));
    (* a wide host name's part (Core.Host) is the old reg's *)
    reg_id = (fun n -> List.find_map (fun (_, name, id, _) -> if name = n then Some id else None) regs);
    chan_id = (fun n -> Hashtbl.fold (fun id (c : Ir.channel) acc -> if c.chan_name = n then Some id else acc) chans None);
    min_period = (fun n -> List.assoc_opt n min_period);
  }

(* ---- a core board's instance (W10a) ----
   Its host interface is the process's own: its params and results (a
   wide one is its words name, name#1, ...: Core.Host; the id is word 0's
   reg), its channels (16-bit words: the host driver packs, docs/arch.md
   section 7 c). *)
let host_regs (pr : Co.process) =
  let base = List.filter (fun (r : Co.reg) -> (r.r_kind = `Param || r.r_kind = `Result) && snd (Co.Host.word r.r_name) = 0) pr.regs in
  List.map
    (fun (r : Co.reg) ->
      let parts = List.filter (fun (q : Co.reg) -> fst (Co.Host.word q.r_name) = r.r_name && (q.r_kind = `Param || q.r_kind = `Result)) pr.regs in
      let top = List.fold_left (fun acc (q : Co.reg) -> max acc (snd (Co.Host.word q.r_name))) 0 parts in
      let w_top = List.fold_left (fun acc (q : Co.reg) -> if snd (Co.Host.word q.r_name) = top then q.r_width else acc) 16 parts in
      ((match r.r_kind with `Param -> Ir.Param | _ -> Ir.Result), r.r_name, r.r_id, (16 * top) + w_top))
    base

let place_core ?(min_period = []) (i : Jscore.Board.inst) : Core_lower.place =
  let regs = host_regs i.pr in
  {
    port =
      (fun (p : Co.pin) ->
        match List.assoc_opt p.p_name i.at with
        | Some x -> port_of_index x
        | None -> raise (Core_lower.Unsupported (Printf.sprintf "pin %s: not placed (%s)" p.p_name i.name)));
    reg_id = (fun n -> List.find_map (fun (_, name, id, _) -> if name = n then Some id else None) regs);
    chan_id = (fun n -> List.find_map (fun (c : Co.chan) -> if c.c_name = n then Some c.c_id else None) i.pr.chans);
    min_period = (fun n -> List.assoc_opt n min_period);
  }

let member_core (i : Jscore.Board.inst) : Jscompile.Barrel_image.member =
  let chans = Hashtbl.create 4 in
  List.iter (fun (c : Co.chan) -> Hashtbl.replace chans c.c_id { Ir.chan_name = c.c_name; chan_id = c.c_id; chan_width = 16; chan_depth = c.depth; to_host = c.to_host }) i.pr.chans;
  { m_regs = host_regs i.pr; m_chans = chans; m_pins = List.map snd i.at }

(* the host interface the old process has and the core one lacks (names): the bench drives these *)
let missing (ii : Ir.instance) (pr : Co.process) =
  let regs = Jscompile.Barrel_image.regs_of ii.process in
  let chans = Jscompile.Barrel_image.chans_of ii.process in
  let has_reg n = List.exists (fun (r : Co.reg) -> r.r_name = n) pr.regs in
  let has_chan n = List.exists (fun (c : Co.chan) -> c.c_name = n) pr.chans in
  List.filter_map (fun (k, n, _, _) -> if k <> Ir.Var && not (has_reg n) then Some n else None) regs
  @ Hashtbl.fold (fun _ (c : Ir.channel) acc -> if has_chan c.chan_name then acc else c.chan_name :: acc) chans []
  @ List.filter_map (fun ((p : Ir.pin), _) -> if List.exists (fun ((q : Co.pin), _) -> q.p_name = p.pin_name) pr.pins then None else Some p.pin_name) ii.pins

(* the core process is this old process's version: no host name missing *)
let matches ii pr = missing ii pr = []

type compiled = { inst : Jscompile.Barrel.inst; prog : Core_lower.program option; slots : int option; why : string; take : int option (* Window.take's lag at those slots *); abort : int option (* Window.abort's lag at those slots *); verdict : [ `Checked of int | `Refused | `Gap of string list | `None ] (* Core_time.verdict; `None: not compiled *); witness : Core_time.witness option }

(* A witness as host input (the e2e's wit: bench): the transaction its
   path starts (None: a handler's), and each param's bounds on the path
   (its home's: a page word [off] or a register) *)
let witness_host (pg : Core_lower.program) (w : Core_time.witness) =
  let root = match w.steps with s :: _ -> s.w_pc | [] -> -1 in
  let tr = List.find_map (fun (n, pc) -> if pc = root then Some n else None) pg.entries in
  let loc h = match Scanf.sscanf_opt h "[%d]" Fun.id with Some o -> Some (1000 + o) | None -> Scanf.sscanf_opt h "r%d" Fun.id in
  (tr, List.filter_map (fun (name, h) -> match loc h with Some l -> Option.map (fun b -> (name, b)) (List.assoc_opt l w.bounds) | None -> None) pg.homes)

(* an UNCHECKED instance's list (W5g): "refused with witness" or "tool
   gap (classes)", from its reason as compile_place words it *)
let unchecked_class why =
  let pre = "tool gap (" in
  let n = String.length pre in
  if String.length why > n && String.sub why 0 n = pre then String.sub why 0 (String.index why ')' + 1) else "refused with witness"

(* the image's coder bank over the core processes it runs (package R5):
   Ok (bank words, rows used, each code's packed version), or Error
   naming the lines when they need more than the bank's rows *)
let bank (prs : (Ir.instance * Co.process) list) =
  Core_lower.bank (List.concat_map (fun ((ii : Ir.instance), pr) -> List.map (fun (p, c) -> (ii.i_name ^ "." ^ p, c)) (Core_lower.codes pr)) prs)

(* [name]: the instance's, [process]: the image's process name (its code
   key: equal instances share code) *)
let base ~board ~name ~process = { Jscompile.Barrel.board; name; process; lowered = None; error = None; a_words = 0; slots_a = None; alone_a = None; hot_a = None; roundtrip = []; unchecked = None }

let compile_place ?packed ?share ~board ~name ~process (place : Core_lower.place) (pr : Co.process) =
  let base = base ~board ~name ~process in
      match Core_lower.lower ?packed ?share place pr with
      | exception Core_lower.Unsupported m -> { inst = { base with error = Some ("core: " ^ m) }; prog = None; slots = None; why = ""; take = None; abort = None; verdict = `None; witness = None }
      | pg ->
          let slots, r = Core_time.slots pg in
          let most = if Jscompile.Barrel_image.max_slots >= 8 then 8 else 4 in
          let n = Array.length pg.ops in
          (* a miss names its pc's block (Core_lower.where) and the limit: the slots *)
          let verdict = Core_time.verdict (slots, r) in
          (* the reason's pc named by its block; a gap's reason is "class: pc ..." *)
          let where m = match Scanf.sscanf_opt m "%_s@:%_[ ]pc %d:%n" (fun pc _ -> pc) with Some pc -> Some pc | None -> Scanf.sscanf_opt m "pc %d:%n" (fun pc _ -> pc) in
          let why =
            if r.ok then ""
            else
              let w = match where r.why with Some pc -> Printf.sprintf "%s (%s)" r.why (Core_lower.where pg.labels pc) | None -> r.why in
              match verdict with
              | `Gap cls -> Printf.sprintf "tool gap (%s): %s; no miss at %d slots on the paths followed" (String.concat ", " cls) w (Option.value r.fb ~default:8)
              | _ -> Printf.sprintf "refused with witness at %d slots (the most): %s" 8 w
          in
          {
            inst =
              { base with
                lowered = Some pg.result;
                a_words = n;
                slots_a = slots;
                (* past the most at the check, UNCHECKED (the image's gaps
                   say so with the reason, corec and e2e print it, its
                   certificate has slots none): refused with a witness, the
                   image runs it at the package's most evenly spaced count
                   (8; 4 on a 1P package, which keeps an entry empty); a
                   tool gap's at its fallback (Core_time.slots: no miss at
                   that count on the paths followed), the image's spare
                   entries on top *)
                alone_a = (match slots with None -> Some (match (verdict, r.fb) with `Gap _, Some k -> min k most | _ -> most) | s -> s);
                unchecked = (match slots with None -> Some why | Some _ -> None);
                roundtrip = Jscompile.Barrel.roundtrip_a pg.ops };
            prog = Some pg;
            slots;
            why;
            take = (match slots with Some _ -> Some r.take | None -> None);
            abort = (match slots with Some _ -> Some (max Jscore.Core.Window.abort_slack r.abort) | None -> None);
            verdict;
            witness = r.witness;
          }

let compile ?min_period ?packed ?share ?copies ~board (ii : Ir.instance) (pr : Co.process) =
  match missing ii pr with
  | _ :: _ as l -> { inst = { (base ~board ~name:ii.i_name ~process:ii.process.p_name) with error = Some ("core: host names missing: " ^ String.concat ", " l) }; prog = None; slots = None; why = ""; take = None; abort = None; verdict = `None; witness = None }
  | [] -> compile_place ?packed ?share ~board ~name:ii.i_name ~process:ii.process.p_name (place ?min_period ?copies ii) pr

(* the word budget: past it (the program's words, less [reserve] for the
   boot and the first starts' copies), the core instances share code
   (Core_lower.share_code), the largest first, each kept only if its
   slots stay; CORE_SHARE=1 shares every one. [insts]: each instance and
   its core compile; [recompile k] compiles instance k with sharing *)
let budget (insts : (Jscompile.Barrel.inst * compiled option) list) (recompile : int -> compiled option) =
  let reserve = 48 in
  let words_of l = List.fold_left (fun a ((i : Jscompile.Barrel.inst), _) -> a + i.a_words) 0 l in
  let force = Sys.getenv_opt "CORE_SHARE" = Some "1" in
  if (not force) && words_of insts <= Jscompile.Barrel_image.prog_words - reserve then insts
  else
    let order = List.sort (fun (_, (a : Jscompile.Barrel.inst)) (_, b) -> compare b.a_words a.a_words) (List.mapi (fun k (i, _) -> (k, i)) insts) in
    let rank = function Some k -> k | None -> 9 in
    List.fold_left
      (fun cur (k, _) ->
        if (not force) && words_of cur <= Jscompile.Barrel_image.prog_words - reserve then cur
        else
          match List.nth cur k with
          | _, Some (c : compiled) -> (
              match recompile k with
              | Some c' ->
                  if Sys.getenv_opt "CORE_SHARE_DEBUG" <> None then
                    Printf.eprintf "share %s: words %d -> %d, slots %s -> %s%s %s\n" c.inst.name c.inst.a_words c'.inst.a_words
                      (match c.slots with Some k -> string_of_int k | None -> ">8") (match c'.slots with Some k -> string_of_int k | None -> ">8")
                      (match c'.inst.error with Some m -> " " ^ m | None -> "") c'.why;
                  if c'.inst.error = None && c'.inst.a_words < c.inst.a_words && rank c'.slots <= rank c.slots then List.mapi (fun j x -> if j = k then (c'.inst, Some c') else x) cur else cur
              | None -> cur)
          | _ -> cur)
      insts order

let wiring_error placed phn =
  match (Co.Wiring.shared_drive placed, Co.Wiring.shared_port placed) with
  | Some (ph, names), _ -> Some (Printf.sprintf "pin %s driven by %s (one driver a pin: tie two pins on the board)" (phn ph) (String.concat " and " names))
  | None, Some (ph, names) -> Some (Printf.sprintf "pin %s a port of %s (one port user a pin: a chip pin is one port; tie two pins on the board)" (phn ph) (String.concat " and " names))
  | None, None -> None

(* a core board (W10a): every instance compiled (Registry's min_period by
   [min_period] of the instance's registry name), one coder bank for the
   image. Returns each instance's image member and compile, the bank's
   words and the rows the codes use. *)
let compile_board ?(min_period = fun (_ : string) -> []) (b : Jscore.Board.t) =
  let board = b.b_name in
  let prs = List.map (fun (i : Jscore.Board.inst) -> (i, i.pr)) b.insts in
  let words, rows, packed, err =
    match Core_lower.bank (List.concat_map (fun ((i : Jscore.Board.inst), pr) -> List.map (fun (p, c) -> (i.name ^ "." ^ p, c)) (Core_lower.codes pr)) prs) with
    | Ok (w, n, f) -> (w, n, Some f, None)
    | Error m -> ([], 0, None, Some ("bank: " ^ m))
  in
  let err = match wiring_error (Jscore.Board.placed b) Jscore.Board.pin_name with Some m -> Some m | None -> err in
  let one ?share (i : Jscore.Board.inst) =
    match err with
    | Some m -> { inst = { (base ~board ~name:i.name ~process:i.key) with error = Some ("core: " ^ m) }; prog = None; slots = None; why = ""; take = None; abort = None; verdict = `None; witness = None }
    | None -> compile_place ?packed ?share ~board ~name:i.name ~process:i.key (place_core ~min_period:(min_period i.key) i) i.pr
  in
  let insts = List.map (fun i -> let c = one i in (c.inst, Some c)) b.insts in
  let insts = budget insts (fun k -> if err = None then Some (one ~share:true (List.nth b.insts k)) else None) in
  (List.map2 (fun i (_, c) -> (member_core i, Option.get c)) b.insts insts, (if List.for_all (( = ) 0) words then [] else words), rows)

(* an old program's instances (until W10c): those [lookup] gives a core
   process for (process, min_period) compiled from it, the others kept as
   [old] has them; one coder bank for the image over every core process's
   codes. Returns each instance (with its core compile, if any), the
   bank's words (the image's [bank]) and the rows the codes use. *)
let compile_program ~lookup ~board (ir : Ir.program) (old : Jscompile.Barrel.inst list) =
  let cores = List.map (fun ii -> (ii, lookup ii)) ir.instances in
  let prs = List.filter_map (fun (ii, x) -> Option.map (fun (pr, _) -> (ii, pr)) x) cores in
  let words, rows, packed, err =
    match bank prs with Ok (w, n, f) -> (w, n, Some f, None) | Error m -> ([], 0, None, Some ("bank: " ^ m))
  in
  let placed = List.map (fun ((ii : Ir.instance), pr) -> (ii.i_name, pr, placement ~copies:ir.copies ii)) prs in
  let phn = function Ir.Ui i -> Printf.sprintf "ui%d" i | Uo i -> Printf.sprintf "uo%d" i | Uio i -> Printf.sprintf "uio%d" i in
  let err = match wiring_error placed phn with Some m -> Some m | None -> err in
  let insts =
    List.map2
      (fun (ii, x) (bi : Jscompile.Barrel.inst) ->
        match x with
        | None -> (bi, None)
        | Some (pr, min_period) -> (
            match err with
            | Some m -> ({ bi with error = Some ("core: " ^ m); lowered = None }, None)
            | None ->
                let c = compile ~min_period ?packed ~copies:ir.copies ~board ii pr in
                (c.inst, Some c)))
      cores old
  in
  let insts =
    budget insts (fun k -> match List.nth cores k with ii, Some (pr, min_period) -> Some (compile ~min_period ?packed ~share:true ~copies:ir.copies ~board ii pr) | _ -> None)
  in
  (insts, (if List.for_all (( = ) 0) words then [] else words), rows)

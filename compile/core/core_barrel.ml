(* A core process placed like an old instance, as the image builder takes
   it (Barrel.inst): the old instance gives the pins' chip ports and the
   host interface's IR ids (the image's regs, FIFOs and pins are the old
   process's, by name), the core process the code (core_lower.ml), the
   schedule check (core_time.ml) its slots. *)
open Protodsl
module B = Js_asic.Bisa
module Co = Jscore.Core

let port_of_phys = function Ir.Ui i -> B.port_of_pin ~bank:0 i | Uo i -> B.port_of_pin ~bank:1 i | Uio i -> B.port_of_pin ~bank:2 i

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

type compiled = { inst : Jscompile.Barrel.inst; prog : Core_lower.program option; slots : int option; why : string; take : int option (* Window.take's lag at those slots *) }

(* the image's coder bank over the core processes it runs (package R5):
   Ok (bank words, rows used, each code's packed version), or Error
   naming the lines when they need more than the bank's rows *)
let bank (prs : (Ir.instance * Co.process) list) =
  Core_lower.bank (List.concat_map (fun ((ii : Ir.instance), pr) -> List.map (fun (p, c) -> (ii.i_name ^ "." ^ p, c)) (Core_lower.codes pr)) prs)

let compile ?min_period ?packed ?share ?copies ~board (ii : Ir.instance) (pr : Co.process) =
  let base = { Jscompile.Barrel.board; name = ii.i_name; process = ii.process.p_name; lowered = None; error = None; a_words = 0; slots_a = None; alone_a = None; hot_a = None; roundtrip = []; unchecked = None } in
  match missing ii pr with
  | _ :: _ as l -> { inst = { base with error = Some ("core: host names missing: " ^ String.concat ", " l) }; prog = None; slots = None; why = ""; take = None }
  | [] -> (
      match Core_lower.lower ?packed ?share (place ?min_period ?copies ii) pr with
      | exception Core_lower.Unsupported m -> { inst = { base with error = Some ("core: " ^ m) }; prog = None; slots = None; why = ""; take = None }
      | pg ->
          let slots, r = Core_time.slots pg in
          let most = if Jscompile.Barrel_image.max_slots >= 8 then 8 else 4 in
          let n = Array.length pg.ops in
          (* a miss names its pc's block (Core_lower.where) and the limit: the slots *)
          let why =
            if r.ok then ""
            else
              let w = match Scanf.sscanf_opt r.why "pc %d:%n" (fun pc _ -> pc) with Some pc -> Printf.sprintf "%s (%s)" r.why (Core_lower.where pg.labels pc) | None -> r.why in
              Printf.sprintf "at %d slots (the most): %s" 8 w
          in
          {
            inst =
              { base with
                lowered = Some pg.result;
                a_words = n;
                slots_a = slots;
                (* past the most at the check: the image runs it at the
                   package's most evenly spaced count (8; 4 on a 1P
                   package, which keeps an entry empty), UNCHECKED: the
                   image's gaps say so with the reason, corec and e2e
                   print it, its certificate has slots none *)
                alone_a = (match slots with None -> Some most | s -> s);
                unchecked = (match slots with None -> Some why | Some _ -> None);
                roundtrip = Jscompile.Barrel.roundtrip_a pg.ops };
            prog = Some pg;
            slots;
            why;
            take = (match slots with Some _ -> Some r.take | None -> None);
          })

(* a program's instances: those [lookup] gives a core process for
   (process, min_period) compiled from it, the others kept as [old] has
   them; one coder bank for the image over every core process's codes.
   Returns each instance (with its core compile, if any), the bank's words
   (the image's [bank]) and the rows the codes use. *)
let compile_program ~lookup ~board (ir : Ir.program) (old : Jscompile.Barrel.inst list) =
  let cores = List.map (fun ii -> (ii, lookup ii)) ir.instances in
  let prs = List.filter_map (fun (ii, x) -> Option.map (fun (pr, _) -> (ii, pr)) x) cores in
  let words, rows, packed, err =
    match bank prs with Ok (w, n, f) -> (w, n, Some f, None) | Error m -> ([], 0, None, Some ("bank: " ^ m))
  in
  (* one driver a pin, one port user a pin (Co.Wiring): the image is refused *)
  let placed = List.map (fun ((ii : Ir.instance), pr) -> (ii.i_name, pr, placement ~copies:ir.copies ii)) prs in
  let phn = function Ir.Ui i -> Printf.sprintf "ui%d" i | Uo i -> Printf.sprintf "uo%d" i | Uio i -> Printf.sprintf "uio%d" i in
  let err =
    match (Co.Wiring.shared_drive placed, Co.Wiring.shared_port placed) with
    | Some (ph, names), _ -> Some (Printf.sprintf "pin %s driven by %s (one driver a pin: tie two pins on the board)" (phn ph) (String.concat " and " names))
    | None, Some (ph, names) -> Some (Printf.sprintf "pin %s a port of %s (one port user a pin: a chip pin is one port; tie two pins on the board)" (phn ph) (String.concat " and " names))
    | None, None -> err
  in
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
  (* the word budget: past it (the program's words, less [reserve] for the
     boot and the first starts' copies), the core instances share code
     (Core_lower.share_code), the largest first, each kept only if its
     slots stay; CORE_SHARE=1 shares every one *)
  let reserve = 48 in
  let words_of l = List.fold_left (fun a ((i : Jscompile.Barrel.inst), _) -> a + i.a_words) 0 l in
  let force = Sys.getenv_opt "CORE_SHARE" = Some "1" in
  let insts =
    if (not force) && words_of insts <= Jscompile.Barrel_image.prog_words - reserve then insts
    else
      let order = List.sort (fun (_, (a : Jscompile.Barrel.inst)) (_, b) -> compare b.a_words a.a_words) (List.mapi (fun k (i, _) -> (k, i)) insts) in
      let rank = function Some k -> k | None -> 9 in
      List.fold_left
        (fun cur (k, _) ->
          if (not force) && words_of cur <= Jscompile.Barrel_image.prog_words - reserve then cur
          else
            match (List.nth cur k, List.nth cores k) with
            | (_, Some (c : compiled)), (ii, Some (pr, min_period)) ->
                let c' = compile ~min_period ?packed ~share:true ~copies:ir.copies ~board ii pr in
                if Sys.getenv_opt "CORE_SHARE_DEBUG" <> None then
                  Printf.eprintf "share %s: words %d -> %d, slots %s -> %s%s %s\n" ii.i_name c.inst.a_words c'.inst.a_words
                    (match c.slots with Some k -> string_of_int k | None -> ">8") (match c'.slots with Some k -> string_of_int k | None -> ">8")
                    (match c'.inst.error with Some m -> " " ^ m | None -> "") c'.why;
                if c'.inst.error = None && c'.inst.a_words < c.inst.a_words && rank c'.slots <= rank c.slots then List.mapi (fun j x -> if j = k then (c'.inst, Some c') else x) cur else cur
            | _ -> cur)
        insts order
  in
  (insts, (if List.for_all (( = ) 0) words then [] else words), rows)

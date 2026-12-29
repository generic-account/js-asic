(* A core process placed like an old instance, as the image builder takes
   it (Barrel.inst): the old instance gives the pins' chip ports and the
   host interface's IR ids (the image's regs, FIFOs and pins are the old
   process's, by name), the core process the code (core_lower.ml), the
   schedule check (core_time.ml) its slots. *)
open Protodsl
module B = Js_asic.Bisa
module Co = Jscore.Core

let port_of_phys = function Ir.Ui i -> B.port_of_pin ~bank:0 i | Uo i -> B.port_of_pin ~bank:1 i | Uio i -> B.port_of_pin ~bank:2 i

let place ?(min_period = []) (ii : Ir.instance) : Core_lower.place =
  let regs = Jscompile.Barrel_image.regs_of ii.process in
  let chans = Jscompile.Barrel_image.chans_of ii.process in
  {
    port =
      (fun (p : Co.pin) ->
        match List.find_opt (fun ((q : Ir.pin), _) -> q.pin_name = p.p_name) ii.pins with
        | Some (_, ph) -> port_of_phys ph
        | None -> raise (Core_lower.Unsupported (Printf.sprintf "pin %s: not placed by %s" p.p_name ii.i_name)));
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

type compiled = { inst : Jscompile.Barrel.inst; prog : Core_lower.program option; slots : int option; why : string }

let compile ?min_period ~board (ii : Ir.instance) (pr : Co.process) =
  let base = { Jscompile.Barrel.board; name = ii.i_name; process = ii.process.p_name; lowered = None; error = None; a_words = 0; slots_a = None; alone_a = None; hot_a = None; roundtrip = [] } in
  match missing ii pr with
  | _ :: _ as l -> { inst = { base with error = Some ("core: host names missing: " ^ String.concat ", " l) }; prog = None; slots = None; why = "" }
  | [] -> (
      match Core_lower.lower (place ?min_period ii) pr with
      | exception Core_lower.Unsupported m -> { inst = { base with error = Some ("core: " ^ m) }; prog = None; slots = None; why = "" }
      | pg ->
          let slots, r = Core_time.slots pg in
          let n = Array.length pg.ops in
          {
            inst =
              { base with
                lowered = Some pg.result;
                a_words = n;
                slots_a = slots;
                (* past 8 at the check: the image runs it at 8, late (a gap) *)
                alone_a = (match slots with None -> Some 8 | s -> s);
                roundtrip = Jscompile.Barrel.roundtrip_a pg.ops };
            prog = Some pg;
            slots;
            why = (if r.ok then "" else r.why);
          })

(* A board: core programs placed on the chip's pins (W10a). The one
   definition of a board is its programs: each program's pins (Core.process
   [pins], with their directions) are placed on chip pins by [place], in
   order, so a board has no pin list of its own. The only extra a board
   states is wiring between its instances, and only where it has more than
   one: [ties], each a set of instance pins joined outside the chip (a bus
   of two nodes, a shared clock, a pair's loopback), every pin on a chip pin
   of its own (Core.Wiring: one driver and one port user a chip pin).

   Chip pins are numbered as the bench and the interpreter number them
   (index): ui k = k, uo k = 8 + k, uio k = 16 + k. The program's pins are
   those the host SPI does not take (Bhost.port_of_phys): ui 0..4, uo
   0..6, uio 0..7. [place]: an [`In] pin takes the next free ui, an [`Out]
   pin the next free uo, an [`Od] / [`Io] pin the next free uio (each
   bank, once full, spills to uio). *)

type inst = { name : string; (* the instance's name: its program's, or name#k for the k-th copy (k >= 2) *)
              key : string; (* the registry's name of the program *)
              pr : Core.process;
              at : (string * int) list (* each pin's chip pin (index), by pin name *) }

type t = { b_name : string; insts : inst list; ties : (string * string) list list (* (instance, pin) sets joined outside the chip *) }

let pin_name i = if i < 8 then Printf.sprintf "ui%d" i else if i < 16 then Printf.sprintf "uo%d" (i - 8) else Printf.sprintf "uio%d" (i - 16)
let ui = List.init 5 Fun.id
let uo = List.init 7 (fun k -> 8 + k)
let uio = List.init 8 (fun k -> 16 + k)

exception Full of string

(* a coder's lane group (Core: a lead pin and 3 lanes): the chip's one
   group is uio 0 (the lead) and uio 1..3 *)
let lane_group (pr : Core.process) =
  let rec stmts l = List.concat_map (fun s -> s :: (match s with Core.If (_, a, b) -> stmts a @ stmts b | _ -> [])) l in
  List.concat_map (fun (t : Core.transaction) -> List.concat_map (fun (b : Core.block) -> stmts b.body) t.blocks) pr.transactions
  |> List.find_map (function Core.Config (lead, (c : Core.coder)) when c.lanes <> [] -> Some (lead :: c.lanes) | _ -> None)

(* place [prs] (registry name, process) in order: the chip pins of each
   (a lane group first, at uio 0..3) *)
let place (prs : (string * Core.process) list) =
  let used = Hashtbl.create 24 in
  let take bank =
    match List.find_opt (fun i -> not (Hashtbl.mem used i)) (bank @ uio) with
    | Some i -> Hashtbl.replace used i (); i
    | None -> raise (Full "no free chip pin")
  in
  let count = Hashtbl.create 4 in
  List.map
    (fun (key, (pr : Core.process)) ->
      let k = 1 + Option.value ~default:0 (Hashtbl.find_opt count pr.pr_name) in
      Hashtbl.replace count pr.pr_name k;
      let name = if k = 1 then pr.pr_name else Printf.sprintf "%s#%d" pr.pr_name k in
      let lanes =
        match lane_group pr with
        | Some g when List.for_all (fun i -> not (Hashtbl.mem used i)) [ 16; 17; 18; 19 ] ->
            List.mapi (fun k (p : Core.pin) -> Hashtbl.replace used (16 + k) (); (p.p_name, 16 + k)) g
        | _ -> []
      in
      let at = List.map (fun ((p : Core.pin), dir) -> (p.p_name, match List.assoc_opt p.p_name lanes with Some i -> i | None -> take (match dir with `In -> ui | `Out -> uo | `Od | `Io -> uio))) pr.pins in
      { name; key; pr; at })
    prs

let make ?(ties = []) b_name prs = { b_name; insts = place prs; ties }

let inst b name = match List.find_opt (fun i -> i.name = name) b.insts with Some i -> i | None -> invalid_arg (Printf.sprintf "Board %s: no instance %s" b.b_name name)
let phys b (i, p) = match List.assoc_opt p (inst b i).at with Some x -> x | None -> invalid_arg (Printf.sprintf "Board %s: no pin %s.%s" b.b_name i p)

(* every chip pin with its instance pins: the board's nets inside one chip
   (a tie joins several chip pins: the bench resolves it as one net) *)
let ties_phys b = List.map (fun l -> List.map (phys b) l) b.ties

(* (instance name, process, its chip pin of a pin) as Core.Wiring takes them *)
let placed b = List.map (fun i -> (i.name, i.pr, fun (p : Core.pin) -> List.assoc_opt p.p_name i.at)) b.insts

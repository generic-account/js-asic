(* Conditions (isa.ml section 4): sources, watched conditions (a source,
   or a slot's LUT16 of at most 4 sources), stables, thresholds and the CP
   copies of run-time lengths. *)
open Protodsl.Ir
open Target
module I = Js_asic.Isa

let rec uninverted x = match x.e with Op ("~:", [ a ]) -> uninverted a | _ -> x
let rec inverted x = match x.e with Op ("~:", [ a ]) -> not (inverted a) | _ -> false
let is_const x = match x.e with Const _ -> true | _ -> false

(* A run-time length's CP copy: its first entry (one per 16 bits). A var
   is copied; an expression's own register is. *)
let copy env x =
  match index_of "" ( = ) env.copies x with
  | Some _ ->
      let rec at i = function [] -> assert false | y :: r -> if y = x then i else at (i + chunks y.width) r in
      at 0 env.copies
  | None ->
      let at = List.fold_left (fun s y -> s + chunks y.width) 0 env.copies in
      env.copies <- env.copies @ [ x ];
      at

(* The RF words a copy follows. *)
let copy_sources env x =
  match x.e with
  | Reg (_, _, id) -> words_of env id
  | _ -> (
      match own_of env x with
      | Some o -> List.init (chunks x.width) (fun k -> I.R (o.at + k))
      | None -> unsupported "a run-time length %s has no register of its own" (Irshow.expr x))

let threshold env ci w =
  match List.assoc_opt ci env.thresholds with
  | Some w' when w' = w -> ()
  | Some w' -> unsupported "channel %d: thresholds %s and %s" ci (Irshow.expr w) (Irshow.expr w')
  | None ->
      env.thresholds <- env.thresholds @ [ (ci, w) ];
      if not (is_const w) then ignore (copy env w)

let has env c w =
  let ci = chan env c in
  if const_value w = Some 1 then I.Has ci
  else (
    threshold env ci w;
    I.Has_thr ci)

(* A leaf input: its source, and whether the leaf is its complement. *)
let rec leaf env x : I.source * bool =
  match x.e with
  | Is (p, l) -> (I.Level (local_pin env p), l = Low)
  | Rises p -> (I.Rises (local_pin env p), false)
  | Falls p -> (I.Falls (local_pin env p), false)
  | Has_data (c, w) | Has_room (c, w) -> (has env c w, false)
  | Stable _ -> (I.Stable (stable env x), false)
  | Reg (_, _, id) when x.width = 1 -> (I.Flag (flag_of env id), false)
  | Const "1" -> (I.True, false)
  | Const "0" -> (I.False, false)
  | _ -> unsupported "%s is not a condition input" (Irshow.expr x)

(* The leaves of a combination of &: |: ^: ~:. *)
and leaves x = match x.e with Op (("&:" | "|:" | "^:" | "~:"), l) -> List.concat_map leaves l | _ -> [ x ]

and combined x = match (uninverted x).e with Op (("&:" | "|:" | "^:"), _) -> true | _ -> false

(* Evaluate a combination, a leaf's value from [value]. *)
and eval value x =
  match x.e with
  | Op ("&:", [ a; b ]) -> eval value a && eval value b
  | Op ("|:", [ a; b ]) -> eval value a || eval value b
  | Op ("^:", [ a; b ]) -> eval value a <> eval value b
  | Op ("~:", [ a ]) -> not (eval value a)
  | _ -> value x

and watched env c : I.cond =
  if combined c then
    let u = uninverted c in
    let srcs = List.map (leaf env) (leaves u) in
    let inputs = List.sort_uniq compare (List.filter (fun s -> s <> I.True && s <> I.False) (List.map fst srcs)) in
    if List.length inputs > Protodsl.Chip.inputs then unsupported "%s: %d inputs" (Irshow.expr c) (List.length inputs);
    let lut =
      List.fold_left
        (fun acc idx ->
          let value x =
            let s, inv = leaf env x in
            let v = match s with I.True -> true | I.False -> false | _ -> idx land (1 lsl Option.get (index_of "" ( = ) inputs s)) <> 0 in
            v <> inv
          in
          if eval value u then acc lor (1 lsl idx) else acc)
        0 (List.init 16 Fun.id)
    in
    let i =
      match List.find_index (fun (x, _, _) -> x = u) env.slots with
      | Some i -> i
      | None ->
          env.slots <- env.slots @ [ (u, inputs, lut) ];
          List.length env.slots - 1
    in
    if i >= env.p.slots then unsupported "%d slots; the engine has %d" (i + 1) env.p.slots;
    { I.inv = inverted c; src = I.Slot i }
  else
    let s, inv = leaf env (uninverted c) in
    { I.inv = inv <> inverted c; src = s }

and stable env x =
  match List.find_index (fun (y, _, _) -> y = x) env.stables with
  | Some i -> i
  | None -> (
      match x.e with
      | Stable (c, t) ->
          let input = watched env c in
          (match t with Cycles_of (y, _) -> ignore (copy env y) | Cycles _ -> ());
          env.stables <- env.stables @ [ (x, input, t) ];
          let i = List.length env.stables - 1 in
          if i >= env.p.stables then unsupported "%d stables; the engine has %d" (i + 1) env.p.stables;
          i
      | _ -> assert false)

(* A 1-bit value the ALU reads directly as a source (BR's C, FOP's x y,
   BSET's V, MUX's C), if it is one: a flag, a pin, an edge, a stable, a
   channel status, a constant. *)
let direct env x : I.cond option =
  let u = uninverted x in
  if x.width <> 1 then None
  else
    match u.e with
    | Is _ | Rises _ | Falls _ | Has_data _ | Has_room _ | Stable _ | Const _ ->
        let s, inv = leaf env u in
        Some { I.inv = inv <> inverted x; src = s }
    | Reg (_, _, id) -> Some { I.inv = inverted x; src = I.Flag (flag_of env id) }
    | _ -> None

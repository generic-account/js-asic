(* Shared code for repeated op sequences of a lowered barrel program
   (after Barrel_opt):
   - a sequence ending in a jump, RET, DONE or FAIL (an error path's tail,
     a state's end): one copy stays, the others become a JMP to it;
   - a straight sequence (no jump inside): a subroutine (CALL; the body;
     RET), when that saves words.
   Sharing adds a JMP (tails) or a CALL and a RET (subroutines) to a path,
   so only code off the timed paths is shared (Barrel_lower marks the timed
   ops; a tail may keep one timed copy in place). There is one CALL level
   (LR), so no subroutine is called from code a CALL reaches (bit
   subroutines) and no body holds a CALL. *)
module B = Js_asic.Bisa
module C = Barrel_code

type kind = Tail | Sub

let terminal (o : B.op) = match o with Jmp _ | B { cc = Always; _ } | Ret | Done | Fail _ -> true | _ -> false

(* code a CALL reaches: from each CALL target, along the flow to RET *)
let in_subroutine (a : C.ins array) =
  let n = Array.length a in
  let lab = Hashtbl.create 64 in
  Array.iteri (fun i x -> match x with C.Lab l -> Hashtbl.replace lab l i | Op _ -> ()) a;
  let seen = Array.make n false in
  let rec walk i =
    if i < n && not seen.(i) then (
      seen.(i) <- true;
      match a.(i) with
      | C.Lab _ -> walk (i + 1)
      | Op o -> (
          (match o with B { target; _ } | Bi { target; _ } | Jmp { target } -> walk (Hashtbl.find lab target) | _ -> ());
          match o with Jmp _ | B { cc = Always; _ } | Ret | Done | Fail _ -> () | _ -> walk (i + 1)))
  in
  Array.iter (function C.Op (Call { target }) -> walk (Hashtbl.find lab target) | _ -> ()) a;
  seen

let run ~(timed : B.op -> bool) (l : C.ins list) =
  let a = ref (Array.of_list l) in
  let next_label = ref (List.fold_left (fun m x -> match x with C.Lab l -> max m l | Op o -> (match C.target o with Some t -> max m t | None -> m)) 0 l + 1) in
  let bodies = ref [] in
  let changed = ref true in
  while !changed do
    changed := false;
    let arr = !a in
    let n = Array.length arr in
    let sub = in_subroutine arr in
    let op i = match arr.(i) with C.Op o -> Some o | Lab _ -> None in
    let best = ref None in
    (* windows of len ops at i: no label inside, no jump but a last terminal *)
    for len = 2 to 48 do
      let tbl = Hashtbl.create 256 in
      for i = 0 to n - len do
        let ok = ref true and k = ref Tail in
        for j = i to i + len - 1 do
          match op j with
          | None -> ok := false
          | Some o ->
              if j = i + len - 1 then (if not (terminal o) then if B.jumps o then ok := false else k := Sub)
              else if B.jumps o then ok := false
        done;
        if !ok then
          let key = List.init len (fun j -> Option.get (op (i + j))) in
          match Hashtbl.find_opt tbl key with
          | Some (kd, occ) -> Hashtbl.replace tbl key (kd, i :: occ)
          | None -> Hashtbl.replace tbl key (!k, [ i ])
      done;
      Hashtbl.iter
        (fun key (kd, occ) ->
          let occ = List.rev occ in
          (* non-overlapping *)
          let occ = List.rev (List.fold_left (fun acc i -> match acc with j :: _ when i < j + len -> acc | _ -> i :: acc) [] occ) in
          let is_timed i = List.exists (fun j -> match op j with Some o -> (not (B.jumps o)) && timed o | None -> false) (List.init len (fun j -> i + j)) in
          let gain, sites =
            match kd with
            | Tail ->
                (* the copy kept: a timed one if any (at most one) *)
                let t, u = List.partition is_timed occ in
                if List.length t > 1 then (0, [])
                else
                  let keep, others = match t with [ x ] -> (x, u) | _ -> (List.hd u, List.tl u) in
                  ((List.length others * (len - 1)), keep :: others)
            | Sub ->
                let ok = List.filter (fun i -> (not (is_timed i)) && not (List.exists (fun j -> sub.(j)) (List.init len (fun j -> i + j)))) occ in
                let k = List.length ok in
                if List.exists (function B.Call _ | Ret -> true | _ -> false) key then (0, []) else ((k * len) - (len + 1) - k, ok)
          in
          let sites_ok = match kd with Tail -> List.length sites >= 2 | Sub -> List.length sites >= 2 in
          if gain > 0 && sites_ok then
            match !best with Some (g, _, _, _) when g >= gain -> () | _ -> best := Some (gain, kd, len, sites))
        tbl
    done;
    match !best with
    | None -> ()
    | Some (_, kd, len, sites) ->
        changed := true;
        let lab = !next_label in
        incr next_label;
        let out = ref [] in
        let skip = ref 0 in
        let first = List.hd sites in
        Array.iteri
          (fun i x ->
            if !skip > 0 then decr skip
            else if List.mem i sites then (
              match kd with
              | Tail ->
                  if i = first then (
                    out := x :: C.Lab lab :: !out)
                  else (
                    out := C.Op (B.Jmp { target = lab }) :: !out;
                    skip := len - 1)
              | Sub ->
                  if i = first then bodies := (lab, List.init len (fun j -> arr.(i + j))) :: !bodies;
                  out := C.Op (B.Call { target = lab }) :: !out;
                  skip := len - 1)
            else out := x :: !out)
          arr;
        let code = List.rev !out in
        (* subroutine bodies go at the end (as code, so they are windows too) *)
        let code =
          match kd with
          | Sub -> (
              match !bodies with (l, body) :: rest -> bodies := rest; code @ [ C.Lab l ] @ body @ [ C.Op B.Ret ] | [] -> code)
          | Tail -> code
        in
        a := Array.of_list code
  done;
  Array.to_list !a

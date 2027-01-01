(* The certificate's invariants (docs/studies/certify.md 2.3): per ISA
   pc, what the schedule check (Core_time) knows on every state it
   reaches there, at the image's slot count:
   - a register's range: its known value (a loop counter: kv), hulled
     over the states; a register some state knows nothing of has none;
   - T's range after now (the check's lnow): an At's or a Within's
     deadline, when every state has one;
   - a var's home register, where live, within the var's width;
   - the registers dead at the pc (Core_time.live_regs: written before
     read on every path from it): any value.
   Hints only: the validator (verif/cert/cc.ml) starts a cut's mode at
   them (joined with the state that made it), so a loop's registers start
   at their fixed point instead of climbing one join at a time; every cut is still
   checked covered by its mode, so a wrong hint costs precision or time,
   never soundness. *)

module T = Core_time

type hint = { pc : int; slot : string; lo : int; hi : int }

let infer ?(pr : Jscore.Core.process option) (pg : Core_lower.program) k =
  let tbl : (int, (string * (int * int)) list list) Hashtbl.t = Hashtbl.create 64 in
  let obs (s : T.st) =
    let regs =
      List.map (fun (r, v) -> (Printf.sprintf "r%d" r, (v, v))) s.kv
    in
    let tt = match s.tT with Some (v, sp) when v < T.inf / 2 -> [ ("T", (v - s.lnow, v + sp - s.lnow)) ] | _ -> [] in
    Hashtbl.replace tbl s.pc ((regs @ tt) :: (try Hashtbl.find tbl s.pc with Not_found -> []))
  in
  T.observe := Some obs;
  (try ignore (T.run pg k ~roots:(T.roots pg)) with e -> T.observe := None; raise e);
  T.observe := None;
  let live, _ = T.live_regs pg in
  let widths =
    match pr with
    | None -> []
    | Some pr ->
        List.filter_map
          (fun (r : Jscore.Core.reg) ->
            match List.assoc_opt r.r_name pg.homes with
            | Some h when String.length h = 2 && h.[0] = 'r' -> Some (int_of_string (String.sub h 1 1), r.r_width)
            | _ -> None)
          pr.regs
  in
  let wh = List.concat (List.init (Array.length live) (fun pc -> List.filter_map (fun (k, w) -> if live.(pc) land (1 lsl k) <> 0 then Some { pc; slot = Printf.sprintf "r%d" k; lo = 0; hi = (1 lsl w) - 1 } else None) widths)) in
  wh @ Hashtbl.fold
    (fun pc sts acc ->
      match sts with
      | [] -> acc
      | s0 :: rest ->
          let hull =
            List.fold_left
              (fun h s -> List.filter_map (fun (n, (lo, hi)) -> match List.assoc_opt n s with Some (l, u) -> Some (n, (min lo l, max hi u)) | None -> None) h)
              s0 rest
          in
          List.map (fun (slot, (lo, hi)) -> { pc; slot; lo; hi }) hull @ acc)
    tbl []
  |> List.sort compare

(* per pc the registers (bits 0..7) no path from it reads before writing *)
let dead (pg : Core_lower.program) =
  let live, _ = T.live_regs pg in
  Array.to_list live |> List.mapi (fun pc l -> (pc, lnot l land 0xff)) |> List.filter (fun (_, m) -> m <> 0)

(* per pc whether T (bit 0) and the flags (bit 1) are dead: no path from
   it reads them before writing (T: WAIT on T, ADDT T+, AT read it;
   ADDT now+ and SETT write it; the flags: Bisa.effects) *)
let dead_tf (pg : Core_lower.program) =
  let module B = Js_asic.Bisa in
  let n = Array.length pg.ops in
  let rets = List.filter_map Fun.id (List.mapi (fun i o -> match o with B.Call _ -> Some (i + 1) | _ -> None) (Array.to_list pg.ops)) in
  let succ i =
    match pg.ops.(i) with
    | B.Jmp { target } | B.B { cc = Always; target } | B.Call { target } -> [ target ]
    | B.B { target; _ } | B.Bi { target; _ } | B.Dbnz { target; _ } | B.Wait { target; _ } | B.On { target; _ } -> [ i + 1; target ]
    | B.Ret -> rets
    | B.Done | B.Fail _ -> []
    | _ -> [ i + 1 ]
  in
  let use o =
    let e = B.effects o in
    (match o with B.Wait { src0; src1; _ } when src0 = B.src_t || src1 = B.src_t -> 1 | B.Addt { base = 0; _ } | B.At _ -> 1 | _ -> 0) lor if e.rf then 2 else 0
  and def o = (match o with B.Addt { base = 1; _ } | B.Sett _ -> 1 | _ -> 0) lor if (B.effects o).wf then 2 else 0 in
  let live = Array.make n 0 and changed = ref true in
  while !changed do
    changed := false;
    for i = n - 1 downto 0 do
      let out = List.fold_left (fun a j -> if j >= 0 && j < n then a lor live.(j) else a) 0 (succ i) in
      let v = use pg.ops.(i) lor (out land lnot (def pg.ops.(i))) in
      if v <> live.(i) then (live.(i) <- v; changed := true)
    done
  done;
  Array.to_list live |> List.mapi (fun pc l -> (pc, lnot l land 3)) |> List.filter (fun (_, m) -> m <> 0)

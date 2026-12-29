(* Candidate simplifications of a program, biggest first: drop a step or
   item, replace a branch / machine / wait by its parts, simplify an
   expression (a same-width part, a constant), shrink constants and holds,
   drop host pushes. The caller keeps the first candidate that still
   fails the same way, and starts again from it. *)
open Ast

let rec ex e : ex list =
  let w = width e in
  let zero = if e = K (w, 0) then [] else [ K (w, 0) ] in
  let subs =
    match e with
    | Op2 (o, a, b) -> [ a; b ] @ List.map (fun a' -> Op2 (o, a', b)) (ex a) @ List.map (fun b' -> Op2 (o, a, b')) (ex b)
    | Cmp (o, a, b) -> List.map (fun a' -> Cmp (o, a', b)) (ex a) @ List.map (fun b' -> Cmp (o, a, b')) (ex b)
    | Not a -> a :: List.map (fun a' -> Not a') (ex a)
    | Mux2 (s, a, b) -> [ a; b ] @ List.map (fun s' -> Mux2 (s', a, b)) (ex s) @ List.map (fun a' -> Mux2 (s, a', b)) (ex a) @ List.map (fun b' -> Mux2 (s, a, b')) (ex b)
    | Mux (s, l) -> l @ List.map (fun s' -> Mux (s', l)) (ex s)
    | Sh (o, a, k) -> a :: List.map (fun a' -> Sh (o, a', k)) (ex a) @ (if k > 1 then [ Sh (o, a, 1) ] else [])
    | Lsh (o, a, b) -> a :: List.map (fun a' -> Lsh (o, a', b)) (ex a)
    | Cat [ a; b ] -> List.map (fun a' -> Cat [ a'; b ]) (ex a) @ List.map (fun b' -> Cat [ a; b' ]) (ex b)
    | Ures (a, w) -> List.map (fun a' -> Ures (a', w)) (ex a)
    | K (w, v) when v > 1 -> [ K (w, 1); K (w, v / 2) ]
    | _ -> []
  in
  List.filter (fun x -> width x = w && x <> e) (zero @ subs)

(* each way to replace one element of [l] by a list *)
let each f l =
  List.concat
    (List.mapi (fun i x -> List.map (fun r -> List.concat (List.mapi (fun j y -> if i = j then r else [ y ]) l)) (f x)) l)

let rec steps (l : step list) : step list list = each (fun s -> [] :: step s) l

and step (s : step) : step list list =
  match s with
  | Branch (c, a, b) ->
      [ a; b ]
      @ List.map (fun a' -> [ Branch (c, a', b) ]) (steps a)
      @ List.map (fun b' -> [ Branch (c, a, b') ]) (steps b)
      @ List.map (fun c' -> [ Branch (c', a, b) ]) (ex c)
  | Machine { start; states; on } ->
      (* its start state's steps, without the gotos (to this machine: those
         in inner machines stay) *)
      let rec strip l =
        List.filter_map
          (function
            | Goto _ -> None
            | Branch (c, a, b) -> Some (Branch (c, strip a, strip b))
            | Wait (c, Some (t, l)) -> Some (Wait (c, Some (t, strip l)))
            | Send (l, it) -> Some (Send (l, strip_items it))
            | Receive (l, it) -> Some (Receive (l, strip_items it))
            | Hunt (l, h, it) -> Some (Hunt (l, h, strip_items it))
            | s -> Some s)
          l
      and strip_items it =
        List.map
          (function
            | Expect (e, l) -> Expect (e, (match strip l with [] -> [ Fail 1 ] | l -> l))
            | Ibranch (c, a, b) -> Ibranch (c, strip_items a, strip_items b)
            | Crc c -> Crc { c with over = strip_items c.over }
            | Chars c -> Chars { c with cover = strip_items c.cover; celse = Option.map (fun l -> match strip l with [] -> [ Fail 1 ] | l -> l) c.celse }
            | Stuffed s -> Stuffed { s with sover = strip_items s.sover; selse = Option.map (fun l -> match strip l with [] -> [ Fail 1 ] | l -> l) s.selse }
            | Monitored (o, e) -> Monitored (strip_items o, match strip e with [] -> [ Fail 1 ] | l -> l)
            | i -> i)
          it
      in
      (match List.assoc_opt start states with Some l -> [ strip l ] | None -> [])
      @ (if on <> [] then [ [ Machine { start; states; on = [] } ] ] else [])
      @ List.concat_map
          (fun (k, l) -> List.map (fun l' -> [ Machine { start; on; states = List.map (fun (j, b) -> if j = k then (j, l') else (j, b)) states } ]) (steps l))
          states
  | Wait (c, Some (t, l)) ->
      (if l <> [] then [ [ Wait (c, Some (t, [])) ] ] else [])
      @ List.map (fun l' -> [ Wait (c, Some (t, l')) ]) (steps l)
      @ (if t > 1 then [ [ Wait (c, Some (t / 2, l)) ] ] else [])
  | Wait (c, None) -> [ [ Wait (c, Some (100, [])) ] ]
  | Assign (d, e) -> List.map (fun e' -> [ Assign (d, e') ]) (ex e)
  | Push (c, e) -> List.map (fun e' -> [ Push (c, e') ]) (ex e)
  | Hold n -> if n > 1 then [ [ Hold 1 ]; [ Hold (n / 2) ] ] else []
  | Send (l, it) -> List.map (fun it' -> [ Send (l, it') ]) (items it)
  | Receive (l, it) -> List.map (fun it' -> [ Receive (l, it') ]) (items it)
  | Hunt (l, h, it) -> List.map (fun it' -> [ Hunt (l, h, it') ]) (items it)
  | _ -> []

and items (l : item list) : item list list = List.filter (fun x -> x <> []) (each (fun i -> [] :: item i) l)

and item (i : item) : item list list =
  match i with
  | Field (x, Some _) -> [ [ Field (x, None) ] ]
  | Reserved e -> List.map (fun e' -> [ Reserved e' ]) (ex e)
  | Expect (e, l) -> [ [ Reserved e ] ] @ List.map (fun e' -> [ Expect (e', l) ]) (ex e)
  | Ibranch (_, a, b) -> [ a; b ]
  | Crc c -> [ c.over ] @ List.map (fun o -> [ Crc { c with over = o } ]) (items c.over)
  | Chars c -> List.map (fun o -> [ Chars { c with cover = o } ]) (items c.cover) @ (if c.parity <> None then [ [ Chars { c with parity = None } ] ] else [])
  | Stuffed s -> [ s.sover ]
  | Skip k -> if k > 1 then [ [ Skip 1 ] ] else []
  | Stream (c, k) -> if k > 1 then [ [ Stream (c, 1) ] ] else []
  | Monitored (o, _) -> [ o ]
  | Field (_, None) -> []

(* in pair mode the receiver mirrors the sender's frame: shrink them
   together is not attempted; each process shrinks alone *)
let program (p : prog) : prog list =
  let procs =
    List.concat
      (List.mapi
         (fun k pc -> List.map (fun b -> { p with procs = List.mapi (fun j q -> if j = k then { pc with body = b } else q) p.procs }) (steps pc.body))
         p.procs)
  in
  let host =
    (match p.host.pushes with [ (c, _ :: _) ] -> [ { p with host = { p.host with pushes = [ (c, []) ] } } ] | _ -> [])
    @ List.filter_map
        (fun (n, v) -> if v = 0 then None else Some { p with host = { p.host with writes = List.map (fun (m, x) -> if m = n then (m, 0) else (m, x)) p.host.writes } })
        p.host.writes
  in
  let lines = if List.exists (fun l -> l.period <> 20) p.lines then [ { p with lines = List.map (fun x -> { x with period = 20 }) p.lines } ] else [] in
  List.map Ast.prune_prog (procs @ lines @ host)

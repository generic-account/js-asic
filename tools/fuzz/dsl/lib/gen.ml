(* Random programs over Ast's fixed declarations. Two shapes:
   - single: one process (pa) of random steps: assignments, pushes, pops,
     holds, drives, branches, waits, sends, receives, machines with
     forward gotos and counted back edges (the 3-bit var n), ~on entries;
   - pair: a sender (pa) sending one random frame shape K+1 times, a
     receiver (pb) receiving the mirrored frame each time (on the
     loopback uo0 -> ui0) and pushing what it read.
   Every input is the program's own output looped back (uo0 -> ui0, uo1 ->
   ui1, uio0 read back), so what a program sees depends on its own order of
   events, not on a fixed bench waveform it could race. *)
open Ast

(* FUZZ_AVOID=a,b,..: keep known bugs out of the programs, so that they
   do not mask others (the findings' tags, docs in the fuzzer's report):
   - rx1first: a receive whose first item is 1 bit, with items after it;
   - crc_lsb: a crc on an Lsb_first line;
   - crc_const: reserved / expect constants inside a sent crc. *)
let avoid = match Sys.getenv_opt "FUZZ_AVOID" with Some s -> String.split_on_char ',' s | None -> []
let avoids k = List.mem k avoid

let rec has_crc l = List.exists (function Crc _ -> true | Ibranch (_, a, b) -> has_crc a || has_crc b | Chars { cover; _ } -> has_crc cover | Stuffed { sover; _ } -> has_crc sover | _ -> false) l



type ctx = {
  rs : Random.State.t;
  readable : string list;
  writable : string list;
  loopv : string;
  out : string;
  watch_pins : string list;
  states : int; (* of the nearest machine (0: none) *)
  cur : int;
  tx : string option;
  rx : string option;
  inq : bool;
  drives : bool;
  od : bool; (* an open-drain line l3 on uio0 (tx and rx: read back) *)
}

let int ctx n = Random.State.int ctx.rs n
let pick ctx l = List.nth l (int ctx (List.length l))
let chance ctx p = Random.State.float ctx.rs 1.0 < p

(* weighted choice *)
let choose ctx (l : (int * (unit -> 'a)) list) =
  let tot = List.fold_left (fun s (w, _) -> s + w) 0 l in
  let k = int ctx tot in
  let rec go k = function (w, f) :: r -> if k < w then f () else go (k - w) r | [] -> assert false in
  go k l

let const ctx w =
  let v =
    match int ctx 4 with
    | 0 -> 0
    | 1 -> (1 lsl w) - 1
    | 2 -> 1
    | _ -> Random.State.int ctx.rs (1 lsl min w 29)
  in
  K (w, v land ((1 lsl w) - 1))

let regs_of ctx w = List.filter (fun n -> reg_width n = w) ctx.readable
let wider ctx w = List.filter (fun n -> reg_width n > w) ctx.readable

let rec gen_ex ctx w d =
  let leaf () =
    match regs_of ctx w with
    | [] -> const ctx w
    | l -> if chance ctx 0.7 then R (pick ctx l) else const ctx w
  in
  if d <= 0 || chance ctx 0.25 then leaf ()
  else
    let d' = d - 1 in
    let opts =
      [ (4, fun () -> Op2 (pick ctx [ "&:"; "|:"; "^:"; "+:"; "-:" ], gen_ex ctx w d', gen_ex ctx w d'));
        (1, fun () -> Not (gen_ex ctx w d'));
        (2, fun () -> Mux2 (gen_cond ctx d', gen_ex ctx w d', gen_ex ctx w d')) ]
      @ (if wider ctx w <> [] then
           [ (2, fun () -> let n = pick ctx (wider ctx w) in let lo = int ctx (reg_width n - w + 1) in Sel (R n, lo + w - 1, lo)) ]
         else [])
      @ (if w >= 2 then
           [ (2, fun () -> let a = 1 + int ctx (w - 1) in Cat [ gen_ex ctx a d'; gen_ex ctx (w - a) d' ]);
             (2, fun () -> Sh (pick ctx [ "sll"; "srl" ], gen_ex ctx w d', 1 + int ctx (w - 1)));
             (1, fun () -> Lsh (pick ctx [ "sll"; "srl" ], gen_ex ctx w d', if chance ctx 0.5 then R (if List.mem "d" ctx.readable then "d" else "rd") else Sel (gen_ex ctx 8 0, 2, 0))) ]
         else [])
      @ [ (1, fun () -> let s = if w = 1 then 1 else pick ctx [ 1; 2 ] in Mux (gen_ex ctx s 0, List.init (1 + int ctx (1 lsl s)) (fun _ -> gen_ex ctx w d') |> fun l -> if List.length l < 2 then l @ [ leaf () ] else l));
          (1, fun () -> let w' = pick ctx [ 1; 3; 4; 8; 16 ] in Ures (gen_ex ctx w' d', w)) ]
      @ if w = 1 then [ (4, fun () -> gen_cond ctx d') ] else []
    in
    choose ctx opts

and gen_cond ctx d =
  choose ctx
    [ (3, fun () -> let w = pick ctx [ 1; 4; 8; 16 ] in Cmp (pick ctx [ "==:"; "<>:"; "<:"; ">:"; "<=:"; ">=:" ], gen_ex ctx w (d - 1), gen_ex ctx w (d - 1)));
      (2, fun () -> match regs_of ctx 1 with [] -> K (1, 1) | l -> R (pick ctx l));
      (1, fun () -> let n = pick ctx (wider ctx 1) in let b = int ctx (reg_width n) in Sel (R n, b, b)) ]

(* a watched condition: pins, edges, 1-bit vars, has_data *)
let gen_watch ctx =
  let input () =
    choose ctx
      ((List.map (fun p -> (3, fun () -> Is (p, chance ctx 0.5))) ctx.watch_pins)
      @ List.map (fun p -> (1, fun () -> pick ctx [ Rises p; Falls p ])) ctx.watch_pins
      @ (match List.filter (fun n -> reg_width n = 1 && reg_kind n = Var) ctx.readable with [] -> [] | l -> [ (1, fun () -> R (pick ctx l)) ])
      )
  in
  choose ctx
    ([ (4, input); (1, fun () -> Not (input ())); (2, fun () -> Op2 (pick ctx [ "&:"; "|:" ], input (), input ())) ]
    @ (if ctx.inq then [ (1, fun () -> Has_data "inq") ] else [])
    @ if ctx.watch_pins <> [] then [ (1, fun () -> Stable (Is (pick ctx ctx.watch_pins, chance ctx 0.5), pick ctx [ 3; 10; 50; 200 ])) ] else [])

let rec has_pin = function
  | Is _ | Rises _ | Falls _ -> true
  | Not a -> has_pin a
  | Op2 (_, a, b) -> has_pin a || has_pin b
  | _ -> false

let fail_or_goto ctx = if ctx.states > 1 && chance ctx 0.6 then [ Goto (ctx.cur + 1 + int ctx (max 1 (ctx.states - ctx.cur - 1)) |> min (ctx.states - 1)) ] else [ Fail (1 + int ctx 3) ]

let field_regs ctx = List.filter (fun n -> reg_width n <= 16 && n <> ctx.loopv) ctx.readable

let gen_field ctx =
  let x = pick ctx (field_regs ctx) in
  let w = reg_width x in
  if w > 1 && chance ctx 0.2 then Field (x, Some (1 + int ctx (w - 1))) else Field (x, None)

let rec gen_items ctx ~pair n =
  List.init n (fun _ ->
      choose ctx
        ([ (5, fun () -> gen_field ctx);
           (2, fun () -> Reserved (const ctx (1 + int ctx 8)));
           (1, fun () -> Expect (const ctx (1 + int ctx 8), fail_or_goto ctx));
           (1, fun () -> Crc { cw = 1; poly = 1; init = 0; ok = None; over = [ gen_field ctx ] });
           (1, fun () -> Crc { cw = 8; poly = 0x07; init = pick ctx [ 0; 0xff ]; ok = None; over = gen_items ctx ~pair (1 + int ctx 2) |> List.filter (function Field _ | Reserved _ -> true | _ -> false) |> fun l -> if l = [] then [ gen_field ctx ] else l });
           (1, fun () -> Stuffed { after = 3 + int ctx 4; selse = None; sover = [ gen_field ctx ] });
           (1, fun () -> Skip (1 + int ctx 3)) ]
        @ (if ctx.inq then [ (1, fun () -> Stream ("inq", 1 + int ctx 2)) ] else [])
        @ if pair then [] else [ (1, fun () -> Ibranch (gen_cond ctx 1, [ gen_field ctx ], [ Reserved (const ctx (1 + int ctx 4)) ])) ]))

let gen_chars ctx =
  let eight = List.filter (fun n -> reg_width n = 8) (field_regs ctx) and sixteen = List.filter (fun n -> reg_width n = 16) (field_regs ctx) in
  let cover =
    choose ctx
      ([ (3, fun () -> [ Field (pick ctx eight, None) ]); (1, fun () -> [ Field (pick ctx eight, None); Field (pick ctx eight, None) ]) ]
      @ if sixteen <> [] then [ (1, fun () -> [ Field (pick ctx sixteen, None) ]) ] else [])
  in
  Chars { parity = pick ctx [ None; Some `Even; Some `Odd ]; stop = 1 + int ctx 2; cok = None; celse = None; cover }

let gen_frame ctx ~pair =
  if chance ctx 0.2 then [ gen_chars ctx ] else gen_items ctx ~pair (1 + int ctx 3)

let rec gen_steps ctx d n = List.concat (List.init n (fun _ -> gen_step ctx d))

and gen_step ctx d =
  let dest () = pick ctx ctx.writable in
  choose ctx
    ([ (6, fun () -> let x = dest () in [ Assign ([ x ], gen_ex ctx (reg_width x) 2) ]);
       (1, fun () ->
         let x = dest () and y = dest () in
         if x = y then [] else [ Assign ([ x; y ], gen_ex ctx (reg_width x + reg_width y) 1) ]);
       (4, fun () -> let w = pick ctx [ 1; 3; 4; 8; 16 ] in [ Push (ctx.out, if w = 16 then gen_ex ctx 16 2 else Ures (gen_ex ctx w 2, 16)) ]);
       (2, fun () -> [ Hold (pick ctx [ 1; 2; 3; 5; 10; 17; 40; 100 ]) ]);
       ((if ctx.drives then 2 else 0), fun () -> [ Drive ("o1", pick ctx [ Lo; Hi ]); Hold (pick ctx [ 1; 4; 20 ]) ]);
       ((if ctx.drives then 1 else 0), fun () -> [ Drive ("io", pick ctx [ Lo; Rel ]); Hold (pick ctx [ 1; 4; 20 ]) ]);
       (2, fun () ->
         let c = gen_watch ctx in
         if has_pin c && chance ctx 0.3 then [ Wait (c, None) ]
         else [ Wait (c, Some (pick ctx [ 1; 5; 20; 100; 300 ], if chance ctx 0.5 then gen_steps ctx (d - 1) 1 else [])) ]) ]
    @ (if ctx.inq then [ (1, fun () -> [ Pop ("inq", pick ctx (List.filter (fun n -> reg_width n = 8) ctx.writable)) ]) ] else [])
    @ (match ctx.tx with Some l -> [ (3, fun () -> [ Send (l, gen_frame ctx ~pair:false) ]) ] | None -> [])
    @ (if ctx.od then
         [ (1, fun () ->
             let f = gen_frame ctx ~pair:false in
             [ Send ("l3", if chance ctx 0.5 then [ Monitored (f, fail_or_goto ctx) ] else f) ]) ]
       else [])
    @ (match ctx.rx with
      | Some l ->
          [ (1, fun () ->
              let w = List.filter (fun n -> reg_width n <= 16 && reg_kind n = Var && n <> ctx.loopv) ctx.writable in
              [ Receive (l, List.init (1 + int ctx 2) (fun _ -> Field (pick ctx w, None))) ]) ]
      | None -> [])
    @ (if d > 0 then
         [ (3, fun () -> [ Branch (gen_cond ctx 2, gen_steps ctx (d - 1) (1 + int ctx 3), if chance ctx 0.5 then gen_steps ctx (d - 1) (int ctx 3) else []) ]);
           (2, fun () -> [ gen_machine ctx (d - 1) ]) ]
       else [])
    @ (if ctx.states > 1 && ctx.cur < ctx.states - 1 then [ (1, fun () -> [ Goto (ctx.cur + 1 + int ctx (ctx.states - ctx.cur - 1)) ]) ] else [])
    @ [ (1, fun () -> if chance ctx 0.3 then [ Fail (int ctx 4) ] else []) ])

and gen_machine ctx d =
  let k = 1 + int ctx 3 in
  let states =
    List.init k (fun s ->
        let c = { ctx with states = k; cur = s } in
        let body = gen_steps c d (1 + int ctx 4) in
        let tail =
          choose ctx
            [ (2, fun () -> []);
              (2, fun () -> if s < k - 1 then [ Goto (s + 1 + int ctx (k - s - 1)) ] else []);
              (3, fun () ->
                let back = int ctx (s + 1) in
                [ Branch
                    ( Cmp ("<:", R ctx.loopv, K (3, 1 + int ctx 3)),
                      [ Assign ([ ctx.loopv ], Op2 ("+:", R ctx.loopv, K (3, 1))) ] @ (if chance ctx 0.8 then [ Hold (1 + int ctx 20) ] else []) @ [ Goto back ],
                      [] ) ]) ]
        in
        (s, body @ tail))
  in
  let on = if chance ctx 0.15 && ctx.watch_pins <> [] then [ (gen_watch ctx, int ctx k) ] else [] in
  Machine { start = 0; states; on }

let host ctx = { writes = [ ("p", int ctx 256); ("q", int ctx 65536) ]; pushes = [ ("inq", List.init 8 (fun _ -> int ctx 256)) ] }

let sender_scope = [ "a"; "b"; "c"; "d"; "f"; "g"; "n"; "p"; "q"; "r" ]
let sender_writable = [ "a"; "b"; "c"; "d"; "f"; "g"; "r" ]

let base rs =
  { rs; readable = sender_scope; writable = sender_writable; loopv = "n"; out = "out"; watch_pins = [ "i1"; "io" ]; states = 0; cur = 0; tx = None; rx = None; inq = true; drives = true; od = false }

let line_ctx ctx ~codings =
  let period = pick ctx [ 8; 16; 24; 32; 40; 64; 64; 100; 100; 160; 240 ] in
  { lname = "l0"; tx = Some "o0"; rx = None; period; lsb = chance ctx 0.5; coding = pick ctx codings; clk = None }

let single rs =
  let ctx = base rs in
  let l0 = line_ctx ctx ~codings:[ `Nrz; `Nrz; `Nrz; `Nrzi; `Manchester ] in
  let l2 = { lname = "l2"; tx = None; rx = Some "i1"; period = pick ctx [ 16; 20; 40 ]; lsb = chance ctx 0.5; coding = `Nrz; clk = None } in
  let l3 = { l0 with lname = "l3"; tx = Some "io"; rx = Some "io"; coding = `Nrz; lsb = chance ctx 0.5 } in
  let ctx = { ctx with tx = Some "l0"; rx = (if chance ctx 0.3 then Some "l2" else None); od = chance ctx 0.25 } in
  let body = gen_steps ctx 2 (2 + int ctx 6) in
  let lines = l0 :: (if ctx.rx <> None then [ l2 ] else []) @ if ctx.od then [ l3 ] else [] in
  { procs = [ { pname = "pa"; body } ]; lines; host = host ctx }

(* the receiver's twin of a sender's register, by width *)
let twin k n =
  match reg_width n with
  | 8 -> if k mod 2 = 0 then "ra" else "rb"
  | 16 -> "rc"
  | 4 -> "rd"
  | 1 -> if k mod 2 = 0 then "rf" else "rg"
  | _ -> "rc"

let rec mirror k = function
  | Field (x, b) -> Field (twin k x, b)
  | Reserved e -> Reserved e
  | Expect (e, _) -> Expect (e, [ Goto 1 ])
  | Crc c -> Crc { c with ok = Some "rk"; over = List.mapi (fun j i -> mirror (k + j) i) c.over }
  | Chars c -> Chars { c with cok = Some "rh"; celse = Some [ Goto 1 ]; cover = List.mapi (fun j i -> mirror (k + j) i) c.cover }
  | Stuffed s -> Stuffed { s with selse = Some [ Goto 1 ]; sover = List.mapi (fun j i -> mirror (k + j) i) s.sover }
  | Ibranch _ as i -> i
  | Skip k -> Skip k
  | Stream (_, k) -> Stream ("rin", k)
  | Monitored (o, e) -> Monitored (List.mapi (fun j i -> mirror (k + j) i) o, e)

let rec frame_regs = function
  | Field (x, _) -> [ x ]
  | Crc { ok; over; _ } -> Option.to_list ok @ List.concat_map frame_regs over
  | Chars { cok; cover; _ } -> Option.to_list cok @ List.concat_map frame_regs cover
  | Stuffed { sover; _ } -> List.concat_map frame_regs sover
  | _ -> []

let pair rs =
  let ctx = base rs in
  let l0 = line_ctx ctx ~codings:[ `Nrz ] in
  (* a clocked pair: we clock uo2, the receiver reads ui2 (its loopback) *)
  let clocked = chance ctx 0.3 in
  let l0 = if clocked then { l0 with clk = Some ("o2", false); period = 2 * (4 + int ctx 30) } else l0 in
  let ctx = { ctx with watch_pins = [ "i1" ] } in
  let frame = gen_frame ctx ~pair:true in
  let l0 = if avoids "crc_lsb" && has_crc frame then { l0 with lsb = false } else l0 in
  let l1 = { l0 with lname = "l1"; tx = None; rx = Some "i0"; clk = (if clocked then Some ("i2", true) else None) } in
  let chars = match frame with [ Chars _ ] -> true | _ -> false in
  (* the start bit's fall, then a 1 (a first item of 1 bit is a known bug: rx1first) *)
  let frame = if chars then frame else Reserved (if avoids "rx1first" then K (2, if l0.lsb then 2 else 1) else K (1, 0)) :: frame in
  (* a hunt: the sender's frame has a 4-bit pattern after its start bits; the receiver hunts for it after the fall *)
  let hunt = if (not chars) && (not clocked) && chance ctx 0.3 then Some (K (4, 1 + int ctx 14)) else None in
  let body_items = match frame with s :: rest when not chars -> (Some s, rest) | _ -> (None, frame) in
  let frame = match (hunt, body_items) with Some h, (Some s, rest) -> s :: Reserved h :: rest | _ -> frame in
  let k = 1 + int ctx 3 in
  let bits = match items_bits frame with Some b -> b | None -> 40 in
  let gap = 400 + int ctx 400 in
  let mctx = { ctx with states = 1; cur = 0 } in
  let sender =
    [ Hold 50;
      Machine
        { start = 0;
          on = [];
          states =
            [ ( 0,
                gen_steps { mctx with tx = None } 0 (1 + int ctx 4)
                @ [ Send ("l0", frame); Hold gap; Branch (Cmp ("<:", R "n", K (3, k)), [ Assign ([ "n" ], Op2 ("+:", R "n", K (3, 1))); Goto 0 ], []) ] ) ] } ]
  in
  let rctx =
    { ctx with readable = [ "ra"; "rb"; "rc"; "rd"; "rf"; "rg"; "rn"; "rk"; "rh"; "rr" ]; writable = [ "rr"; "rd"; "rg" ]; loopv = "rn"; out = "rout"; watch_pins = []; inq = false; drives = false; states = 3; cur = 0 }
  in
  let rframe = List.mapi mirror frame in
  let rframe_h = List.mapi mirror (snd body_items) in
  let got = List.sort_uniq compare (List.concat_map frame_regs rframe) in
  let again = Branch (Cmp ("<:", R "rn", K (3, k)), [ Assign ([ "rn" ], Op2 ("+:", R "rn", K (3, 1))); Goto 0 ], []) in
  let recv =
    if chars || clocked then [ Receive ("l1", rframe) ]
    else
      [ Wait (Falls "i0", Some ((bits * l0.period) + gap + 2000, [ Goto 2 ])) ]
      @ match hunt with Some h -> [ Hunt ("l1", h, rframe_h) ] | None -> [ Receive ("l1", rframe) ]
  in
  let receiver =
    [ Machine
        { start = 0;
          on = [];
          states =
            [ (0, recv @ List.map (fun x -> Push ("rout", Ures (R x, 16))) got @ gen_steps { rctx with tx = None; rx = None } 0 (int ctx 3) @ [ again ]);
              (1, [ Push ("rout", K (16, 0xbad)) ] @ List.map (fun x -> Push ("rout", Ures (R x, 16))) got @ [ again ]);
              (2, [ Push ("rout", K (16, 0xe0d)) ]) ] } ]
  in
  { procs = [ { pname = "pa"; body = sender }; { pname = "pb"; body = receiver } ]; lines = [ l0; l1 ]; host = host ctx }

let rec steps_crc l =
  List.exists
    (function
      | Send (_, it) | Receive (_, it) -> has_crc it
      | Branch (_, a, b) -> steps_crc a || steps_crc b
      | Wait (_, Some (_, l)) -> steps_crc l
      | Machine { states; _ } -> List.exists (fun (_, l) -> steps_crc l) states
      | _ -> false)
    l

let rec no_const_in_crc_items l =
  List.map
    (function
      | Crc c -> Crc { c with over = List.map (function Reserved e | Expect (e, _) -> Field ((if width e = 1 then "f" else if width e <= 4 then "d" else "a"), Some (width e)) | i -> i) c.over |> List.map (function Field (x, Some k) when k >= reg_width x -> Field (x, None) | i -> i) }
      | Ibranch (c, a, b) -> Ibranch (c, no_const_in_crc_items a, no_const_in_crc_items b)
      | Chars c -> Chars { c with cover = no_const_in_crc_items c.cover }
      | Stuffed s -> Stuffed { s with sover = no_const_in_crc_items s.sover }
      | i -> i)
    l

let rec map_steps f l =
  List.map
    (fun s ->
      match f s with
      | Branch (c, a, b) -> Branch (c, map_steps f a, map_steps f b)
      | Wait (c, Some (t, l)) -> Wait (c, Some (t, map_steps f l))
      | Machine m -> Machine { m with states = List.map (fun (k, l) -> (k, map_steps f l)) m.states }
      | s -> s)
    l

let fixup (p : prog) =
  let p =
    if avoids "crc_const" then
      { p with procs = List.map (fun pc -> { pc with body = map_steps (function Send (l, it) -> Send (l, no_const_in_crc_items it) | s -> s) pc.body }) p.procs }
    else p
  in
  let p = if avoids "crc_lsb" && List.exists (fun pc -> steps_crc pc.body) p.procs then { p with lines = List.map (fun l -> { l with lsb = false }) p.lines } else p in
  if avoids "rx1first" then
    { p with
      procs =
        List.map
          (fun pc ->
            { pc with
              body =
                map_steps
                  (function
                    | Receive (l, (Field (x, _) :: _ :: _ as it)) when reg_width x = 1 -> Receive (l, Field ("d", None) :: List.tl it)
                    | s -> s)
                  pc.body })
          p.procs }
  else p

let program rs = Ast.prune_prog (fixup (if Random.State.int rs 3 = 0 then pair rs else single rs))

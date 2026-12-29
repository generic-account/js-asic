(* Ast -> DSL text: a board file in the examples' style (open
   Protodsl.Proto, let%kind declarations), plus the bench as a comment. *)
open Ast

let sp = Printf.sprintf

let rec ex = function
  | R n -> n
  | K (1, 0) -> "gnd"
  | K (1, _) -> "vdd"
  | K (w, v) -> sp "(of_int ~width:%d 0x%x)" w v
  | Op2 (o, a, b) | Cmp (o, a, b) -> sp "(%s %s %s)" (ex a) o (ex b)
  | Not a -> sp "(~: %s)" (ex a)
  | Sel (a, hi, lo) -> sp "%s.:[%d, %d]" (atom a) hi lo
  | Cat l -> sp "(%s)" (String.concat " @: " (List.map ex l))
  | Mux2 (s, a, b) -> sp "(mux2 %s %s %s)" (ex s) (ex a) (ex b)
  | Mux (s, l) -> sp "(mux %s [ %s ])" (ex s) (String.concat "; " (List.map ex l))
  | Sh (o, a, k) -> sp "(%s %s %d)" o (ex a) k
  | Lsh (o, a, b) -> sp "(log_shift %s %s %s)" o (ex a) (ex b)
  | Ures (a, w) -> sp "(uresize %s %d)" (ex a) w
  | Is (p, h) -> sp "(is %s %s)" p (if h then "high" else "low")
  | Rises p -> sp "(rises %s)" p
  | Falls p -> sp "(falls %s)" p
  | Has_data c -> sp "(has_data %s)" c
  | Stable (c, n) -> sp "(stable %s ~for_:(cycles %d))" (ex c) n

and atom e = match e with R _ -> ex e | _ -> sp "(%s)" (ex e)

let lvl = function Lo -> "low" | Hi -> "high" | Rel -> "released"
let state k = sp "S%d" k
let err k = sp "E%d" k
let ind n = String.make (2 * n) ' '

let rec items n l = sp "[ %s ]" (String.concat ";\n" (List.mapi (fun i x -> (if i = 0 then "" else ind (n + 1)) ^ item (n + 1) x) l))

and item n = function
  | Field (x, None) -> sp "field %s" x
  | Field (x, Some k) -> sp "field ~bits:(of_int ~width:8 %d) %s" k x
  | Reserved e -> sp "reserved %s" (ex e)
  | Expect (e, l) -> sp "expect %s ~else_:%s" (ex e) (steps n l)
  | Ibranch (c, a, b) -> sp "branch %s %s ~else_:%s" (ex c) (items n a) (items n b)
  | Crc { cw; poly; init; ok; over } ->
      sp "crc ~width:%d ~poly:0x%x%s%s %s" cw poly (if init <> 0 then sp " ~init:0x%x" init else "")
        (match ok with Some o -> " ~ok:" ^ o | None -> "")
        (items n over)
  | Chars { parity; stop; cok; celse; cover } ->
      sp "chars%s ~stop:%d%s%s %s"
        (match parity with Some `Even -> " ~parity:`Even" | Some `Odd -> " ~parity:`Odd" | None -> "")
        stop
        (match cok with Some o -> " ~ok:" ^ o | None -> "")
        (match celse with Some l -> " ~else_:" ^ steps n l | None -> "")
        (items n cover)
  | Stuffed { after; selse; sover } ->
      sp "stuffed ~after:%d%s %s" after (match selse with Some l -> " ~else_:" ^ steps n l | None -> "") (items n sover)
  | Skip k -> sp "skip (of_int ~width:8 %d)" k
  | Stream (c, k) -> sp "stream %s ~words:(of_int ~width:8 %d)" c k
  | Monitored (o, e) -> sp "monitored ~else_:%s %s" (steps n e) (items n o)

and steps n l = if l = [] then "[]" else sp "[ %s ]" (String.concat ";\n" (List.mapi (fun i x -> (if i = 0 then "" else ind (n + 1)) ^ step (n + 1) x) l))

and step n = function
  | Assign ([ d ], e) -> sp "%s := %s" d (ex e)
  | Assign (ds, e) -> sp "(%s) := %s" (String.concat " @: " ds) (ex e)
  | Push (c, e) -> sp "push %s %s" c (ex e)
  | Pop (c, x) -> sp "pop %s ~into:%s" c x
  | Hold k -> sp "hold (cycles %d)" k
  | Drive (p, l) -> sp "drive %s %s" p (lvl l)
  | Branch (c, a, []) -> sp "branch %s %s" (ex c) (steps n a)
  | Branch (c, a, b) -> sp "branch %s %s\n%s~else_:%s" (ex c) (steps n a) (ind (n + 1)) (steps (n + 1) b)
  | Wait (c, None) -> sp "wait %s" (ex c)
  | Wait (c, Some (t, [])) -> sp "wait ~timeout:(cycles %d) %s" t (ex c)
  | Wait (c, Some (t, l)) -> sp "wait ~timeout:(cycles %d) ~else_:%s %s" t (steps n l) (ex c)
  | Send (l, it) -> sp "send %s %s" l (items n it)
  | Receive (l, it) -> sp "receive %s %s" l (items n it)
  | Hunt (l, h, it) -> sp "receive ~hunt:%s %s %s" (ex h) l (items n it)
  | Fail k -> sp "fail %s" (err k)
  | Goto k -> sp "goto %s" (state k)
  | Machine { start; states; on } ->
      sp "machine%s %s (function\n%s%s\n%s| _ -> [])"
        (if on = [] then "" else sp " ~on:[ %s ]" (String.concat "; " (List.map (fun (c, s) -> sp "(%s, %s)" (ex c) (state s)) on)))
        (state start)
        (String.concat "\n" (List.map (fun (k, l) -> sp "%s| %s -> %s" (ind (n + 1)) (state k) (steps (n + 2) l)) states))
        "" (ind (n + 1))

let kind = function Pin_in -> "input" | Pin_out -> "output" | Pin_od -> "open_drain"

let phys i = if i < 8 then sp "ui %d" i else if i < 16 then sp "uo %d" (i - 8) else sp "uio %d" (i - 16)

let program ?(bench = "") (p : prog) =
  let b = Buffer.create 1024 in
  let pr fmt = Printf.bprintf b fmt in
  pr "open Protodsl.Proto\n\ntype st = S0 | S1 | S2 | S3\ntype er = E0 | E1 | E2 | E3\n\n";
  List.iter (fun (n, k, _) -> pr "let%%pin %s = %s\n" n (kind k)) Ast.pins;
  List.iter
    (fun (n, k, w) -> pr "let%%%s %s = bits %d\n" (match k with Var -> "var" | Param -> "param" | Result -> "result") n w)
    Ast.regs;
  List.iter (fun (n, th, w) -> pr "let%%%s %s = bits %d\n" (if th then "to_host" else "from_host") n w) Ast.chans;
  List.iter
    (fun l ->
      pr "let %s = line%s%s%s%s (%s)\n" l.lname
        (match l.tx with Some t -> " ~tx:" ^ t | None -> "")
        (match l.rx with Some t -> " ~rx:" ^ t | None -> "")
        (if l.lsb then " ~bit_order:Lsb_first" else "")
        (match l.coding with `Nrz -> "" | `Nrzi -> " ~coding:Nrzi" | `Manchester -> " ~coding:Manchester")
        (match l.clk with
        | None -> sp "Timing.period (cycles %d)" l.period
        | Some (c, false) -> sp "Timing.clocked ~sample:Rise %s ~t_low:(cycles %d) ~t_high:(cycles %d)" c (l.period / 2) (l.period / 2)
        | Some (c, true) -> sp "Timing.clocked_by ~min_period:(cycles %d) ~sample:Rise %s" l.period c))
    p.lines;
  List.iter
    (fun pc ->
      pr "\nlet%%transaction %s_t0 =\n  %s\n" pc.pname (steps 1 pc.body);
      pr "let%%process %s = [ %s_t0 ]\n" pc.pname pc.pname)
    p.procs;
  pr "\nlet%%program board = chip [ %s ]\n"
    (String.concat "; "
       (List.map
          (fun pc ->
            sp "place %s [ %s ]" pc.pname
              (String.concat "; "
                 (List.map (fun n -> let _, _, x = List.find (fun (q, _, _) -> q = n) Ast.pins in sp "%s => %s" n (phys x)) (Ast.proc_pins p.lines pc))))
          p.procs));
  pr "\n(* host at cycle 0: %s%s; start %s *)\n"
    (String.concat "; " (List.map (fun (n, v) -> sp "write %s 0x%x" n v) p.host.writes))
    (String.concat "" (List.map (fun (c, l) -> sp "; push %s [%s]" c (String.concat " " (List.map (sp "0x%x") l))) p.host.pushes))
    (String.concat ", " (List.map (fun pc -> pc.pname ^ ".t0") p.procs));
  if bench <> "" then pr "(* bench: %s *)\n" bench;
  Buffer.contents b

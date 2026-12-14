open Ir

let err fmt = Printf.ksprintf invalid_arg fmt

(* ---------------- Expressions: Hardcaml's Comb.Make over the IR ---------------- *)

type t = Ir.expr

let rec show x =
  match x.e with
  | Reg (_, n, _) -> n
  | Const b -> Printf.sprintf "%d'b%s" x.width b
  | Op (op, [ a; b ]) -> Printf.sprintf "(%s %s %s)" (show a) op (show b)
  | Op (op, l) -> op ^ "(" ^ String.concat ", " (List.map show l) ^ ")"
  | Mux (s, l) -> "mux " ^ show s ^ " [" ^ String.concat "; " (List.map show l) ^ "]"
  | Select (a, hi, lo) -> Printf.sprintf "%s.:[%d, %d]" (show a) hi lo
  | Concat l -> "(" ^ String.concat " @: " (List.map show l) ^ ")"
  | Is (p, _) -> "is " ^ p.pin_name
  | Rises p -> "rises " ^ p.pin_name
  | Falls p -> "falls " ^ p.pin_name
  | Stable (c, _) -> "stable " ^ show c
  | Has_data c -> "has_data " ^ c.chan_name
  | Drive_value i -> i ^ ".value"
  | Drive_enable i -> i ^ ".enable"
  | Pin_in _ -> "pin_in"

let mk e width = { e; width }

module Prims = struct
  type t = Ir.expr

  let sexp_of_t x = Sexplib0.Sexp.Atom (show x)
  let equal = ( = )
  let empty = mk (Concat []) 0
  let is_empty x = x.width = 0
  let width x = x.width
  let to_string = show

  let of_constant c =
    mk (Const (Hardcaml.Constant.to_binary_string c)) (Hardcaml.Constant.width c)

  let to_constant x =
    match x.e with
    | Const b -> Hardcaml.Constant.of_binary_string b
    | _ -> err "%s is not a constant" (show x)

  let concat_msb l = mk (Concat l) (List.fold_left (fun w x -> w + x.width) 0 l)
  let select x hi lo = mk (Select (x, hi, lo)) (hi - lo + 1)
  let ( -- ) x _ = x
  let op w name l = mk (Op (name, l)) w
  let ( &: ) a b = op a.width "&:" [ a; b ]
  let ( |: ) a b = op a.width "|:" [ a; b ]
  let ( ^: ) a b = op a.width "^:" [ a; b ]
  let ( ~: ) a = op a.width "~:" [ a ]
  let mux s l = mk (Mux (s, l)) (List.hd l).width
  let ( +: ) a b = op a.width "+:" [ a; b ]
  let ( -: ) a b = op a.width "-:" [ a; b ]
  let ( *: ) a b = op (a.width + b.width) "*:" [ a; b ]
  let ( *+ ) a b = op (a.width + b.width) "*+" [ a; b ]
  let ( ==: ) a b = op 1 "==:" [ a; b ]
  let ( <: ) a b = op 1 "<:" [ a; b ]
end

include (Hardcaml.Comb.Make (Prims) : Hardcaml.Comb.S with type t := t)

type 'a shape = { make : (string -> int -> t) -> 'a }

let bits n = if n <= 0 then err "bits %d: a width is at least 1" n else { make = (fun leaf -> leaf "" n) }

let id = ref 0
let reg kind name w = incr id; mk (Reg (kind, name, !id)) w

(* ---------------- Time, pins, conditions, FIFOs ---------------- *)

type time = Ir.time

let ns n = Ns n
let us n = Ns (n * 1_000)
let ms n = Ns (n * 1_000_000)
let cycles n = Cycles n
let bit_times n = Bit_times n
let cycles_of x = Cycles_of x

type 'can pin = Ir.pin
type 'can pin_kind = Ir.pin_kind

let input = Input
let output = Output
let open_drain = Open_drain
let inout = Inout

type 'can level = Ir.level

let low = Low
let high = High
let released = Released
let one_bit what c = if width c <> 1 then err "%s: %s is %d bits, not 1" what (show c) (width c)
let is p l = mk (Is (p, l)) 1
let rises p = mk (Rises p) 1
let falls p = mk (Falls p) 1

let reduce1 what f l =
  List.iter (one_bit what) l;
  match l with [] -> err "%s: empty list" what | x :: r -> List.fold_left f x r

let all l = reduce1 "all" ( &: ) l
let any l = reduce1 "any" ( |: ) l
let stable c ~for_ = one_bit "stable" c; mk (Stable (c, for_)) 1

type 'dir channel = Ir.channel

let has_data ch = mk (Has_data ch) 1

(* ---------------- Lines ---------------- *)

type bit_order = Ir.bit_order = Msb_first | Lsb_first
type byte_order = Ir.byte_order = Big_endian | Little_endian
type coding = Ir.coding = Nrz | Nrzi | Manchester
type sample = Ir.sample = Middle | Clock_rise | Clock_fall
type start = Falling_edge | Rising_edge | Immediately | After of t
type ('kind, 'e) node = 'e Ir.node
type 'e item = ([ `Item ], 'e) node
type 'e step = ([ `Step ], 'e) node
type 'e timing = 'e Ir.timing
type 'e line = 'e Ir.line

module Timing = struct
  let bit_period p = Bit_period p
  let bit_timing ~quantum ~segments ~sjw = Bit_timing { quantum; segments; sjw }
  let clocked ?period ~low ~high ~setup ~hold ?stretch clock =
    Clocked { clock; period; low; high; setup; hold; stretch }
  let clocked_by clock = Clocked_by clock
end

let attrs ?bit_order ?byte_order ?coding ?sample () = { bit_order; byte_order; coding; sample }

module Line = struct
  let create ?tx ?rx ~start ?(bit_order = Msb_first) ?(byte_order = Big_endian) ?(coding = Nrz)
      ?(sample = Middle) timing =
    let start : Ir.start =
      match start with
      | Falling_edge -> Falling_edge
      | Rising_edge -> Rising_edge
      | Immediately -> Immediately
      | After p -> After p
    in
    { tx; rx; start; timing; line_attrs = attrs ~bit_order ~byte_order ~coding ~sample () }
end

(* ---------------- Items and steps ---------------- *)

let field ?bit_order ?byte_order ?coding ?sample ?bytes ?max_bytes ?else_ x =
  Field { x; attrs = attrs ?bit_order ?byte_order ?coding ?sample (); bytes; max_bytes; else_ }

let reserved x = Reserved x
let frame ?bit_order ?byte_order ?coding ?sample items =
  Frame (attrs ?bit_order ?byte_order ?coding ?sample (), items)

let skip n = if n < 1 then err "skip %d: at least 1 bit" n else Skip n

let stream ?bit_order ?byte_order ?coding ?bytes ~max_bytes ?until ?count ?(else_ = []) ch =
  Stream { ch; attrs = attrs ?bit_order ?byte_order ?coding (); bytes; max_bytes; until; count; else_ }

type parity = Ir.parity = Even | Odd

let parity ?ok kind over = Parity { kind; ok; over }

let crc ?bit_order ?byte_order ?(init = 0) ?(xor_out = 0) ?ok ~width ~poly over =
  Crc { width; poly; init; xor_out; attrs = attrs ?bit_order ?byte_order (); ok; over }

let stuffed ~after ~else_ over = Stuffed { after; over; else_ }
let by_receiver i = By_receiver i

type on_loss = Ir.on_loss = Stop | Listen

let monitored ?(on_loss = Stop) ~else_ over = Monitored { on_loss; over; else_ }
let branch ?(else_ = []) c then_ = Branch (c, then_, else_)

type ('k, 'e) case = int * ('k, 'e) node list

let case n steps = (n, steps)
let choose ?(else_ = []) x cases = Choose (x, List.map (fun (n, s) -> (of_int ~width:(width x) n, s)) cases, else_)
let send l f = Send (l, f)
let receive ?else_ l f = Receive (l, f, else_)
let drive p l = Drive (p, l)
let ( := ) dst x = Assign (dst, x)
let hold t = Hold t
let wait ?timeout ?(else_ = []) c = Wait (c, timeout, else_)
let check ~else_ c = Check (c, else_)
let fail e = Fail e
let catch ~on_error body = Catch (body, on_error)
let while_ c body = While (c, body)
let forever l = Forever l
let seq l = Seq l
let pop ch ~into = Pop (ch, into)
let push ch x = Push (ch, x)

(* ---------------- Checking a process ---------------- *)

type 'e process = 'e Ir.process
type 'e transaction = 'e Ir.transaction

let rec storable x =
  match x.e with Reg ((Var | Result), _, _) -> true | Concat l -> List.for_all storable l | _ -> false
let is_const x = match x.e with Const _ -> true | _ -> false

(* Everything a process touches, found by walking it. *)
type uses = {
  mutable pins : Ir.pin list;
  mutable regs : (reg * string * int) list;
  mutable written : string list;
  mutable chans : Ir.channel list;
  mutable errors : int; (* distinct errors that can reach the host *)
}

let add x l = if List.mem x l then l else x :: l

let rec walk_expr u x =
  match x.e with
  | Reg (k, n, i) -> u.regs <- add (k, n, i) u.regs
  | Is (p, _) | Rises p | Falls p -> u.pins <- add p u.pins
  | Has_data c -> u.chans <- add c u.chans
  | Stable (c, _) -> walk_expr u c
  | Op (_, l) | Concat l -> List.iter (walk_expr u) l
  | Mux (s, l) -> List.iter (walk_expr u) (s :: l)
  | Select (a, _, _) -> walk_expr u a
  | Const _ | Drive_value _ | Drive_enable _ | Pin_in _ -> ()

let cond what c = if width c <> 1 then err "%s: the condition %s is %d bits, not 1" what (show c) (width c)

let write u what x =
  if not (storable x) then
    err "%s: %s is not a var or result (only those can be stored into)" what (show x);
  walk_expr u x;
  u.written <- add (show x) u.written

(* [mode]: `Send or `Receive (None outside frames); [reads]: this side reads
   the current item; [dflt]: the receive has an ~else_. Returns the errors
   that [fail] can raise out of these nodes (not caught inside). *)
let rec check_nodes : type e. uses -> mode:_ -> reads:bool -> dflt:bool -> e Ir.node list -> e list =
 fun u ~mode ~reads ~dflt l -> List.concat_map (check_node u ~mode ~reads ~dflt) l

and check_node : type e. uses -> mode:_ -> reads:bool -> dflt:bool -> e Ir.node -> e list =
 fun u ~mode ~reads ~dflt n ->
  let steps l = check_nodes u ~mode:None ~reads:false ~dflt:false l in
  let items l = check_nodes u ~mode ~reads ~dflt l in
  let pin p = u.pins <- add p u.pins in
  (* the pins a send / receive touches: its own direction's, plus the other
     one if the frame has items driven the other way (or read back) *)
  let rec other_way = function
    | By_receiver _ | Monitored _ -> true
    | Frame (_, l) | Parity { over = l; _ } | Crc { over = l; _ } | Stuffed { over = l; _ } ->
        List.exists other_way l
    | Branch (_, a, b) -> List.exists other_way (a @ b)
    | Choose (_, cs, b) -> List.exists other_way (b @ List.concat_map snd cs)
    | _ -> false
  in
  let line (l : e Ir.line) ~sending f =
    let own, other = if sending then (l.tx, l.rx) else (l.rx, l.tx) in
    Option.iter pin own;
    if List.exists other_way f then Option.iter pin other;
    match l.timing with
    | Clocked { clock; stretch; _ } -> pin clock; Option.fold ~none:[] ~some:(fun (_, s) -> steps s) stretch
    | Clocked_by clock -> pin clock; []
    | Bit_period (Cycles_of x) -> walk_expr u x; []
    | _ -> []
  in
  let in_frame what = if mode = None then err "%s is a frame item: use it inside send or receive" what in
  match n with
  | Field { x; else_; bytes; _ } ->
      in_frame "field";
      Option.iter (walk_expr u) bytes;
      let errs = Option.fold ~none:[] ~some:steps else_ in
      if not reads then (walk_expr u x; errs)
      else if storable x then (write u "field" x; errs)
      else if is_const x then
        if else_ = None && not dflt then
          err "field %s is checked here: give it ~else_, or give the receive ~else_" (show x)
        else errs
      else
        err "field %s is read here, but it is a param or an expression; receive into a var, \
             then compare (branch / check)" (show x)
  | Reserved x -> in_frame "reserved"; if not (is_const x) then err "reserved %s: not a constant" (show x); []
  | Frame (_, l) -> in_frame "frame"; items l
  | Parity { ok; over; _ } | Crc { ok; over; _ } -> (
      in_frame "parity/crc";
      match ok with
      | Some ok -> cond "~ok" ok; write u "~ok" ok; items over
      | None when reads -> err "parity/crc is read here: give it ~ok:var and check the var"
      | None -> items over)
  | Stuffed { over; else_; _ } -> in_frame "stuffed"; steps else_ @ items over
  | Monitored { over; else_; _ } -> in_frame "monitored"; steps else_ @ items over
  | By_receiver i -> in_frame "by_receiver"; check_node u ~mode ~reads:(not reads) ~dflt i
  | Skip _ -> in_frame "skip"; []
  | Stream { ch; bytes; until; count; else_; _ } ->
      in_frame "stream"; u.chans <- add ch u.chans;
      if ch.to_host <> reads then
        err "stream %s: the reader pushes a to_host FIFO, the writer pops a from_host one" ch.chan_name;
      Option.iter (walk_expr u) bytes; Option.iter (walk_expr u) until;
      Option.iter (write u "stream ~count") count; steps else_
  | Branch (c, a, b) -> cond "branch" c; walk_expr u c; items a @ items b
  | Choose (x, cases, b) -> walk_expr u x; List.concat_map (fun (_, s) -> items s) cases @ items b
  | Send (l, f) ->
      let e = line l ~sending:true f in
      e @ check_nodes u ~mode:(Some `Send) ~reads:false ~dflt:false f
  | Receive (l, f, else_) ->
      let e = line l ~sending:false f in
      e @ Option.fold ~none:[] ~some:steps else_
      @ check_nodes u ~mode:(Some `Receive) ~reads:true ~dflt:(else_ <> None) f
  | Drive (p, _) -> pin p; []
  | Assign (dst, x) -> write u ":=" dst; walk_expr u x;
      if width dst <> width x then err "%s := %s: %d bits := %d bits" (show dst) (show x) (width dst) (width x); []
  | Hold (Cycles_of x) -> walk_expr u x; []
  | Hold _ -> []
  | Wait (c, _, e) -> cond "wait" c; walk_expr u c; steps e
  | Check (c, e) -> cond "check" c; walk_expr u c; steps e
  | Fail e -> [ e ]
  | While (c, l) -> cond "while_" c; walk_expr u c; steps l
  | Forever l | Seq l -> steps l
  | Catch (body, on_error) ->
      let raised = List.sort_uniq compare (steps body) in
      List.concat_map (fun e -> steps (on_error e)) raised
  | Pop (ch, into) -> u.chans <- add ch u.chans; write u "pop ~into" into; []
  | Push (ch, x) -> u.chans <- add ch u.chans; walk_expr u x;
      if width x <> ch.chan_width then err "push %s: %d bits into a %d-bit FIFO" (show x) (width x) ch.chan_width; []

let uses_of (p : _ process) =
  let u = { pins = []; regs = []; written = []; chans = []; errors = 0 } in
  List.iter
    (fun t ->
      let e = check_nodes u ~mode:None ~reads:false ~dflt:false t.body in
      u.errors <- u.errors + List.length (List.sort_uniq compare e))
    p.transactions;
  u

(* ---------------- Programs ---------------- *)

type phys = Ir.phys

let bank n i = if i < 0 || i > 7 then err "pin %d: 0..7" i else n i
let ui = bank (fun i -> Ui i)
let uo = bank (fun i -> Uo i)
let uio = bank (fun i -> Uio i)
let phys_name = function Ui i -> Printf.sprintf "ui %d" i | Uo i -> Printf.sprintf "uo %d" i | Uio i -> Printf.sprintf "uio %d" i

type placement = Ir.pin * phys

let ( => ) p x = (p, x)

type instance = Ir.instance
type drive = { value : t; enable : t }
type resolved = Ir.resolved = { value : t; enable : t; conflict : t }
type share = (instance -> drive) -> instance list -> resolved

let wired_and : share =
 fun d ds -> { value = gnd; enable = any (List.map (fun i -> (d i).enable) ds); conflict = gnd }

let tri_state : share =
 fun d ds ->
  let ds = List.map d ds in
  let enabled = List.map (fun (x : drive) -> x.enable) ds in
  let rec pick = function [] -> gnd | (x : drive) :: r -> mux2 x.enable x.value (pick r) in
  let rec two = function [] | [ _ ] -> gnd | x :: r -> (x &: any r) |: two r in
  { value = pick ds; enable = any enabled; conflict = two enabled }

let custom f : share = fun d _ -> f d
let pin_in x = mk (Pin_in x) 1

type chip = { instances : instance list; share : (phys * share) list }

let chip ?(share = []) instances = { instances; share }

let place p pins =
  let u = uses_of p in
  List.iter
    (fun (pn : Ir.pin) -> if not (List.mem_assq pn pins) then err "place %s: pin %s is not placed" p.p_name pn.pin_name)
    u.pins;
  List.iter
    (fun ((pn : Ir.pin), x) ->
      if not (List.memq pn u.pins) then err "place %s: %s is placed but not used" p.p_name pn.pin_name;
      let ok = match (pn.kind, x) with
        | _, Uio _ -> true | Input, Ui _ -> true | Output, Uo _ -> true | _ -> false in
      if not ok then err "place %s: %s cannot go on %s (open_drain and inout need uio)" p.p_name pn.pin_name (phys_name x))
    pins;
  Instance { i_name = p.p_name; process = p; pins }

let program name { instances; share } =
  (* name repeated instances name#1, name#2 *)
  let names =
    List.mapi
      (fun k (Instance i as inst) ->
        let same = List.filter (fun (Instance j) -> j.i_name = i.i_name) instances in
        if List.length same = 1 then (inst, i.i_name)
        else
          let rec idx n = function [] -> n | x :: r -> if x == inst then n else idx (n + 1) r in
          ignore k; (inst, Printf.sprintf "%s#%d" i.i_name (idx 1 same)))
      instances
  in
  let name_of i = List.assq i names in
  (* a var may belong to one process only *)
  let owners = Hashtbl.create 16 in
  List.iter
    (fun (Instance i) ->
      List.iter
        (fun (k, n, id) ->
          if k = Var then
            match Hashtbl.find_opt owners id with
            | Some p when p != Obj.repr i.process ->
                err "var %s is used by two processes; they talk through FIFOs" n
            | _ -> Hashtbl.replace owners id (Obj.repr i.process))
        (uses_of i.process).regs)
    instances;
  (* who drives each physical pin *)
  let drivers x =
    List.filter
      (fun (Instance i) -> List.exists (fun ((p : Ir.pin), y) -> y = x && p.kind <> Input) i.pins)
      instances
  in
  let all_phys =
    List.sort_uniq compare (List.concat_map (fun (Instance i) -> List.map snd i.pins) instances)
  in
  let resolve x (policy : share) ds =
    let d inst =
      if not (List.memq inst ds) then err "share on %s: %s does not drive it" (phys_name x) (name_of inst);
      let n = name_of inst ^ "@" ^ phys_name x in
      { value = mk (Drive_value n) 1; enable = mk (Drive_enable n) 1 }
    in
    let r = policy d ds in
    let leaves = ref [] in
    let rec go x = match x.e with
      | Drive_value _ | Drive_enable _ | Pin_in _ -> leaves.contents <- add x.e !leaves
      | Op (_, l) | Concat l -> List.iter go l
      | Mux (s, l) -> List.iter go (s :: l)
      | Select (a, _, _) -> go a
      | _ -> () in
    go r.value; go r.enable; go r.conflict;
    if List.length !leaves > 4 then
      err "share on %s needs %d signals; a pin combines at most 4" (phys_name x) (List.length !leaves);
    (x, r)
  in
  let shares =
    List.filter_map
      (fun x ->
        let ds = drivers x in
        match List.assoc_opt x share with
        | Some p -> Some (resolve x p ds)
        | None when List.length ds <= 1 -> None
        | None ->
            let open_drain_only =
              List.for_all (fun (Instance i) ->
                List.for_all (fun ((p : Ir.pin), y) -> y <> x || p.kind = Open_drain || p.kind = Input) i.pins) ds
            in
            if open_drain_only then Some (resolve x wired_and ds)
            else
              err "%s is driven by %s: give the program ~share:[ %s, tri_state ] (or another share)"
                (phys_name x) (String.concat " and " (List.map name_of ds)) (phys_name x))
      all_phys
  in
  let instances = List.map (fun (Instance i as inst) -> Instance { i with i_name = name_of inst }) instances in
  { prog_name = name; instances; shares }

(* ---------------- Declarations ---------------- *)

module Declare = struct
  let pin name kind = { pin_name = name; kind }
  let decl kind name sh = sh.make (fun sub w -> reg kind (name ^ sub) w)
  let param name sh = decl Param name sh
  let result name sh = decl Result name sh
  let var name sh = decl Var name sh
  let chan to_host name sh = { chan_name = name; chan_width = width (sh.make (fun _ w -> zero w)); to_host }
  let from_host = chan false
  let to_host = chan true

  let fields build = { make = (fun leaf -> build (fun f sh -> sh.make (fun sub w -> leaf ("." ^ f ^ sub) w))) }

  let transaction name body = { t_name = name; body }
  let process name ts = let p = { p_name = name; transactions = ts } in ignore (uses_of p); p
  let program = program
end

type program = Ir.program

let ir p = p

let summary (p : program) =
  let b = Buffer.create 256 in
  let pr fmt = Printf.bprintf b fmt in
  pr "program %s: %d engine(s)\n" p.prog_name (List.length p.instances);
  List.iter
    (fun (Instance i) ->
      let u = uses_of i.process in
      let regs k = List.rev (List.filter_map (fun (k', n, _) -> if k = k' then Some n else None) u.regs) in
      pr "  %s: %s\n" i.i_name
        (String.concat ", " (List.map (fun ((p : Ir.pin), x) -> p.pin_name ^ " => " ^ phys_name x) i.pins));
      pr "    transactions: %s\n" (String.concat ", " (List.map (fun t -> t.t_name) i.process.transactions));
      let list name l = if l <> [] then pr "    %s: %s\n" name (String.concat ", " l) in
      list "params" (regs Param);
      list "results" (regs Result);
      list "FIFOs" (List.rev_map (fun c -> (if c.to_host then "to_host " else "from_host ") ^ c.chan_name) u.chans);
      pr "    vars: %d; errors reaching the host: %d\n"
        (List.fold_left (fun s (k, _, _) -> if k = Var then s + 1 else s) 0 u.regs) u.errors)
    p.instances;
  List.iter (fun (x, _) -> pr "  shared pin: %s\n" (phys_name x)) p.shares;
  Buffer.contents b

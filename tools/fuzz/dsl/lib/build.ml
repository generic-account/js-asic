(* Ast -> Proto: the program built through the DSL's own constructors, so
   the checker (Proto.Declare, the barrel model) runs as it would on a
   board file. Steps and items are Ir.node lists under phantom types
   (proto.ml: [type ('k, 's, 'e) node = Ir.node list]); states and errors
   are constructor indices ([Proto.index]: an int is one), so the casts
   below only drop phantom parameters. *)
open Ast
module P = Protodsl.Proto

let m x = Obj.magic x

type env = {
  pin : string -> unit P.pin;
  reg : string -> P.t;
  chan : string -> unit P.channel;
  line : string -> P.line;
}

let rec ex env e : P.t =
  let open P in
  match e with
  | R n -> env.reg n
  | K (w, v) -> of_int ~width:w v
  | Op2 (o, a, b) ->
      let a = ex env a and b = ex env b in
      (match o with "&:" -> a &: b | "|:" -> a |: b | "^:" -> a ^: b | "+:" -> a +: b | "-:" -> a -: b | _ -> invalid_arg o)
  | Cmp (o, a, b) ->
      let a = ex env a and b = ex env b in
      (match o with
      | "==:" -> a ==: b
      | "<>:" -> a <>: b
      | "<:" -> a <: b
      | ">:" -> a >: b
      | "<=:" -> a <=: b
      | ">=:" -> a >=: b
      | _ -> invalid_arg o)
  | Not a -> ~:(ex env a)
  | Sel (a, hi, lo) -> select (ex env a) hi lo
  | Cat l -> concat_msb (List.map (ex env) l)
  | Mux2 (s, a, b) -> mux2 (ex env s) (ex env a) (ex env b)
  | Mux (s, l) -> mux (ex env s) (List.map (ex env) l)
  | Sh ("sll", a, k) -> sll (ex env a) k
  | Sh (_, a, k) -> srl (ex env a) k
  | Lsh ("sll", a, b) -> log_shift sll (ex env a) (ex env b)
  | Lsh (_, a, b) -> log_shift srl (ex env a) (ex env b)
  | Ures (a, w) -> uresize (ex env a) w
  | Is (p, h) -> is (m (env.pin p)) (if h then m high else m low)
  | Rises p -> rises (m (env.pin p))
  | Falls p -> falls (m (env.pin p))
  | Has_data c -> has_data (m (env.chan c))
  | Stable (c, n) -> stable (ex env c) ~for_:(cycles n)

let level = function Lo -> m P.low | Hi -> m P.high | Rel -> m P.released

let rec item env (i : item) : (unit, unit) P.item =
  let open P in
  match i with
  | Field (x, bits) -> field ?bits:(Option.map (fun k -> of_int ~width:8 k) bits) (env.reg x)
  | Reserved e -> reserved (ex env e)
  | Expect (e, l) -> expect ~else_:(steps env l) (ex env e)
  | Ibranch (c, a, b) -> branch (ex env c) (items env a) ~else_:(items env b)
  | Crc { cw; poly; init; ok; over } -> crc ~init ?ok:(Option.map env.reg ok) ~width:cw ~poly (items env over)
  | Chars { parity; stop; cok; celse; cover } ->
      chars ?parity ~stop ?ok:(Option.map env.reg cok) ?else_:(Option.map (steps env) celse) (items env cover)
  | Stuffed { after; selse; sover } -> stuffed ~after ?else_:(Option.map (steps env) selse) (items env sover)
  | Skip k -> skip (of_int ~width:8 k)
  | Stream (c, k) -> stream ~words:(of_int ~width:8 k) (m (env.chan c))
  | Monitored (o, e) -> monitored ~else_:(steps env e) (items env o)

and items env l = List.map (item env) l

and step env (s : step) : (unit, unit) P.step =
  let open P in
  match s with
  | Assign ([ d ], e) -> env.reg d := ex env e
  | Assign (ds, e) -> concat_msb (List.map env.reg ds) := ex env e
  | Push (c, e) -> push (m (env.chan c)) (ex env e)
  | Pop (c, x) -> pop (m (env.chan c)) ~into:(env.reg x)
  | Hold n -> hold (cycles n)
  | Drive (p, l) -> drive (m (env.pin p)) (level l)
  | Branch (c, a, b) -> branch (ex env c) (steps env a) ~else_:(steps env b)
  | Wait (c, None) -> wait (ex env c)
  | Wait (c, Some (t, l)) -> wait ~timeout:(cycles t) ~else_:(steps env l) (ex env c)
  | Send (l, it) -> send (env.line l) (items env it)
  | Receive (l, it) -> receive (env.line l) (items env it)
  | Hunt (l, h, it) -> receive ~hunt:(ex env h) (env.line l) (items env it)
  | Fail k -> fail (m k : unit)
  | Goto k -> goto (m k : unit)
  | Machine { start; states; on } ->
      machine
        ~on:(List.map (fun (c, s) -> (ex env c, (s : int))) on)
        start
        (fun (s : int) -> m (steps env (try List.assoc s states with Not_found -> [])))

and steps env l : (unit, unit) P.step list = List.map (step env) l

let phys i = if i < 8 then P.ui i else if i < 16 then P.uo (i - 8) else P.uio (i - 16)

(* The program (raises Invalid_argument where the checker refuses it). *)
let program name (p : prog) : Protodsl.Ir.program =
  let pins =
    List.map
      (fun (n, k, _) ->
        ( n,
          match k with
          | Pin_in -> (m (P.Declare.pin n P.input) : unit P.pin)
          | Pin_out -> m (P.Declare.pin n P.output)
          | Pin_od -> m (P.Declare.pin n P.open_drain) ))
      Ast.pins
  in
  let regs =
    List.map
      (fun (n, k, w) ->
        (n, match k with Var -> P.Declare.var n (P.bits w) | Param -> P.Declare.param n (P.bits w) | Result -> P.Declare.result n (P.bits w)))
      Ast.regs
  in
  let chans = List.map (fun (n, th, w) -> (n, if th then m (P.Declare.to_host n (P.bits w)) else m (P.Declare.from_host n (P.bits w)))) Ast.chans in
  let pin n = List.assoc n pins in
  let lines =
    List.map
      (fun l ->
        ( l.lname,
          P.line
            ?tx:(Option.map (fun n -> m (pin n)) l.tx)
            ?rx:(Option.map (fun n -> m (pin n)) l.rx)
            ~bit_order:(if l.lsb then P.Lsb_first else P.Msb_first)
            ~coding:(match l.coding with `Nrz -> P.Nrz | `Nrzi -> P.Nrzi | `Manchester -> P.Manchester)
            (match l.clk with
            | None -> P.Timing.period (P.cycles l.period)
            | Some (c, false) -> P.Timing.clocked ~sample:P.Rise (m (pin c)) ~t_low:(P.cycles (l.period / 2)) ~t_high:(P.cycles (l.period / 2))
            | Some (c, true) -> P.Timing.clocked_by ~min_period:(P.cycles l.period) ~sample:P.Rise (m (pin c))) ))
      p.lines
  in
  let env = { pin; reg = (fun n -> List.assoc n regs); chan = (fun n -> List.assoc n chans); line = (fun n -> List.assoc n lines) } in
  let insts =
    List.map
      (fun pr ->
        let t = P.Declare.transaction (pr.pname ^ "_t0") (m (steps env pr.body)) in
        let proc = P.Declare.process pr.pname [ t ] in
        let used = Ast.proc_pins p.lines pr in
        P.place proc (List.map (fun n -> let _, _, x = List.find (fun (q, _, _) -> q = n) Ast.pins in P.( => ) (pin n) (phys x)) used))
      p.procs
  in
  P.ir (P.Declare.program name (P.chip insts))

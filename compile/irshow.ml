(* Printing the IR (for messages, jsc --ir and the inventory of constructs). *)
open Protodsl.Ir

let sp = Printf.sprintf

let rec expr x =
  match x.e with
  | Reg (_, n, _) -> n
  | Const b -> sp "%d'b%s" x.width b
  | Op (op, [ a; b ]) -> sp "(%s %s %s)" (expr a) op (expr b)
  | Op (op, l) -> op ^ "(" ^ String.concat ", " (List.map expr l) ^ ")"
  | Mux (s, l) -> "mux " ^ expr s ^ " [" ^ String.concat "; " (List.map expr l) ^ "]"
  | Select (a, hi, lo) -> sp "%s.:[%d, %d]" (expr a) hi lo
  | Shift (by, l) -> sp "log_shift %s %s" (expr (List.hd l)) (expr by)
  | Concat l -> "(" ^ String.concat " @: " (List.map expr l) ^ ")"
  | Is (p, l) -> sp "is %s %s" p.pin_name (match l with Low -> "low" | High -> "high" | Released -> "released")
  | Rises p -> "rises " ^ p.pin_name
  | Falls p -> "falls " ^ p.pin_name
  | Stable (c, t) -> sp "stable (%s) %s" (expr c) (time t)
  | Has_room (c, w) -> sp "has_room %s %s" c.chan_name (expr w)
  | Has_data (c, w) -> sp "has_data %s %s" c.chan_name (expr w)
  | Index (t, i) -> sp "%s.%%(%s)" t.tbl_name (expr i)

and time = function
  | Cycles n -> sp "%dc" n
  | Cycles_of (x, None) -> sp "cycles_of %s" (expr x)
  | Cycles_of (x, Some m) -> sp "cycles_of ~min:%s %s" (time m) (expr x)

let level = function Low -> "low" | High -> "high" | Released -> "released"

let edge = function Rise -> "rise" | Fall -> "fall" | Both -> "both"
let sym l = String.concat "," (List.map (fun (l', t) -> level l' ^ ":" ^ time t) l)

let timing = function
  | Period { bit; sample; resync } ->
      sp "period %s%s%s" (time bit)
        (Option.fold ~none:"" ~some:(fun t -> " ~sample:" ^ time t) sample)
        (Option.fold ~none:"" ~some:(fun t -> " ~resync:" ^ time t) resync)
  | Clocked { clock; sample; idle; t_low; t_high; t_hold; read; stretch } ->
      sp "clocked %s %s idle %s low %s high %s hold %s%s%s" clock.pin_name (edge sample)
        (level idle) (time t_low) (time t_high) (time t_hold)
        (Option.fold ~none:"" ~some:(fun t -> " read " ^ time t) read)
        (Option.fold ~none:"" ~some:(fun s -> Printf.sprintf " stretch %d" s) stretch)
  | Clocked_by { clock; sample; t_hold; min_period; preload; release_at_edge } ->
      sp "clocked_by %s %s hold %s min %s%s%s" clock.pin_name (edge sample) (time t_hold) (time min_period)
        (if preload then " preload" else "") (if release_at_edge then " release_at_edge" else "")
  | Pulses { zero; one; read } ->
      let sym l = String.concat "," (List.map (fun (l', t) -> level l' ^ ":" ^ time t) l) in
      sp "pulses 0=[%s] 1=[%s]%s" (sym zero) (sym one) (Option.fold ~none:"" ~some:(fun t -> " read " ^ time t) read)
  | Symbols { zero; one; others; tol; read } ->
      sp "symbols 0=[%s] 1=[%s]%s%s%s" (sym zero) (sym one)
        (String.concat "" (List.map (fun o -> " [" ^ sym o ^ "]") others))
        (Option.fold ~none:"" ~some:(fun t -> sp " tol %dc" t) tol)
        (Option.fold ~none:"" ~some:(fun t -> " read " ^ time t) read)

let pin_opt = function None -> "-" | Some p -> p.pin_name

let line l =
  sp "line tx %s rx %s %s%s%s" (pin_opt l.tx) (pin_opt l.rx) (timing l.timing)
    (if l.bit_order = Lsb_first then " lsb" else "")
    (match l.coding with Nrz -> "" | Nrzi -> " nrzi" | Manchester -> " manchester" | Cells c -> sp " cells %d/%d" c.n c.states)
    ^ (if l.inverted then " inverted" else "")
    ^ Option.fold ~none:"" ~some:(fun (p : pin) -> " de " ^ p.pin_name) l.de

let rec node ind n =
  let pad = String.make ind ' ' in
  let list ind l = String.concat "" (List.map (node ind) l) in
  let sub name l = if l = [] then "" else sp "%s  %s:\n%s" pad name (list (ind + 4) l) in
  match n with
  | Field { x; bits; into; order } ->
      sp "%sfield %s%s%s%s\n" pad (expr x)
        (match order with None -> "" | Some Lsb_first -> " ~order:lsb" | Some Msb_first -> " ~order:msb")
        (Option.fold ~none:"" ~some:(fun b -> " ~bits:" ^ expr b) bits)
        (Option.fold ~none:"" ~some:(fun b -> " ~into:" ^ expr b) into)
  | Expect (c, e) -> sp "%sexpect %s\n%s" pad (expr c) (sub "else" e)
  | Reserved c -> sp "%sreserved %s\n" pad (expr c)
  | Skip k -> sp "%sskip %s\n" pad (expr k)
  | Stream { ch; words; until; count; into; else_; keep } ->
      sp "%sstream %s%s%s%s%s%s\n%s" pad ch.chan_name (if keep then " ~keep" else "")
        (Option.fold ~none:"" ~some:(fun w -> " ~words:" ^ expr w) words)
        (Option.fold ~none:"" ~some:(fun w -> " ~until:" ^ expr w) until)
        (Option.fold ~none:"" ~some:(fun w -> " ~count:" ^ expr w) count)
        (Option.fold ~none:"" ~some:(fun (c : channel) -> " ~into:" ^ c.chan_name) into)
        (sub "else" (Option.value else_ ~default:[]))
  | Crc { width; poly; init; xor_out; ok; over } ->
      sp "%scrc w%d poly 0x%x init 0x%x xor 0x%x%s\n%s" pad width poly init xor_out
        (Option.fold ~none:"" ~some:(fun o -> " ~ok:" ^ expr o) ok)
        (list (ind + 2) over)
  | Stuffed { after; value; over; else_ } ->
      sp "%sstuffed after %d%s\n%s%s" pad after
        (Option.fold ~none:"" ~some:(fun v -> " value " ^ expr v) value)
        (list (ind + 2) over)
        (sub "else" (Option.value else_ ~default:[]))
  | Chars { parity; stop; ok; over; else_; data } ->
      sp "%schars %s data %d stop %d%s\n%s%s" pad
        (match parity with None -> "none" | Some `Even -> "even" | Some `Odd -> "odd")
        data stop
        (Option.fold ~none:"" ~some:(fun o -> " ~ok:" ^ expr o) ok)
        (list (ind + 2) over)
        (sub "else" (Option.value else_ ~default:[]))
  | By_receiver l -> sp "%sby_receiver\n%s" pad (list (ind + 2) l)
  | Monitored { over; else_ } -> sp "%smonitored\n%s%s" pad (list (ind + 2) over) (sub "else" else_)
  | Arbitration { won; over } -> sp "%sarbitration ~won:%s\n%s" pad (expr won) (list (ind + 2) over)
  | Branch (c, a, b) -> sp "%sbranch %s\n%s%s" pad (expr c) (sub "then" a) (sub "else" b)
  | Send (l, f) -> sp "%ssend %s\n%s" pad (line l) (list (ind + 2) f)
  | Receive (l, h, f) ->
      sp "%sreceive %s%s\n%s%s" pad (line l)
        (match h with
        | None -> ""
        | Some h -> sp " ~hunt:%s%s" (expr h.pattern) (Option.fold ~none:"" ~some:(fun w -> " ~within:" ^ expr w) h.within))
        (list (ind + 2) f)
        (match h with Some h -> sub "else" h.else_ | None -> "")
  | Drive (p, l) -> sp "%sdrive %s %s\n" pad p.pin_name (level l)
  | Assign (d, x) -> sp "%s%s := %s\n" pad (expr d) (expr x)
  | Hold t -> sp "%shold %s\n" pad (time t)
  | Wait (c, t, el, e) ->
      sp "%swait %s%s%s\n%s" pad (expr c)
        (Option.fold ~none:"" ~some:(fun t -> " ~timeout:" ^ time t) t)
        (Option.fold ~none:"" ~some:(fun x -> " ~elapsed:" ^ expr x) el)
        (sub "else" e)
  | Fail e -> sp "%sfail %d\n" pad e
  | Goto s -> sp "%sgoto %d\n" pad s
  | Machine { start; states; on } ->
      sp "%smachine start %d%s\n%s" pad start
        (String.concat "" (List.map (fun (c, s) -> sp " ~on:(%s -> %d)" (expr c) s) on))
        (String.concat "" (List.map (fun (s, b) -> sp "%s  state %d:\n%s" pad s (list (ind + 4) b)) states))
  | Pop (ch, x) -> sp "%spop %s ~into:%s\n" pad ch.chan_name (expr x)
  | Push (ch, x) -> sp "%spush %s %s\n" pad ch.chan_name (expr x)
  (* IR version 2 *)
  | Raw { cells; else_ } -> sp "%scells %s\n%s" pad (String.concat "" (List.map (fun b -> if b then "1" else "0") cells)) (sub "else" (Option.value else_ ~default:[]))
  | Sym { syms; into; else_ } ->
      sp "%ssyms %s%s\n%s" pad (String.concat " " (List.map (fun s -> "[" ^ sym s ^ "]") syms))
        (Option.fold ~none:"" ~some:(fun v -> " ~into:" ^ expr v) into) (sub "else" (Option.value else_ ~default:[]))
  | Coded { over; else_ } -> sp "%scoded\n%s%s" pad (list (ind + 2) over) (sub "else" else_)
  | Feed { acc; over } -> sp "%sfeed %s\n%s" pad acc.acc_name (list (ind + 2) over)
  | Acc_check { acc; ok; else_ } ->
      sp "%schecksum %s%s\n%s" pad acc.acc_name (Option.fold ~none:"" ~some:(fun o -> " ~ok:" ^ expr o) ok) (sub "else" (Option.value else_ ~default:[]))
  | Park c -> sp "%spark %s\n" pad (expr c)
  | Timed { step; mark; from; at; on_edge; else_ } ->
      sp "%stimed%s%s%s%s\n%s%s" pad
        (Option.fold ~none:"" ~some:(fun (a : anchor) -> " ~mark:" ^ a.anc_name) mark)
        (Option.fold ~none:"" ~some:(fun (a : anchor) -> " ~from:" ^ a.anc_name) from)
        (Option.fold ~none:"" ~some:(fun (lo, hi) -> sp " ~at:[%s, %s]" (time lo) (time hi)) at)
        (Option.fold ~none:"" ~some:(fun c -> " ~on_edge:" ^ expr c) on_edge)
        (node (ind + 2) step) (sub "else" else_)
  | Peek (ch, d, i) -> sp "%speek %s ~at:%s ~into:%s\n" pad ch.chan_name (expr i) (expr d)
  | Commit ch -> sp "%scommit %s\n" pad ch.chan_name
  | Repeat { count; index; body } ->
      sp "%sloop %s%s\n%s" pad (expr count) (Option.fold ~none:"" ~some:(fun i -> " ~index:" ^ expr i) index) (list (ind + 2) body)
  | Store (t, i, v) -> sp "%s%s.%%(%s) <- %s\n" pad t.tbl_name (expr i) (expr v)

let steps ind l = String.concat "" (List.map (node ind) l)

let program (p : program) =
  String.concat ""
    (List.map
       (fun (i : instance) ->
         sp "instance %s\n%s" i.i_name
           (String.concat ""
              (List.map (fun (t : transaction) -> sp "  transaction %s\n%s" t.t_name (steps 4 t.body)) i.process.transactions)))
       p.instances)

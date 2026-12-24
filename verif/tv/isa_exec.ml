(* Symbolic execution of an ISA A program from a block boundary to the next
   ones: paths of events in Irsem's vocabulary (so they compare with the
   IR's), over the same named inputs. Data semantics from Isa_sem; the
   port, channels, pins and waits here, at the level bisa.ml sections 1-3
   describe (no timing: an OUT's bits are slots in order, an IN takes the
   oldest captured bits or the next ones on the line). *)
module S = Jsverif.Smt
module E = Jsverif.Irsem
module B = Js_asic.Bisa
module IM = Map.Make (Int)
module SM = Map.Make (String)
open Isa_sem

type pbit = { b : S.t; fl : B.pflags }

type port = {
  pend : pbit list; (* OUT bits of a receive not yet on the line (a late IN reads the bits before them) *)
  rxq : S.t list; (* captured bits not read, oldest first *)
  lost : S.t;
  err : S.t;
  fresh : bool; (* the next OUT starts a frame *)
  recv : bool; (* a receive runs (PSTART): IN takes the next bits on the line *)
}

type st = {
  r : S.t array;
  fl : flags;
  pc : int;
  lr : int option;
  page : S.t IM.t;
  ons : (int * int) option array; (* src, target *)
  ports : port IM.t;
  evs : E.ev list;
  cond : S.t list;
  run : int;
  samples : S.t SM.t;
  pos : int SM.t;
  fuel : int;
  ns : string;
}

type fin = Done | Fail of int | At of int | Bound of string | Unsup of string | Stuck of string (* blocks for ever *)

type path = { pc_cond : S.t list; evs : E.ev list; fin : fin; final : st }

(* what the executor needs to know about the program's world *)
type env = {
  ops : B.op array;
  cert : Cert.t;
  line_of_port : int -> Protodsl.Ir.line; (* the IR line a port carries *)
  chan_of : int -> Protodsl.Ir.channel;
  cuts : int list; (* addresses where a path stops *)
  page_init : int -> S.t; (* a data page word at the segment start *)
  crc_wide : int -> bool;
}

let k16 = Isa_sem.k16
let no_port = { pend = []; rxq = []; lost = S.fls; err = S.fls; fresh = true; recv = false }

exception Stuck_op of string
let port st p = match IM.find_opt p st.ports with Some x -> x | None -> no_port
let set_port st p x = { st with ports = IM.add p x st.ports }
let setr st rd v = let r = Array.copy st.r in r.(rd) <- v; { st with r }

let emit (st : st) e : st =
  let st = { st with evs = e :: st.evs } in
  if E.timed e then { st with run = st.run + 1; samples = SM.empty } else st

let input st stream width =
  let k = Option.value ~default:0 (SM.find_opt stream st.pos) in
  (S.var (st.ns ^ stream ^ "#" ^ string_of_int k) width, { st with pos = SM.add stream (k + 1) st.pos })

let sample st key =
  match SM.find_opt key st.samples with
  | Some v -> (v, st)
  | None ->
      let v = S.var (st.ns ^ E.Names.sample key st.run) 1 in
      (v, emit { st with samples = SM.add key v st.samples } (E.Sample (key, v)))

exception Unsup_op of string

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsup_op s)) fmt

let ld env st off = match IM.find_opt off st.page with Some v -> v | None -> env.page_init off
let src_val st = function B.R r -> st.r.(r) | B.I i -> k16 (i land 0xFFFF)
let chan_id env ix = match List.assoc_opt ix env.cert.chans with Some c -> c | None -> unsup "channel index %d not in the certificate" ix
let pin_id env n = match List.assoc_opt n env.cert.pins with Some c -> c | None -> unsup "chip pin %d not in the certificate" n

(* the key of an event source (as Irsem names conditions) *)
let src_key env src =
  if src >= 0x30 && src <= 0x37 then
    match List.assoc_opt (src - 0x30) env.cert.watches with Some k -> k | None -> unsup "watch %d not in the certificate" (src - 0x30)
  else if src >= 0x20 && src <= 0x2F then
    let c = chan_id env ((src - 0x20) / 2) in
    if (src - 0x20) mod 2 = 0 then Printf.sprintf "data:%d" c else Printf.sprintf "room:%d" c
  else if src < 0x20 then Printf.sprintf "port%d.%d" (src / 4) (src mod 4)
  else unsup "event source %d" src

let line_key env p = match List.assoc_opt p env.cert.ports with Some k -> k | None -> unsup "port %d not in the certificate" p

(* one OUT bit on the line: a slot, the port's lost/err flags, the capture *)
let put env p st pt { b; fl } =
  let key = line_key env p in
  let rx, st = input st ("rx[" ^ key ^ "]") 1 in
  let oe = if fl.B.oe then (if fl.arb then S.bnot pt.lost else S.tru) else S.fls in
  let st = emit st (E.Slot { line = key; oe; tx = (if fl.oe then b else S.fls); rx }) in
  let pt =
    if fl.arb && fl.oe then { pt with lost = S.bor pt.lost (S.band oe (S.band b (S.bnot rx))) }
    else if fl.mon && fl.oe then { pt with err = S.bor pt.err (S.neq b rx) }
    else pt
  in
  let pt = if fl.cap then { pt with rxq = pt.rxq @ [ rx ] } else pt in
  (st, pt)

(* the pending bits of port p go on the line *)
let flush env st p =
  let pt = port st p in
  if pt.pend = [] then st
  else
    let st, pt = List.fold_left (fun (st, pt) pb -> put env p st pt pb) (st, { pt with pend = [] }) pt.pend in
    set_port st p pt

(* ~on entries armed on a port event (source 4p+2) of [ps] fire here: a
   fork per entry; the fired branch jumps to the handler, consuming it.
   Firing is checked at the points a port event can first be seen by the
   program (an IN, the drain, a WAIT) -- the handler runs before the op. *)
let with_fire (st : st) ps (k : st -> (st, 'f) Either.t list) : (st, 'f) Either.t list =
  let rec go e st =
    if e >= Array.length st.ons then k st
    else
      match st.ons.(e) with
      | Some (src, target) when src < 0x20 && src mod 4 = 2 && List.mem (src / 4) ps -> (
          let pt = port st (src / 4) in
          let f = S.bor pt.lost pt.err in
          let fire () =
            let ons = Array.copy st.ons in
            ons.(e) <- None;
            Either.Left { st with ons; pc = target; cond = f :: st.cond }
          in
          match S.to_bool f with
          | Some false -> go (e + 1) st
          | Some true -> [ fire () ]
          | None -> fire () :: go (e + 1) { st with cond = S.bnot f :: st.cond })
      | _ -> go (e + 1) st
  in
  go 0 st

let count st = function B.N n -> n | Nr r -> (match S.to_int st.r.(r) with Some n -> n land 31 | None -> unsup "a run-time bit count (r%d)" r)

(* one op: the successor states (forks on symbolic branches and decisions) *)
let step env st : (st, fin) Either.t list =
  let o = env.ops.(st.pc) in
  let st = { st with pc = st.pc + 1 } in
  let ok s = [ Either.Left s ] in
  let branch c target =
    match S.to_bool c with
    | Some true -> ok { st with pc = target }
    | Some false -> ok st
    | None -> [ Either.Left { st with pc = target; cond = c :: st.cond }; Either.Left { st with cond = S.bnot c :: st.cond } ]
  in
  match o with
  | Nop -> ok st
  | Alu { f; rd; ra; b; aux } ->
      let v, fl = Sem.alu f ~rd:st.r.(rd) ~a:st.r.(ra) ~b:(src_val st b) ~aux st.fl in
      let st = { st with fl } in
      ok (match v with Some v -> setr st rd v | None -> st)
  | Ldi { rd; imm } -> ok (setr st rd (k16 (imm land 0xFFFF)))
  | Crc { rd; rb; n; lsb; hi; poly } ->
      let width, pv = match List.assoc_opt poly env.cert.polys with Some x -> x | None -> unsup "CRC poly %d not in the certificate" poly in
      if width > 16 then
        let acc = S.concat st.r.(rd) st.r.(rd + 1) in
        let v = Sem.crc ~width ~poly:pv ~acc ~rb:st.r.(rb) ~n ~lsb ~hi in
        ok (setr (setr st rd (S.extract v 31 16)) (rd + 1) (S.extract v 15 0))
      else ok (setr st rd (Sem.crc ~width ~poly:pv ~acc:st.r.(rd) ~rb:st.r.(rb) ~n ~lsb ~hi))
  | Ld { rd; off } -> ok (setr st rd (ld env st off))
  | St { rd; off } -> ok { st with page = IM.add off st.r.(rd) st.page }
  | Ldx _ -> unsup "LDX (data page tables are not in the certificate yet)"
  | Push { ch; rd; pair } ->
      if pair then unsup "PUSH of a pair";
      let st = emit st (E.Push (chan_id env ch, [ st.r.(rd) ])) in
      ok { st with fl = { st.fl with p = S.fls } }
  | Pop { rd; ch; pair; nowait } ->
      let c = chan_id env ch in
      let take st =
        let v, st = input st (Printf.sprintf "host[%d]" c) 16 in
        let st = emit st (E.Pop (c, [ v ])) in
        (* a pair: two words of a byte FIFO, the first in the low byte *)
        let v, st =
          if pair then (
            let v2, st = input st (Printf.sprintf "host[%d]" c) 16 in
            let st = emit st (E.Pop (c, [ v2 ])) in
            (S.concat (S.extract v2 7 0) (S.extract v 7 0), st))
          else (v, st)
        in
        { (setr st rd v) with fl = { st.fl with p = S.fls } }
      in
      if not nowait then ok (take st)
      else [ Either.Left (take (emit st (E.Avail (c, true)))); Either.Left { (setr (emit st (E.Avail (c, false))) rd (k16 0)) with fl = { st.fl with p = S.tru } } ]
  | Chk { ch } ->
      let c = env.chan_of (chan_id env ch) in
      let v, st = sample st (if c.to_host then Printf.sprintf "room:%d" c.chan_id else Printf.sprintf "data:%d" c.chan_id) in
      ok { st with fl = { st.fl with z = S.bnot v } }
  | Out { p; r; n; fl } ->
      let n = count st n in
      let line = env.line_of_port p in
      let lsb = line.bit_order = Lsb_first in
      let pt = port st p in
      let pt = if pt.fresh then { pt with lost = S.fls; err = S.fls; fresh = false; recv = false } else pt in
      let v = st.r.(r) in
      let pbits = List.init n (fun i -> { b = (if lsb then S.bit v i else S.bit v (n - 1 - i)); fl }) in
      (* in a receive, our bits wait for the bits the program reads first (late INs) *)
      let st, pt = if pt.recv then (st, { pt with pend = pt.pend @ pbits }) else List.fold_left (fun (st, pt) pb -> put env p st pt pb) (st, pt) pbits in
      let pt = if fl.last then { pt with fresh = true } else pt in
      ok (set_port st p pt)
  | In { r; p; n } ->
      let late = List.mem (st.pc - 1) env.cert.late in
      let st = if late then st else flush env st p in
      with_fire st [ p ] @@ fun st ->
      let n = count st n in
      let line = env.line_of_port p in
      let key = line_key env p in
      let lsb = line.bit_order = Lsb_first in
      let pt = port st p in
      let rec take i st pt acc =
        if i = n then (st, pt, List.rev acc)
        else
          match pt.rxq with
          | b :: rest -> take (i + 1) st { pt with rxq = rest } (b :: acc)
          | [] ->
              if not pt.recv then raise (Stuck_op (Printf.sprintf "IN p%d, %d: a send's port has %d captured bits (no cap on its OUTs?)" p n i));
              let rx, st = input st ("rx[" ^ key ^ "]") 1 in
              let st = emit st (E.Slot { line = key; oe = S.fls; tx = S.fls; rx }) in
              take (i + 1) st pt (rx :: acc)
      in
      let st, pt, got = take 0 st pt [] in
      let arr = Array.of_list got in
      let v = S.concat_list (List.init 16 (fun j -> let i = 15 - j in if i >= n then S.fls else if lsb then arr.(i) else arr.(n - 1 - i))) in
      ok { (set_port (setr st r v) p pt) with fl = { st.fl with p = S.fls } }
  | Pstart { p; mode; _ } ->
      let pt = { (port st p) with lost = S.fls; err = S.fls; fresh = false; recv = true } in
      let st = if mode = 3 then emit st (E.Hunt (line_key env p)) else st in
      ok (set_port st p pt)
  | Pcfg { p; field = 7; _ } ->
      (* the drain: the frame's bits are out; a port event fires now; the
         captured bits nobody read are dropped. ASSUMED: bisa.ml/tport.ml
         define no CFG field 7 (barrel.ml passes aux[1:0] = 3, undefined);
         this is the meaning barrel_lower's arbitration needs (its won path
         never reads the frame's captured bits). *)
      let st = flush env st p in
      with_fire st [ p ] (fun st -> ok (set_port st p { (port st p) with rxq = [] }))
  | Pcfg { p; field = 6; _ } -> let st = flush env st p in ok (set_port st p { (port st p) with fresh = true })
  | Pcfg _ -> ok st
  | Pstat { what; _ } -> unsup "PSTAT %d" what
  | Pabort { p } -> ok (set_port st p no_port)
  | Time _ -> unsup "TIME (an elapsed time)"
  | Sett _ | Addt _ | Sflg _ -> ok st
  | Drv { pin; level; _ } ->
      let lvl = match level with 0 -> Protodsl.Ir.Low | 1 -> High | _ -> Released in
      ok (emit st (E.Drive (pin_id env pin, lvl)))
  | Tsmp _ -> unsup "TSMP (pulse lines)"
  | Rdp { rd; pin } ->
      let v, st = sample st (Printf.sprintf "pin%d" (pin_id env pin)) in
      ok (setr st rd (S.zext v 16))
  | Evt { rd; src } ->
      if src < 0x20 && src mod 4 = 2 then
        let pt = port st (src / 4) in
        ok (setr st rd (S.zext (S.bor pt.lost pt.err) 16))
      else
        let v, st = sample st (src_key env src) in
        ok (setr st rd (S.zext v 16))
  | B { cc; target } -> branch (Sem.cc st.fl cc) target
  | Bi { kind; ra; imm; target } ->
      let v = st.r.(ra) and i = k16 imm in
      branch (match kind with Beq -> S.eq v i | Bne -> S.neq v i | Bltu -> S.ult v i) target
  | Jmp { target } -> ok { st with pc = target }
  | Call { target } -> ok { st with pc = target; lr = Some st.pc }
  | Ret -> (match st.lr with Some a -> ok { st with pc = a } | None -> unsup "RET without CALL")
  | Done -> [ Either.Right Done ]
  | Fail { e } -> [ Either.Right (Fail e) ]
  | Wait { src0; src1 } ->
      let st = IM.fold (fun p _ st -> flush env st p) st.ports st in
      with_fire st (IM.fold (fun p _ l -> p :: l) st.ports []) @@ fun st ->
      let none = B.src_none and t = B.src_t in
      if src0 = none && src1 = t then ok { (emit st E.Hold) with fl = { st.fl with z = S.tru } }
      else if src0 = none && src1 = none then ok { (emit st (E.Wait ("true", true))) with fl = { st.fl with z = S.fls } }
      else if src1 = none then ok { (emit st (E.Wait (src_key env src0, true))) with fl = { st.fl with z = S.fls } }
      else if src1 = t then
        let k = src_key env src0 in
        (* a chain of chunks of one wait (a long timer): only the first may fire *)
        let chained = match st.evs with E.Wait (k', false) :: _ when k' = k -> true | _ -> false in
        (if chained then [] else [ Either.Left { (emit st (E.Wait (k, true))) with fl = { st.fl with z = S.fls } } ])
        @ [ Either.Left { (emit st (E.Wait (k, false))) with fl = { st.fl with z = S.tru } } ]
      else unsup "WAIT on two sources %d %d" src0 src1
  | On { entry; src; target } ->
      let ons = Array.copy st.ons in
      ons.(entry) <- Some (src, target);
      ok { st with ons }
  | Off { mask } ->
      let ons = Array.mapi (fun e x -> if mask land (1 lsl e) <> 0 then None else x) st.ons in
      ok { st with ons }

let max_paths = 20000

(* every path from [st] to a cut, an end, or a bound *)
let explore env (st0 : st) : path list =
  let out = ref [] and n = ref 0 in
  let fin st f =
    let st = match f with Done | Fail _ | At _ -> IM.fold (fun p _ st -> flush env st p) st.ports st | _ -> st in
    incr n; out := { pc_cond = List.rev st.cond; evs = List.rev st.evs; fin = f; final = st } :: !out in
  let rec go st first =
    if !n > max_paths then fin st (Bound "paths")
    else if (not first) && List.mem st.pc env.cuts then fin st (At st.pc)
    else if st.fuel <= 0 then fin st (Bound "steps")
    else if st.pc < 0 || st.pc >= Array.length env.ops then fin st (Unsup "off the end of the program")
    else
      match step env { st with fuel = st.fuel - 1 } with
      | exception Unsup_op m -> fin st (Unsup (Printf.sprintf "%d %s: %s" st.pc (B.show env.ops.(st.pc)) m))
      | exception Stuck_op m -> fin st (Stuck (Printf.sprintf "%d %s: %s" st.pc (B.show env.ops.(st.pc)) m))
      | succ -> List.iter (function Either.Left s -> go s false | Either.Right f -> fin st f) succ
  in
  go st0 true;
  List.rev !out

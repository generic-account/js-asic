(* Symbolic execution of an ISA A program (Bisa 3, ISA A revision 2) from a
   block boundary to the next ones: paths of events in Irsem's vocabulary
   (so they compare with the IR's), over the same named inputs. Data
   semantics from Isa_sem; the ports (tport.ml section 2-3), channels,
   pins, the condition unit and the waits here, at the level of order (no
   timing: the timing contract, Barrel_check / Barrel_time, is assumed).

   Port model (docs/verification.md, "ISA port model"):
   - an item op (OUT, OUTC) is a word of n bits: n slots on its line, in
     wire order, made when the op is accepted. tx: we drive (oe), else
     released; keep: its n reads are a result, queued; mon / arb: each
     driven bit is read and compared (sticky mis; lost: a 1 sent and a 0
     read, after which the word's bits are released);
   - rep: the word repeats while nothing follows; a repeat is made when an
     IN needs a result and none is queued (the timing contract: the next
     item or the STOP comes before a repeat nobody reads begins);
   - a loss (arb) turns the word into a repeating RX word whose result is
     queued (kept) and drops the next item op on the port (tport: "the
     pending item is dropped"; or the ~on cuts it);
   - IN takes the oldest result; PSTAT reads (and clears) lost and mis;
     the flags under, over and late are 0 (the timing contract);
   - PCFG waits for the port's idle: it blocks for ever on a repeating
     word (busy while current);
   - an armed ~on on a port's event fires where the thread is sure to see
     the flag: an IN or a PCFG on that port, a WAIT, PSTAT (the handler
     runs before the op).
   Rx inputs: on a line with one port, the k-th slot reads rx[line]#k; on
   a line with a tx and an rx pin (two ports, [env.split]), the k-th read
   (rx port, or a tx word's readback through rnet). The condition unit:
   entry k's level and fired bit are the IR's condition (canonical key
   "cond<k>"): its value at a sample, its event at a wait. *)
module S = Jsverif.Smt
module E = Jsverif.Irsem
module B = Js_asic.Bisa
module IM = Map.Make (Int)
module SM = Map.Make (String)
open Isa_sem

type word = { wn : int; wtx : S.t list; (* the bits we would drive, wire order *) wf : B.pf }

type port = {
  res : S.t list list; (* results not yet taken (each: its reads, wire order), oldest first *)
  rep : word option; (* the current word repeats while nothing follows *)
  lost : S.t;
  mis : S.t;
  idle : bool; (* no item since the port was stopped (a hunt word hunts) *)
  drop : bool; (* lost: the next item op is dropped *)
  mode : int option; (* the configured mode, if known *)
  armed : bool; (* rep is an armed RX word whose first instance is not made yet *)
  ahead : (int * E.ev list) option; (* the last item, an RX word: its slots, the events just after them *)
}

type st = {
  r : S.t array;
  fl : flags;
  pc : int;
  lr : int option;
  page : S.t IM.t;
  ons : (int * int) option array; (* src, target *)
  ports : port IM.t;
  sflags : S.t IM.t; (* soft flag k (1 bit) *)
  evs : E.ev list;
  cond : S.t list;
  run : int;
  samples : S.t SM.t;
  pos : int SM.t;
  fuel : int;
  ns : string;
  fired : bool; (* an ~on fired on this path *)
  cph : (bool * int) IM.t; (* a wide channel word's POP?s: its first found it empty, entries still to pop *)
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
  split : string list; (* lines with a tx port and an rx port *)
}

let k16 = Isa_sem.k16

(* JS_TV_LENIENT=1: a PCFG on a port with a repeating word stops it (to see past that finding) *)
let lenient = ref (Sys.getenv_opt "JS_TV_LENIENT" = Some "1")
let no_port = { res = []; rep = None; lost = S.fls; mis = S.fls; idle = true; drop = false; mode = None; armed = false; ahead = None }

exception Stuck_op of string
exception Unsup_op of string

let unsup fmt = Printf.ksprintf (fun s -> raise (Unsup_op s)) fmt
let port st p = match IM.find_opt p st.ports with Some x -> x | None -> no_port
let set_port st p x = { st with ports = IM.add p x st.ports }
let setr st rd v = let r = Array.copy st.r in r.(rd) <- v; { st with r }

let emit (st : st) e : st =
  let adv = E.advances st.evs e in
  let st = { st with evs = e :: st.evs } in
  if adv then { st with run = st.run + 1; samples = SM.empty } else st

let input st stream width =
  let k = Option.value ~default:0 (SM.find_opt stream st.pos) in
  (S.var (st.ns ^ stream ^ "#" ^ string_of_int k) width, { st with pos = SM.add stream (k + 1) st.pos })

(* a host FIFO's next ring word: the host writes values of the FIFO's
   width w (Bhost push: ceil(w/16) ring words, low first), so an entry's
   bits above w are 0 (the engine may read them: PAR over the word) *)
let host_input env st c =
  let w = (env.chan_of c).chan_width in
  let stream = Printf.sprintf "host[%d]" c in
  let k = Option.value ~default:0 (SM.find_opt stream st.pos) in
  let v, st = input st stream 16 in
  let nb = min 16 (w - (16 * (k mod E.chunks w))) in
  ((if nb >= 16 then v else S.zext (S.extract v (nb - 1) 0) 16), st)

let sample st key =
  match SM.find_opt key st.samples with
  | Some v -> (v, st)
  | None ->
      let v = S.var (st.ns ^ E.Names.sample key st.run) 1 in
      (v, emit { st with samples = SM.add key v st.samples } (E.Sample (key, v)))

(* a value the model does not know (timing, stamps): fresh per use *)
let junk st what width =
  let k = Option.value ~default:0 (SM.find_opt "junk" st.pos) in
  (S.var (Printf.sprintf "%sj.%s@%d#%d" st.ns what st.pc k) width, { st with pos = SM.add "junk" (k + 1) st.pos })

let ld env st off = match IM.find_opt off st.page with Some v -> v | None -> env.page_init off
let src_val st = function B.R r -> st.r.(r) | B.I i -> k16 (i land 0xFFFF)
let chan_id env ix = match List.assoc_opt ix env.cert.chans with Some c -> c | None -> unsup "channel index %d not in the certificate" ix
let pin_id env n = match List.assoc_opt n env.cert.pins with Some c -> c | None -> unsup "chip pin %d not in the certificate" n
let line_key env p = match List.assoc_opt p env.cert.ports with Some k -> k | None -> unsup "port %d not in the certificate" p

(* the key of an event source, as Irsem names conditions (canonical) *)
let src_key env src =
  match B.decode_src src with
  | S_always -> "true"
  | S_level k | S_fired k -> Printf.sprintf "cond%d" k
  | S_pin_low p -> Printf.sprintf "pinlow%d" (pin_id env p)
  | S_data c -> Printf.sprintf "data:%d" (chan_id env c)
  | S_room c -> Printf.sprintf "room:%d" (chan_id env c)
  (* Bisa 6's thresholds (has_room ~words:k): the certificate does not
     name their channels yet, so a program with one is not validated *)
  | S_thr j -> unsup "event source %d (threshold %d: has_room ~words, the thresh token)" src j
  | _ -> unsup "event source %d" src

let is_port_event src = match B.decode_src src with S_event _ -> true | _ -> false
let wait_key keys = String.concat "|" (List.sort_uniq compare keys)

(* one slot of port p: the bit we drive (if tx), read or not *)
let slot env p st (pt : port) ~(f : B.pf) (b : S.t) =
  let key = line_key env p in
  let split = List.mem key env.split in
  let oe = if f.tx then (if f.arb then S.bnot pt.lost else S.tru) else S.fls in
  let reads = f.keep || ((f.mon || f.arb) && f.tx) in
  (* rx: per slot on a one-port line; per read on a split line *)
  let rx, st =
    if (not split) || reads then input st ("rx[" ^ key ^ "]") 1 else (S.fls, st)
  in
  let st = emit st (E.Slot { line = key; oe; tx = (if f.tx then b else S.fls); rx }) in
  let pt =
    if f.arb && f.tx then { pt with lost = S.bor pt.lost (S.band oe (S.band b (S.bnot rx))) }
    else if f.mon && f.tx then { pt with mis = S.bor pt.mis (S.neq b rx) }
    else pt
  in
  (st, pt, rx)

(* one instance of a word on port p: its slots, its result (keep) *)
let shift env p st (pt : port) (w : word) =
  let st, pt, reads =
    List.fold_left (fun (st, pt, acc) b -> let st, pt, rx = slot env p st pt ~f:w.wf b in (st, pt, rx :: acc)) (st, pt, []) w.wtx
  in
  let reads = List.rev reads in
  let pt = if w.wf.keep then { pt with res = pt.res @ [ reads ] } else pt in
  (st, pt, reads)

(* an item follows an armed word: the word's first instance is made (it
   goes out once, then the item) *)
let made env p st =
  let pt = port st p in
  match pt.rep with
  | Some w when pt.armed ->
      let st, pt, _ = shift env p st { pt with armed = false } w in
      (set_port st p pt, pt)
  | _ -> (st, pt)

(* ~on entries armed on a port event (source 64 + p) of [ps] fire here: a
   fork per entry; the fired branch jumps to the handler, consuming it *)
let with_fire (st : st) ps (k : st -> (st, 'f) Either.t list) : (st, 'f) Either.t list =
  let rec go e st =
    if e >= Array.length st.ons then k st
    else
      match st.ons.(e) with
      | Some (src, target) when is_port_event src && List.mem (src - 64) ps -> (
          let pt = port st (src - 64) in
          let f = S.bor pt.lost pt.mis in
          let fire () =
            let ons = Array.copy st.ons in
            ons.(e) <- None;
            Either.Left { st with ons; pc = target; cond = f :: st.cond; fired = true }
          in
          match S.to_bool f with
          | Some false -> go (e + 1) st
          | Some true -> [ fire () ]
          | None -> fire () :: go (e + 1) { st with cond = S.bnot f :: st.cond })
      | _ -> go (e + 1) st
  in
  go 0 st

let count st = function B.N n -> n | Nr r -> (match S.to_int st.r.(r) with Some n -> Js_asic.Bisa_sem.count_of_reg n | None -> unsup "a run-time bit count (r%d)" r)

(* a bit count: constant, or (nr) a fork per value of rs[3:0] (n = rs - 1
   + 1, 1..16) *)
let counts st = function
  | B.N n -> [ (n, st) ]
  | Nr r -> (
      match S.to_int st.r.(r) with
      | Some n -> [ (((n - 1) land 15) + 1, st) ]
      | None ->
          let low = S.extract (S.sub st.r.(r) (k16 1)) 3 0 in
          List.filter_map
            (fun n ->
              let c = S.eq low (S.of_int ~width:4 (n - 1)) in
              match S.to_bool c with Some false -> None | Some true -> Some (n, st) | None -> Some (n, { st with cond = c :: st.cond }))
            (List.init 16 (fun i -> i + 1)))

(* the bits of value v, n of them, in wire order (OUT: LSB first, msb: the low n bits MSB first) *)
let wire_bits v n ~msb = let w = Sem.out_word ~msb:(Sem.b1 msb) ~n:(Sem.k 5 n) v in List.init n (fun i -> S.bit w i)

let hunting (pt : port) (w : word) = pt.idle && w.wf.keep && (not w.wf.tx) && match pt.mode with Some m -> m land (1 lsl Js_asic.Tport.m_hs) <> 0 | None -> false

(* an item op's word goes to port p: the slots of its first instance *)
let put_word env p st (w : word) : (st, fin) Either.t list =
  let st, pt = made env p st in
  if pt.drop then [ Either.Left (set_port st p { pt with drop = false }) ]
  else
    let hunt = hunting pt w in
    let st = if hunt then emit st (E.Hunt (line_key env p)) else st in
    let pt = { pt with rep = None; idle = false } in
    (* an armed receive (Barrel_lower r3-a, JS_BARREL_ARMED): a repeating
       RX word drives nothing, so its slots are its reads; each instance,
       the first too, is made when an IN needs its result. The machine
       arms it ahead of the receive and keeps it across passes; a PABORT
       (stop_open, rearm) stops it with no slots *)
    (* a repeating hunt word (a stream after the hunt, eth_rx): the Hunt
       step stands for the pattern; the words after it are made, like an
       armed receive's, when an IN needs them *)
    if w.wf.rep && w.wf.keep && not w.wf.tx then [ Either.Left (set_port st p { pt with rep = Some w; armed = not hunt }) ]
    else
    let lost0 = pt.lost in
    let st, pt, reads = shift env p st pt w in
    let pt = { pt with rep = (if w.wf.rep then Some w else None); ahead = (if w.wf.tx || w.wf.rep || not w.wf.keep then None else Some (List.length w.wtx, st.evs)) } in
    if w.wf.arb && w.wf.tx && not (S.to_bool pt.lost = Some false) && lost0 != pt.lost then
      (* lost in this word: it becomes a repeating RX word, its reads kept,
         the next item dropped *)
      let lost_st =
        let pl = { pt with lost = S.tru; rep = Some { w with wtx = List.map (fun _ -> S.fls) w.wtx; wf = { B.rx_flags with rep = true } }; drop = true;
                   res = (if w.wf.keep then pt.res else pt.res @ [ reads ]) } in
        { (set_port st p pl) with cond = pt.lost :: st.cond }
      in
      let won_st = { (set_port st p { pt with lost = lost0 }) with cond = S.bnot pt.lost :: st.cond } in
      (match S.to_bool pt.lost with Some true -> [ Either.Left lost_st ] | _ -> [ Either.Left lost_st; Either.Left won_st ])
    else [ Either.Left (set_port st p pt) ]

(* IN's result: the oldest, or a repeat of the current word *)
let take env p st : st * S.t list =
  let pt = port st p in
  match pt.res with
  | r :: rest -> (set_port st p { pt with res = rest }, r)
  | [] -> (
      match pt.rep with
      | Some w when w.wf.keep ->
          let st, pt, _ = shift env p st { pt with armed = false } w in
          (match pt.res with r :: rest -> (set_port st p { pt with res = rest }, r) | [] -> assert false)
      | _ -> raise (Stuck_op (Printf.sprintf "IN p%d: no result will come (no keep word queued)" p)))

(* IN's alignment of a result of m bits (tport q[15:16-m], first bit at q[16-m]) to n *)
let align ?(lanes = false) st (al : B.align) reads n =
  let m = List.length reads in
  let junk, st = if m < 16 then junk st "q" (16 - m) else (S.zero 1, st) in
  let arr = Array.of_list reads in
  (* q: bit 16 - m + i = read i; on a lanes port (mode bit 15, tport
     section 4) the reads shift MSB first into the low bits: bit m-1-i =
     read i, the old q above *)
  let q =
    if lanes then S.concat_list (List.init 16 (fun j -> let b = 15 - j in if b < m then arr.(m - 1 - b) else S.bit junk (b - m)))
    else S.concat_list (List.init 16 (fun j -> let i = 15 - j - (16 - m) in if i >= 0 then arr.(i) else S.bit junk (15 - j))) in
  (Sem.align_of al ~n:(Sem.k 5 n) q, st)

let flags_ev pt = S.bor pt.lost pt.mis

(* one op: the successor states (forks on symbolic branches and decisions) *)
(* the DBNZ (at st.pc - 1) closes a chunk loop: its body ADDT; WAIT on T
   (a hold) or on T and one condition, the WAIT's timeout going to the
   DBNZ, its count symbolic, and the last event that hold or a timeout of
   that wait (chained) *)
let chunk_loop env st ra target =
  let a = st.pc - 1 in
  target = a - 2 && target >= 0
  && S.to_bool (snd (Sem.dbnz st.r.(ra))) = None
  && (match env.ops.(target) with B.Addt _ -> true | _ -> false)
  &&
  match env.ops.(a - 1) with
  | B.Wait { src0; src1; target = wt } ->
      let t = B.src_t and none = B.src_none in
      if src0 = t && src1 = none then (match st.evs with E.Hold :: _ -> true | _ -> false) (* a hold in chunks *)
      else
        let k = if src0 = t && src1 <> none && src1 <> t then Some (src1, true) else if src1 = t && src0 <> none && src0 <> t then Some (src0, wt = a) else None in
        (match k with
        | Some (s, to_dbnz) -> to_dbnz && (match st.evs with E.Wait (k', false) :: _ -> k' = src_key env s | _ -> false)
        | None -> false)
  | _ -> false

let step_op env st : (st, fin) Either.t list =
  let o = env.ops.(st.pc) in
  let st = { st with pc = st.pc + 1 } in
  let ok s = [ Either.Left s ] in
  let branch c target =
    match S.to_bool c with
    | Some true -> ok { st with pc = target }
    | Some false -> ok st
    | None -> [ Either.Left { st with pc = target; cond = c :: st.cond }; Either.Left { st with cond = S.bnot c :: st.cond } ]
  in
  let all_ports st = IM.fold (fun p _ l -> p :: l) st.ports [] in
  match o with
  | Nop -> ok st
  | Alu { f; rd; ra; b; aux } ->
      let v, fl = Sem.alu f ~rd:st.r.(rd) ~a:st.r.(ra) ~b:(src_val st b) ~aux:(k16 aux) st.fl in
      let st = { st with fl } in
      ok (match v with Some v -> setr st rd v | None -> st)
  | Ldi { rd; imm } -> ok (setr st rd (k16 (imm land 0xFFFF)))
  | Crc { rd; rb; n; lsb; hi; poly; wide } ->
      let width, pv = match List.assoc_opt poly env.cert.polys with Some x -> x | None -> unsup "CRC poly %d not in the certificate" poly in
      let wide = wide || width > 16 in
      let poly32 = (pv lsl (32 - width)) land 0xFFFFFFFF in
      let rd1 = if wide then st.r.(rd + 1) else st.r.(rd) in
      let lo, hi1 = Sem.crc ~wide:(Sem.b1 wide) ~poly32:(Sem.k 32 poly32) ~rd:st.r.(rd) ~rd1 ~rb:st.r.(rb) ~nm1:(Sem.k 3 (n - 1)) ~lsb:(Sem.b1 lsb) ~hi:(Sem.b1 hi) in
      ok (if wide then setr (setr st rd lo) (rd + 1) hi1 else setr st rd lo)
  | Ld { rd; off } -> ok (setr st rd (ld env st off))
  | St { rd; off } -> ok { st with page = IM.add off st.r.(rd) st.page }
  | Ldx { rd; ra; off } -> (
      (* a data-page table (Barrel_layout.tables: offset from table_base) *)
      let base = off - Jscompile.Barrel_layout.table_base in
      match List.find_opt (fun (o, ws) -> base >= o && base < o + List.length ws) env.cert.tables with
      | None -> unsup "LDX at %d: no table in the certificate" off
      | Some (o, ws) ->
          let words = Array.of_list (List.filteri (fun i _ -> i >= base - o) ws) in
          let n = Array.length words in
          let ix = st.r.(ra) in
          (* past the table: the last (a mux's index past its cases) *)
          let rec build i = if i = n - 1 then k16 words.(i) else S.ite (S.eq ix (k16 i)) (k16 words.(i)) (build (i + 1)) in
          ok (setr st rd (build 0)))
  | Stx { rd; ra; off } -> (
      (* the lowering does not emit it; a constant index only *)
      match S.to_int st.r.(ra) with
      | Some i -> ok { st with page = IM.add (off + i) st.r.(rd) st.page }
      | None -> unsup "STX at a run-time index")
  | Push { ch; rd; pair } ->
      let c = chan_id env ch in
      let st =
        if pair then emit (emit st (E.Push (c, [ S.zext (S.extract st.r.(rd) 7 0) 16 ]))) (E.Push (c, [ S.zext (S.extract st.r.(rd) 15 8) 16 ]))
        else emit st (E.Push (c, [ st.r.(rd) ]))
      in
      ok st
  | Pop { rd; ch; pair; nowait } ->
      let c = chan_id env ch in
      let take st =
        let v, st = host_input env st c in
        (* a wide word's later entry: the same pop as its first *)
        let st =
          match st.evs with
          | E.Pop (c', l) :: r when c' = c && List.length l < E.chunks (env.chan_of c).chan_width -> { st with evs = E.Pop (c, l @ [ v ]) :: r }
          | _ -> emit st (E.Pop (c, [ v ]))
        in
        (* a pair: two words of a byte FIFO, the first in the low byte *)
        let v, st =
          if pair then (
            let v2, st = host_input env st c in
            let st = emit st (E.Pop (c, [ v2 ])) in
            (S.concat (S.extract v2 7 0) (S.extract v 7 0), st))
          else (v, st)
        in
        let st = setr st rd v in
        if nowait then { st with fl = { st.fl with p = S.fls } } else st
      in
      (* a wide word's entries are there together (the host writes the
         word's entries before the engine pops it): a POP? after the
         word's first answers as the first did, with no decision *)
      let chunks = E.chunks (env.chan_of c).chan_width in
      let phase st empty = if chunks > 1 then { st with cph = IM.add c (empty, (if pair then chunks - 2 else chunks - 1)) st.cph } else st in
      let none st = { (setr st rd (k16 0)) with fl = { st.fl with p = S.tru } } in
      if not nowait then ok (take st)
      else (
        match IM.find_opt c st.cph with
        | Some (empty, n) when n > 0 ->
            let st = { st with cph = IM.add c (empty, n - (if pair then 2 else 1)) st.cph } in
            ok (if empty then none st else take st)
        | _ -> [ Either.Left (take (phase (emit st (E.Avail (c, true))) false)); Either.Left (none (phase (emit st (E.Avail (c, false))) true)) ])
  | Chk { ch; sub = _ } ->
      (* every sub-op sets CHK's flags (Bisa_sem.chk_flags). MARK, COMMIT
         and REWIND move the channel's take cursor (Bisa 6): at this
         level a POP is a take whether or not a cursor is set (as
         Irsem's stream), and a REWIND's words come again as new host
         inputs on both sides, so they have no event *)
      let c = env.chan_of (chan_id env ch) in
      let d, st = sample st (Printf.sprintf "data:%d" c.chan_id) in
      let r, st = sample st (Printf.sprintf "room:%d" c.chan_id) in
      ok { st with fl = Isa_sem.Sem.chk_flags st.fl ~data:d ~room:r }
  | Out { p; r; f; _ } when f.seg ->
      (* a segment (pulse lines): a level (tx: driven, keep: high) for r
         counts of the port's tick; an item *)
      let st, pt = made env p st in
      if pt.drop then ok (set_port st p { pt with drop = false })
      else
        let level = if not f.tx then Protodsl.Ir.Released else if f.keep then High else Low in
        ok (emit (set_port st p { pt with rep = None; idle = false }) (E.Seg { sline = line_key env p; level; len = st.r.(r) }))
  | Out { p; r; n; f; msb } -> List.concat_map (fun (n, st) -> put_word env p st { wn = n; wtx = wire_bits st.r.(r) n ~msb; wf = f }) (counts st n)
  | Outc { p; ch; n; f; msb } ->
      let c = chan_id env ch in
      let pt = port st p in
      if pt.drop then ok (set_port st p { pt with drop = false })
      else
        let v, st = host_input env st c in
        let st = emit st (E.Pop (c, [ v ])) in
        put_word env p st { wn = n; wtx = wire_bits v n ~msb; wf = f }
  | At { p } ->
      (* a delay segment: no slot; an item (the repeat stops) *)
      let st, pt = made env p st in
      if pt.drop then ok (set_port st p { pt with drop = false }) else ok (set_port st p { pt with rep = None; idle = false })
  | Drv { p; level } ->
      let st, pt = made env p st in
      if pt.drop then ok (set_port st p { pt with drop = false })
      else
        let lvl = match level with 0 -> Protodsl.Ir.Low | 1 -> High | _ -> Released in
        ok (emit (set_port st p { pt with rep = None; idle = false }) (E.Drive (pin_id env p, lvl)))
  | In { r; p; n; al } ->
      with_fire st [ p ] @@ fun st ->
      List.concat_map
        (fun (n, st) ->
          let lanes = match (port st p).mode with Some m -> m land 0x8000 <> 0 | None -> false in
          let st, reads = take env p st in
          let v, st = align ~lanes st al reads n in
          ok { (setr st r v) with fl = { st.fl with p = flags_ev (port st p) } })
        (counts st n)
  | Inc { ch; p; n; al } ->
      with_fire st [ p ] @@ fun st ->
      let lanes = match (port st p).mode with Some m -> m land 0x8000 <> 0 | None -> false in
      let st, reads = take env p st in
      let v, st = align ~lanes st al reads n in
      ok { (emit st (E.Push (chan_id env ch, [ v ]))) with fl = { st.fl with p = flags_ev (port st p) } }
  | Pcfg { p; reg; b; _ } when B.is_cond_port p ->
      (* a cond command: configuration (the image's records), SFLG, CLR *)
      if reg = B.ca_sflg then
        match b with
        | I m ->
            let sf = ref st.sflags in
            for k = 0 to 7 do
              if m land (1 lsl k) <> 0 then sf := IM.add k S.tru !sf;
              if m land (1 lsl (8 + k)) <> 0 then sf := IM.add k S.fls !sf
            done;
            ok { st with sflags = !sf }
        | R _ -> unsup "SFLG from a register"
      else ok st
  | Pcfg { p; reg; sub; b } ->
      (* CFG while idle: a wait for every item of the port *)
      let pt = port st p in
      if pt.rep <> None && not !lenient then raise (Stuck_op (Printf.sprintf "PCFG p%d waits for the port's idle, but a repeating word is current (no STOP before)" p));
      let st = if pt.rep <> None then set_port st p { pt with rep = None; armed = false } else st in
      with_fire st [ p ] @@ fun st ->
      let pt = port st p in
      let mode = if reg = 0 then (match b with I m -> Some m | R r -> S.to_int st.r.(r)) else pt.mode in
      let st = set_port st p { pt with mode } in
      (* r4-i2c: a [drive] of our open-drain clock's pin is its data port's
         co (x1, marked by bit 4): co on rests the clock low, off releases
         it (barrel_lower, Drive of a co clock) *)
      (match b with
      | I v when reg = 3 && sub = 1 && v land 16 <> 0 -> (
          let ck =
            match List.assoc_opt p env.cert.ports with
            | Some key -> (match String.split_on_char '/' key with [ _; _; c ] -> int_of_string_opt c | _ -> None)
            | None -> None
          in
          match ck with
          | Some c -> ok (emit st (E.Drive (c, if v land 1 <> 0 && v land 2 = 0 then Protodsl.Ir.Low else Released)))
          | None -> unsup "a clock drive (PCFG p%d x1) on a port with no clock in the certificate" p)
      | _ -> ok st)
  | Pstat { r; p } when B.is_cond_port p ->
      let k = p - 24 in
      let lv, st = sample st (Printf.sprintf "cond%d" k) in
      let fi, st = junk st "fired" 1 in
      ok (setr st r (S.concat_list [ S.zero 10; fi; lv; S.zero 4 ]))
  | Pstat { r; p } ->
      with_fire st [ p ] @@ fun st ->
      let pt = port st p in
      let t, st = junk st "pstat" 3 in
      let v = S.concat_list [ S.zero 8; S.fls; t; pt.lost; pt.mis; S.fls; S.fls ] in
      ok (set_port (setr st r v) p { pt with lost = S.fls; mis = S.fls })
  | Pabort { p } when B.is_cond_port p -> ok st
  | Pabort { p } -> ok (set_port st p { (port st p) with res = []; rep = None; idle = true; drop = false; armed = false })
  | Cin { r; k; cnt } ->
      if cnt then let v, st = junk st "count" 16 in ok (setr st r v)
      else
        let key = Printf.sprintf "cond%d" k in
        (match st.evs with
        | E.Sample _ :: E.Wait (k', true) :: _ when k' = key ->
            (* a stamp read again after the fired test that follows it (a
               consistent-read retry, Barrel_lower.long_timer): each retry
               is one more firing; past one, the path is bounded *)
            [ Either.Right (Bound "a stamp re-read") ]
        | _ ->
            let st = emit st (E.Wait (key, true)) in
            let v, st = junk st "stamp" 16 in
            ok { (setr st r v) with fl = { st.fl with p = S.fls } })
  | Time { rd } -> ok (setr st rd (S.var (st.ns ^ Printf.sprintf "time@%d" st.run) 16))
  | Sett _ | Addt _ -> ok st
  | Rdp { rd; p } ->
      let v, st = sample st (Printf.sprintf "pin%d" (pin_id env p)) in
      ok (setr st rd (S.zext v 16))
  | Evt { rd; src } ->
      if is_port_event src then ok (setr st rd (S.zext (flags_ev (port st (src - 64))) 16))
      else
        let v, st = sample st (src_key env src) in
        let v = match B.decode_src src with S_pin_low _ -> S.bnot v | _ -> v in
        let n = Array.length env.ops in
        let op a = if a < n then Some env.ops.(a) else None in
        (match (B.decode_src src, op st.pc, op (st.pc + 1)) with
        | S_level k, Some (B.Bi { kind = Bne; ra; imm = 0; target = ok_pc }), Some (B.Wait { src0; src1; _ })
          when ra = rd && (List.exists (fun s -> B.decode_src s = S_fired k) [ src0; src1 ]) ->
            (* Barrel_lower.level_first (r4-fuzzfix D8): the condition's
               level read before its WAIT, past it when it holds: that is
               the WAIT firing at once (the IR's wait fired) *)
            let t = B.src_t and none = B.src_none in
            let key s = src_key env s in
            let k = if src0 = t || src0 = none then key src1 else if src1 = t || src1 = none then key src0 else wait_key [ key src0; key src1 ] in
            let st = setr st rd (S.zext v 16) in
            (match S.to_bool v with
            | Some true -> ok { (emit st (E.Wait (k, true))) with pc = ok_pc }
            | Some false -> ok { st with pc = st.pc + 1 }
            | None -> [ Either.Left { (emit st (E.Wait (k, true))) with pc = ok_pc; cond = v :: st.cond }; Either.Left { st with pc = st.pc + 1; cond = S.bnot v :: st.cond } ])
        | _ -> ok (setr st rd (S.zext v 16)))
  | B { cc; target } -> branch (Sem.cc st.fl cc) target
  | Bi { kind; ra; imm; target } ->
      branch (Sem.bi kind st.r.(ra) ~imm:(Sem.k 8 imm)) target
  | Dbnz { ra; target } when chunk_loop env st ra target ->
      (* a long timer's chunk loop (ADDT; WAIT T or k; DBNZ) in its
         chained chunks: every pass left is one more timeout of the same
         wait (norm merges them; a firing is the first chunk's), and
         touches only the count and T (not modelled): on to the exit with
         the count spent *)
      ok (setr st ra (S.zero 16))
  | Dbnz { ra; target } ->
      let v, c = Sem.dbnz st.r.(ra) in
      let st = setr st ra v in
      (match S.to_bool c with
      | Some true -> ok { st with pc = target }
      | Some false -> ok st
      | None -> [ Either.Left { st with pc = target; cond = c :: st.cond }; Either.Left { st with cond = S.bnot c :: st.cond } ])
  | Jmp { target } -> ok { st with pc = target }
  | Call { target } -> ok { st with pc = target; lr = Some st.pc }
  | Ret -> (match st.lr with Some a -> ok { st with pc = a } | None -> unsup "RET without CALL")
  | Done -> [ Either.Right Done ]
  | Fail { e } -> [ Either.Right (Fail e) ]
  | Wait { src0; src1; target } ->
      with_fire st (all_ports st) @@ fun st ->
      let t = B.src_t and none = B.src_none in
      let next = st.pc in
      let go st pc e = Either.Left { (emit st e) with pc } in
      let key s = src_key env s in
      (* a chain of chunks of one wait (a long timer): a firing in a later
         chunk is the first chunk's (norm merges them) *)
      let chained k = match st.evs with E.Wait (k', false) :: _ when k' = k -> true | _ -> false in
      let rxv s = match B.decode_src s with S_rxv _ -> true | _ -> false in
      let txr s = match B.decode_src s with S_txr p -> Some p | _ -> None in
      if rxv src0 && src1 = none then [ Either.Left st ] (* a word: the IN after it takes it *)
      else if txr src0 <> None && src1 = none then (
        (* Barrel_lower else_label: the abort of a word queued ahead of
           its tests (hoist_after_in) waits until the word is current (the
           tested bit is through), then PABORT stops it in its first
           bit's first phase: none of its slots happen (assumed timing,
           docs/verification.md). Else a wait for room: no event *)
        let p = Option.get (txr src0) in
        let pt = port st p in
        match (pt.ahead, (if next < Array.length env.ops then Some env.ops.(next) else None)) with
        | Some (n, l), Some (B.Pabort { p = p' }) when p' = p && l == st.evs && pt.res <> [] ->
            let rec drop k l = if k = 0 then l else match l with _ :: r -> drop (k - 1) r | [] -> [] in
            [ Either.Left (set_port { st with evs = drop n st.evs } p { pt with ahead = None; res = [] }) ]
        | _ -> [ Either.Left st ])
      else if rxv src0 then
        (* a word, or the condition first (a stream ~until: then out) *)
        let k = key src1 in
        [ go st next (E.Wait (k, false)); go st target (E.Wait (k, true)) ]
      else if src0 = t && src1 = none then [ go st next E.Hold ]
      else if src0 = none && src1 = t then [ go st target E.Hold ]
      else if src0 = t then
        let k = key src1 in
        (if chained k then [] else [ go st target (E.Wait (k, true)) ]) @ [ go st next (E.Wait (k, false)) ]
      else if src1 = t then
        let k = key src0 in
        (if chained k then [] else [ go st next (E.Wait (k, true)) ]) @ [ go st target (E.Wait (k, false)) ]
      else if src1 = none then [ go st next (E.Wait (key src0, true)) ]
      else if src0 = none then [ go st target (E.Wait (key src1, true)) ]
      else
        let k = wait_key [ key src0; key src1 ] in
        if target = next then [ go st next (E.Wait (k, true)) ] else [ go st next (E.Wait (k, true)); go st target (E.Wait (k, true)) ]
  | On { entry; src; target } ->
      let ons = Array.copy st.ons in
      ons.(entry) <- Some (src, target);
      ok { st with ons }
  | Off { mask } ->
      let ons = Array.mapi (fun e x -> if mask land (1 lsl e) <> 0 then None else x) st.ons in
      ok { st with ons }

(* A software hunt's loop (the certificate's shunt; Barrel_lower.hunt, no
   ~within, NRZ, no clock): its ops checked against the hunt's shape (IN
   1 bit; a 1-bit test, or the bits shifted into an accumulator, masked
   and compared with the wire pattern; back to the top), the found label
   right after. It stands for the IR's Hunt step: the pattern's bits are
   not slots (as the port's hunt, mode hs); on at found, the loop's
   registers and the flags junk. Returns the registers it writes. *)
let shunt_at env pc =
  match List.assoc_opt pc env.cert.Cert.shunts with
  | None -> None
  | Some (found, p, w, wire) -> (
      let n = Array.length env.ops in
      let op a = if a < n then Some env.ops.(a) else None in
      let back a = match op a with Some (B.Jmp { target }) -> target = pc && (found < 0 || a + 1 = found) | _ -> false in
      let ret x a = if found < 0 || found = a then Some (x, a) else None in
      match op pc with
      | Some (B.In { r = b; p = p'; n = N 1; al = Lsb }) when p' = p -> (
          if w = 1 then
            match op (pc + 1) with
            | Some (B.Bi { kind; ra; imm = 0; target }) when ra = b && target = found && found >= 0 && kind = (if wire = 1 then B.Bne else B.Beq) && back (pc + 2) -> Some ((p, [ b ]), found)
            (* the test folded with the jump back: on to the op after it *)
            | Some (B.Bi { kind; ra; imm = 0; target }) when ra = b && target = pc && kind = (if wire = 1 then B.Beq else B.Bne) -> ret (p, [ b ]) (pc + 2)
            | _ -> None
          else
            match (op (pc + 1), op (pc + 2)) with
            | Some (B.Alu { f = ADD; rd = a; ra = a1; b = R a2; _ }), Some (B.Alu { f = OR; rd = a3; ra = a4; b = R b1; _ }) when a1 = a && a2 = a && a3 = a && a4 = a && b1 = b && a <> b -> (
                let i, t =
                  match op (pc + 3) with
                  | Some (B.Alu { f = AND; rd = t; ra; b = I m; _ }) when w < 16 && ra = a && m = (1 lsl w) - 1 -> (pc + 4, t)
                  | _ -> (pc + 3, a)
                in
                if w < 16 && t = a then None
                else
                  match (op i, op (i + 1)) with
                  | Some (B.Alu { f = CMP; ra; b = I x; _ }), Some (B.B { cc = Z; target }) when ra = t && x = wire && target = found && found >= 0 && back (i + 2) -> Some ((p, [ b; a; t ]), found)
                  | Some (B.Alu { f = CMP; ra; b = I x; _ }), Some (B.B { cc = NZ; target }) when ra = t && x = wire && target = pc -> ret (p, [ b; a; t ]) (i + 2)
                  | _ -> None)
            | _ -> None)
      | _ -> None)

let step env (st : st) : (st, fin) Either.t list =
  match shunt_at env st.pc with
  | Some ((p, regs), found) ->
      let st = emit st (E.Hunt (line_key env p)) in
      (* as after the loop's INs: the repeating RX word's instances made, none armed *)
      let st = set_port st p { (port st p) with armed = false; res = [] } in
      let st = List.fold_left (fun st r -> let v, st = junk st "hunt" 16 in setr st r v) st (List.sort_uniq compare regs) in
      let fl, st = List.fold_left (fun (l, st) _ -> let v, st = junk st "hflag" 1 in (v :: l, st)) ([], st) [ 1; 2; 3; 4 ] in
      let fl = match fl with [ z; c; n; pp ] -> { z; c; n; p = pp } | _ -> assert false in
      [ Either.Left { st with pc = found; fl } ]
  | None -> step_op env st

(* JS_TV_MAX_PATHS: ISA paths explored per cut before the rest are cut (bounded) *)
let max_paths = ref (match Sys.getenv_opt "JS_TV_MAX_PATHS" with Some n -> int_of_string n | None -> 20000)

(* ---------------- Path merging at joins ----------------
   Two states at the same address whose histories have the same shape
   (the same events, decisions and port structure, differing in values)
   merge into one: values become ite(the first's own condition, its,
   the other's), the condition their disjunction. Paths from one cut are
   disjoint (every fork splits on c / not c), so this is exact. A pulse
   send's per-bit branch (two symbols of one shape) then stays one path. *)

(* the part of two lists before their shared (physical) tail *)
let rec drop n l = if n <= 0 then l else match l with [] -> [] | _ :: r -> drop (n - 1) r

let split_tail a b =
  let la = List.length a and lb = List.length b in
  let a' = drop (la - lb) a and b' = drop (lb - la) b in
  let rec go pa pb a b = if a == b then (List.rev pa, List.rev pb, a) else match (a, b) with x :: ra, y :: rb -> go (x :: pa) (y :: pb) ra rb | _ -> (List.rev pa, List.rev pb, a) in
  let pa, pb, tail = go [] [] a' b' in
  let rec take n l = if n <= 0 then [] else match l with [] -> [] | x :: r -> x :: take (n - 1) r in
  (take (la - lb) a @ pa, take (lb - la) b @ pb, tail)

let ev_shape (a : E.ev) (b : E.ev) =
  match (a, b) with
  | Slot x, Slot y -> x.line = y.line
  | Seg x, Seg y -> x.sline = y.sline && x.level = y.level
  | Pop (c, l), Pop (c', l') -> c = c' && List.length l = List.length l'
  | Push (c, l), Push (c', l') -> c = c' && List.length l = List.length l'
  | Sample (k, v), Sample (k', v') -> k = k' && v == v'
  | Hunt x, Hunt y -> x = y
  | Drive (p, l), Drive (p', l') -> p = p' && l = l'
  | Wait (k, f), Wait (k', f') -> k = k' && f = f'
  | Hold, Hold -> true
  | Avail (c, f), Avail (c', f') -> c = c' && f = f'
  | Fired i, Fired j -> i = j
  | _ -> false

let port_shape (a : port) (b : port) =
  List.map List.length a.res = List.map List.length b.res
  && Option.map (fun w -> (w.wn, w.wf)) a.rep = Option.map (fun w -> (w.wn, w.wf)) b.rep
  && a.idle = b.idle && a.drop = b.drop && a.mode = b.mode && a.armed = b.armed

let mergeable (a : st) (b : st) =
  a.pc = b.pc && a.lr = b.lr && a.fired = b.fired && a.run = b.run && a.ons = b.ons
  && IM.equal ( = ) a.cph b.cph
  && SM.equal ( = ) (SM.remove "junk" a.pos) (SM.remove "junk" b.pos)
  && SM.equal ( == ) a.samples b.samples
  && List.length a.evs = List.length b.evs
  && IM.equal port_shape a.ports b.ports
  && IM.equal (fun _ _ -> true) a.sflags b.sflags
  &&
  let ea, eb, _ = split_tail a.evs b.evs in
  List.length ea = List.length eb && List.for_all2 ev_shape ea eb

let merge env (a : st) (b : st) : st =
  let ca, cb, common = split_tail a.cond b.cond in
  let ga = S.ands ca and gb = S.ands cb in
  let m x y = if x == y then x else S.ite ga x y in
  let ml = List.map2 m in
  let ea, eb, etail = split_tail a.evs b.evs in
  let mev (x : E.ev) (y : E.ev) : E.ev =
    match (x, y) with
    | Slot p, Slot q -> Slot { p with oe = m p.oe q.oe; tx = m p.tx q.tx; rx = m p.rx q.rx }
    | Seg p, Seg q -> Seg { p with len = m p.len q.len }
    | Pop (c, l), Pop (_, l') -> Pop (c, ml l l')
    | Push (c, l), Push (_, l') -> Push (c, ml l l')
    | e, _ -> e
  in
  let page = IM.merge (fun off x y -> match (x, y) with None, None -> None | _ -> let v o = Option.value ~default:(env.page_init off) o in Some (m (v x) (v y))) a.page b.page in
  let ports =
    IM.merge
      (fun _ x y ->
        match (x, y) with
        | Some (p : port), Some (q : port) ->
            Some { p with res = List.map2 ml p.res q.res; rep = (match (p.rep, q.rep) with Some w, Some w' -> Some { w with wtx = ml w.wtx w'.wtx } | r, _ -> r); lost = m p.lost q.lost; mis = m p.mis q.mis }
        | x, _ -> x)
      a.ports b.ports
  in
  let junk = max (Option.value ~default:0 (SM.find_opt "junk" a.pos)) (Option.value ~default:0 (SM.find_opt "junk" b.pos)) in
  { a with
    r = Array.map2 m a.r b.r;
    fl = { z = m a.fl.z b.fl.z; c = m a.fl.c b.fl.c; n = m a.fl.n b.fl.n; p = m a.fl.p b.fl.p };
    page; ports;
    sflags = IM.merge (fun _ x y -> match (x, y) with Some x, Some y -> Some (m x y) | x, _ -> x) a.sflags b.sflags;
    evs = List.map2 mev ea eb @ etail;
    cond = (match S.to_bool (S.bor ga gb) with Some true -> common | _ -> S.bor ga gb :: common);
    pos = (if junk > 0 then SM.add "junk" junk a.pos else a.pos);
    fuel = max a.fuel b.fuel }

(* JS_TV_MERGE=0: no merging (each path on its own) *)
let merging = ref (Sys.getenv_opt "JS_TV_MERGE" <> Some "0")

(* every path from [st] to a cut, an end, or a bound: states in address
   order (the lowest first, so both arms of a branch reach their join
   before either goes past it), merged where they meet *)
let trace2 = Sys.getenv_opt "JS_TV_TRACE" = Some "2"
let forks_at : (int, int) Hashtbl.t = Hashtbl.create 16

let explore env (st0 : st) : path list =
  let out = ref [] and n = ref 0 and steps = ref 0 in
  let fin st f =
    incr n;
    out := { pc_cond = List.rev st.cond; evs = List.rev st.evs; fin = f; final = st } :: !out
  in
  (* the work list: (state, first) *)
  let work = ref [ (st0, true) ] in
  (* the groups formed at the last join, not yet stepped *)
  let ready = ref [] in
  let pick () =
    match !ready with
    | g :: r -> ready := r; Some g
    | [] ->
    let best = List.fold_left (fun b (s, f) -> match b with Some (s', _) when s'.pc <= s.pc -> b | _ -> Some (s, f)) None !work in
    match best with
    | None -> None
    | Some (s, f) ->
        let same, rest = List.partition (fun (x, _) -> x.pc = s.pc) !work in
        (* merge the states at this address that can be *)
        (* by the events' count first (mergeable's costly part): a long
           run of exits at one join (a hunt loop's) stays linear *)
        let rec group acc = function
          | [] -> acc
          | ((x : st), fx) :: r ->
              let lx = List.length x.evs in
              let rec into = function
                | [] -> [ (lx, (x, fx)) ]
                | (ly, (y, fy)) :: ys when !merging && ly = lx && fx = fy && mergeable y x -> (ly, (merge env y x, fy)) :: ys
                | g :: ys -> g :: into ys
              in
              group (into acc) r
        in
        ignore f;
        let groups = List.map snd (group [] same) in
        work := rest;
        (match groups with g :: others -> ready := others; Some g | [] -> None)
  in
  let rec loop () =
    match pick () with
    | None -> ()
    | Some (st, first) ->
        incr steps;
        if trace2 && !steps mod 500 = 0 then Printf.eprintf "isa: %.1fs step %d pc %d paths %d work %d fuel %d evs %d\n%!" (Sys.time ()) !steps st.pc !n (List.length !work) st.fuel (List.length st.evs);
        let stop m =
          (* the budget spent: every state left ends here, bounded *)
          List.iter (fun (s, _) -> fin s (Bound m)) ((st, first) :: !ready @ !work);
          ready := [];
          work := []
        in
        (if !n > !max_paths then stop "paths"
         else if !steps land 63 = 0 && (match E.over_budget_isa () with Some m -> (stop m; true) | None -> false) then ()
         else if (not first) && List.mem st.pc env.cuts then fin st (At st.pc)
         else if st.fuel <= 0 then fin st (Bound "steps")
         else if st.pc < 0 || st.pc >= Array.length env.ops then fin st (Unsup "off the end of the program")
         else
           match step env { st with fuel = st.fuel - 1 } with
           | exception Unsup_op m -> fin st (Unsup (Printf.sprintf "%d %s: %s" st.pc (B.show env.ops.(st.pc)) m))
           | exception Stuck_op m -> fin st (Stuck (Printf.sprintf "%d %s: %s" st.pc (B.show env.ops.(st.pc)) m))
           | succ ->
               if trace2 && List.length succ > 1 then Hashtbl.replace forks_at st.pc (1 + Option.value ~default:0 (Hashtbl.find_opt forks_at st.pc));
               List.iter (function Either.Left s -> work := (s, false) :: !work | Either.Right f -> fin st f) succ);
        loop ()
  in
  loop ();
  if trace2 then Hashtbl.iter (fun pc k -> if k > 100 then Printf.eprintf "isa: %d forks at %d %s\n%!" k pc (B.show env.ops.(pc))) forks_at;
  List.rev !out

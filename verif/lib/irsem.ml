(* The IR's symbolic semantics at the event level: what a DSL program
   (dsl/src/ir.ml) does, as paths of events over symbolic inputs. Shared by
   translation validation (verif/tv: the ISA program must make the same
   events) and the spec layer (verif/spec: the events must satisfy the
   protocol's monitor). One semantics for both layers is what makes the
   composition argument go through (docs/verification.md).

   Level: time is abstracted to order. A frame is a sequence of bit
   {e slots} on its line, after character framing, stuffing and NRZI (the
   bits the port shifts: the barrel port does NRZ/Manchester and the bit
   clock, software does the rest, bisa.ml section 2), each with what this
   side drives (oe, value) and the bit it reads (an input). Steps give
   drives, waits (their outcome a decision), holds, host words popped
   and pushed, pin samples for tests, fail and done.

   Inputs are named by stream and position (Names), so that two
   executions (the IR here and the ISA in verif/tv) that read the same
   stream in the same order read the same symbol; that is what "for all
   inputs" means. Decisions (a wait's outcome, an ~on firing, a word
   available) are forks with a concrete label on the event, so paths of
   the two sides pair up by their decisions.

   Choices made where the DSL leaves room (documented in
   docs/verification.md, "IR semantics"):
   - an item's ~else_ (expect, chars, stuffing, monitored) runs at the
     end of the item (the whole item is read), as the port works; only
     arbitration acts at the bit;
   - the samples of one pin (or watched condition) between two timed
     events are one value: a run of steps sees the pins once;
   - a stream word underrun sends 0s (no ~else_), as Host FIFOs says. *)
open Protodsl.Ir
module S = Smt

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt
let chunks w = (w + 15) / 16

(* ---------------- Names ---------------- *)

module Names = struct
  (* the key of a line: its pins and clock (Barrel_lower.line_key's) *)
  let members (p : pin) = match p.kind with Lanes l -> l | _ -> [ p ]

  let line_key (l : line) =
    let ids = function None -> "-" | Some p -> String.concat "," (List.map (fun (q : pin) -> string_of_int q.pin_id) (members p)) in
    let clk = match l.timing with Clocked { clock; _ } | Clocked_by { clock; _ } -> string_of_int clock.pin_id | _ -> "-" in
    Printf.sprintf "%s/%s/%s" (ids l.tx) (ids l.rx) clk

  let rx line k = Printf.sprintf "rx[%s]#%d" line k
  let host ch k = Printf.sprintf "host[%d]#%d" ch k
  let sample key run = Printf.sprintf "smp[%s]@%d" key run
  let param id = Printf.sprintf "param#%d" id
  let pin_key (p : pin) = Printf.sprintf "pin%d" p.pin_id
end

(* ---------------- Events ---------------- *)

type ev =
  | Slot of { line : string; oe : S.t; tx : S.t; rx : S.t } (* 1-bit terms; oe: this side drives *)
  | Hunt of string
  | Drive of int * level (* pin id *)
  | Wait of string * bool (* condition key; true: it fired, false: timed out *)
  | Hold
  | Pop of int * S.t list (* channel id, 16-bit entries low first *)
  | Avail of int * bool (* a stream word was there (a non-blocking take) *)
  | Push of int * S.t list
  | Sample of string * S.t (* a pin / watched condition read for a test *)
  | Fired of int (* an ~on fired: its index in the armed list *)

let show_ev = function
  | Slot { line; oe; tx; rx } -> Printf.sprintf "slot %s oe=%s tx=%s rx=%s" line (S.show oe) (S.show tx) (S.show rx)
  | Hunt l -> "hunt " ^ l
  | Drive (p, l) -> Printf.sprintf "drive pin%d %s" p (match l with Low -> "low" | High -> "high" | Released -> "released")
  | Wait (k, f) -> Printf.sprintf "wait %s %s" k (if f then "fired" else "timeout")
  | Hold -> "hold"
  | Pop (c, l) -> Printf.sprintf "pop ch%d %s" c (String.concat "," (List.map S.show l))
  | Avail (c, b) -> Printf.sprintf "avail ch%d %b" c b
  | Push (c, l) -> Printf.sprintf "push ch%d %s" c (String.concat "," (List.map S.show l))
  | Sample (k, v) -> Printf.sprintf "sample %s %s" k (S.show v)
  | Fired i -> Printf.sprintf "~on %d fired" i

(* timed events: they separate runs (the sample naming) *)
let timed = function Slot _ | Wait _ | Hold | Pop _ -> true | _ -> false

(* ---------------- State ---------------- *)

module IM = Map.Make (Int)
module SM = Map.Make (String)

(* the continuation: the steps left, inside machines *)
type frame =
  | Steps of node list
  | Mach of { m : node; ons : (expr * int) list; states : (int * node list) list }

type fin =
  | Done
  | Failed of int
  | At_state of frame list (* a machine state's start (the kont, its Steps first) *)
  | Bound of string
  | Unsup of string

type st = {
  vars : S.t IM.t; (* var / result id -> value (full width) *)
  widths : int IM.t;
  pos : int SM.t; (* stream -> next position *)
  ns : string; (* the input namespace (a segment's) *)
  evs : ev list; (* newest first *)
  pc : S.t list; (* path condition, 1-bit terms *)
  run : int; (* timed events so far *)
  fuel : int; (* slots + steps left *)
  samples : S.t SM.t; (* this run's samples *)
}

type path = { p_pc : S.t list; p_evs : ev list (* in order *); p_vars : S.t IM.t; p_fin : fin; p_pos : int SM.t }

(* Decisions: which outcomes to explore (default: all). [cuts]: explore
   ~on firings at timed events (the spec layer: yes; TV: not yet). *)
type oracle = {
  cuts : bool;
  underrun : int -> bool; (* channel id: a stream without ~else_ may find no word (it sends 0s) *)
  wait : st -> string -> bool list; (* outcomes of a wait with a timeout *)
  avail : st -> int -> bool list;
  on_state : st -> frame list -> bool; (* true: end the path here (At_state) *)
  fire : st -> int -> bool; (* may ~on [i] fire here? *)
}

let default_oracle =
  { cuts = false; underrun = (fun _ -> true); wait = (fun _ _ -> [ true; false ]); avail = (fun _ _ -> [ true; false ]); on_state = (fun _ _ -> false); fire = (fun _ _ -> true) }

let input st stream width =
  let k = Option.value ~default:0 (SM.find_opt stream st.pos) in
  (S.var (st.ns ^ stream ^ "#" ^ string_of_int k) width, { st with pos = SM.add stream (k + 1) st.pos })

let emit st e =
  let st = { st with evs = e :: st.evs } in
  if timed e then { st with run = st.run + 1; samples = SM.empty } else st

let assume st c = match S.to_bool c with Some true -> Some st | Some false -> None | None -> Some { st with pc = c :: st.pc }

(* fork on a 1-bit condition: the states where it holds and where not *)
let split st c f_true f_false =
  match S.to_bool c with
  | Some true -> f_true st
  | Some false -> f_false st
  | None -> f_true { st with pc = c :: st.pc } @ f_false { st with pc = S.bnot c :: st.pc }

let burn st n = if st.fuel < n then None else Some { st with fuel = st.fuel - n }

(* ---------------- Expressions ---------------- *)

let var_width st id = match IM.find_opt id st.widths with Some w -> w | None -> unsupported "var %d: width unknown" id

let read_var st id width =
  match IM.find_opt id st.vars with
  | Some v -> v
  | None -> unsupported "var %d read before it has a value (width %d)" id width

(* a pin / watched condition, sampled once per run *)
let sample st key =
  match SM.find_opt key st.samples with
  | Some v -> (v, st)
  | None ->
      let v = S.var (st.ns ^ Names.sample key st.run) 1 in
      let st = emit { st with samples = SM.add key v st.samples } (Sample (key, v)) in
      (v, st)

let key_of_cond = Jscompile.Barrel_lower.show_cond

(* TV's canonical names of watched conditions (the condition unit's
   entry, a pin-low source; verif/tv): None = the condition's text *)
let canon : (expr -> string) option ref = ref None

(* lines whose tx and rx pins are separate ports (verif/tv): there the
   k-th rx input is the k-th bit read, not the k-th slot *)
let split_lines : string list ref = ref []

(* the name of a line's port (lines sharing a port: one name) *)
let line_alias : (string -> string) ref = ref Fun.id

let rec eval st (x : expr) : S.t * st =
  let w = x.width in
  match x.e with
  | Const b -> (S.const_bits b, st)
  | Reg (Param, _, id) -> (S.var (Names.param id) w, st)
  | Reg (_, _, id) -> (read_var st id w, st)
  | Op ("~:", [ a ]) ->
      let a, st = eval st a in
      (S.not_ a, st)
  | Op (("&:" | "|:" | "^:" | "+:" | "-:") as o, [ a; b ]) ->
      let a, st = eval st a in
      let b, st = eval st b in
      let f = match o with "&:" -> S.and_ | "|:" -> S.or_ | "^:" -> S.xor | "+:" -> S.add | _ -> S.sub in
      (f a b, st)
  | Op ("==:", [ a; b ]) ->
      let a, st = eval st a in
      let b, st = eval st b in
      (S.eq a b, st)
  | Op ("<:", [ a; b ]) ->
      let a, st = eval st a in
      let b, st = eval st b in
      (S.ult a b, st)
  | Op (o, _) -> unsupported "operator %s" o
  | Mux (s, cases) ->
      let sv, st = eval st s in
      let vs, st = eval_list st cases in
      let n = List.length vs in
      let last = List.nth vs (n - 1) in
      (* index past the list: the last *)
      let rec build i = function
        | [] -> last
        | [ v ] -> if i = n - 1 then v else last
        | v :: rest -> S.ite (S.eq sv (S.of_int ~width:sv.width i)) v (build (i + 1) rest)
      in
      (if sv.width < 62 && n > 1 lsl sv.width then unsupported "mux with more cases than its selector reaches");
      (build 0 vs, st)
  | Select (a, hi, lo) ->
      let a, st = eval st a in
      (S.extract a hi lo, st)
  | Concat l ->
      let vs, st = eval_list st l in
      (S.concat_list vs, st)
  | Shift (amt, l) ->
      let av, st = eval st amt in
      let vs, st = eval_list st l in
      let rec build i = function
        | [] -> S.zero w
        | v :: rest -> S.ite (S.eq av (S.of_int ~width:av.width i)) v (build (i + 1) rest)
      in
      (build 0 vs, st)
  | Is (p, lvl) ->
      let v, st = sample st (Names.pin_key p) in
      ((if lvl = Low then S.bnot v else v), st)
  | Rises _ | Falls _ | Stable _ | Has_data _ | Has_room _ -> sample st (cond_key x)
  | Index ({ tkind = `Const elts; elt; _ }, i) ->
      (* lx: a constant table; an index past the end reads 0 *)
      let iv, st = eval st i in
      let rec build k = function
        | [] -> S.zero elt
        | b :: rest -> if iv.width < 62 && k >= 1 lsl iv.width then S.zero elt else S.ite (S.eq iv (S.of_int ~width:iv.width k)) (S.const_bits b) (build (k + 1) rest)
      in
      (build 0 elts, st)
  | Index (t, _) -> unsupported "table %s (a var or host array)" t.tbl_name

and eval_list st l =
  let vs, st = List.fold_left (fun (acc, st) x -> let v, st = eval st x in (v :: acc, st)) ([], st) l in
  (List.rev vs, st)

(* a watched condition's key: channel conditions by channel id, others by text *)
and cond_key (x : expr) =
  match x.e with
  | Has_data (ch, _) -> Printf.sprintf "data:%d" ch.chan_id
  | Has_room (ch, _) -> Printf.sprintf "room:%d" ch.chan_id
  | _ -> (match !canon with Some f -> f x | None -> key_of_cond x)

(* the parts of an assignment target, MSB first *)
let rec dest_parts (d : expr) = match d.e with Concat l -> List.concat_map dest_parts l | Reg _ -> [ d ] | _ -> unsupported "assignment into %s" (key_of_cond d)

let assign st (d : expr) (v : S.t) =
  let parts = dest_parts d in
  let _, st =
    List.fold_left
      (fun (hi, st) (p : expr) ->
        let lo = hi - p.width + 1 in
        let pv = S.extract v hi lo in
        match p.e with
        | Reg (Param, n, _) -> unsupported "assignment to param %s" n
        | Reg (_, _, id) -> (lo - 1, { st with vars = IM.add id pv st.vars; widths = IM.add id p.width st.widths })
        | _ -> assert false)
      (v.width - 1, st) parts
  in
  st

(* ---------------- Frames ---------------- *)

type crc = { c_width : int; c_poly : int; c_reg : S.t (* c_width bits *) }

type fs = {
  line : line;
  lkey : string;
  lsb : bool;
  ours : bool; (* this side drives the current items *)
  arb : bool; (* inside an arbitration *)
  lost : S.t; (* lost so far (1 bit) *)
  mon : bool;
  mon_err : S.t;
  crcs : crc list; (* innermost first *)
  chars : (int * S.t) option; (* data bits of the current character so far, its parity so far *)
  char_cfg : ([ `Even | `Odd ] option * int * int) option; (* parity, stop bits, data bits *)
  char_ok : S.t; (* every character's parity and stop good so far *)
  char_bad_stop : S.t;
  stuff : (int * bool option) option; (* after, value *)
  run_bit : S.t option; (* stuffing: the last bit, the run length *)
  run_len : int; (* concrete when run_bit is constant-tracked; see stuff_check *)
  run_sym : S.t; (* the run length, symbolic (8 bits) *)
  stuff_err : S.t;
  nrzi : S.t option;
  last_rx : S.t; (* the last data bit's read value *)
  readback : bool; (* a send's field ~into: its bits are read *)
}

type fout = Fnormal | Felse of node list | Fcut of int

let slot st fs ~drive (b : S.t) : S.t * st =
  let reads = (not drive) || fs.arb || fs.mon || fs.readback in
  let rx, st = if reads || not (List.mem fs.lkey !split_lines) then input st ("rx[" ^ fs.lkey ^ "]") 1 else (S.fls, st) in
  let oe = if drive then S.bnot fs.lost else S.fls in
  let tx = if drive then b else S.fls in
  let st = emit st (Slot { line = fs.lkey; oe; tx; rx }) in
  (rx, st)

(* ~on cuts at a timed point: the armed entries (outer machine first) *)
let armed kont = List.concat_map (function Mach { ons; _ } -> ons | _ -> []) (List.rev kont)

let cut_points (o : oracle) kont st (k : st -> (st * fout) list) =
  if not o.cuts then k st
  else
    let ons = armed kont in
    List.concat_map (fun i -> if o.fire st i then [ (emit st (Fired i), Fcut i) ] else []) (List.init (List.length ons) Fun.id) @ k st

(* one line bit after coding: NRZI (a 0 changes the level) *)
let code_bit fs b =
  match fs.nrzi with
  | None -> (b, fs)
  | Some lvl ->
      let out = S.ite b lvl (S.bnot lvl) in
      (out, { fs with nrzi = Some out })

let decode_bit fs r =
  match fs.nrzi with
  | None -> (r, fs)
  | Some lvl ->
      let b = S.eq r lvl in
      (b, { fs with nrzi = Some r })

(* the bits that go through the port: (data bit wanted / read) after stuffing *)
type ctx = { o : oracle; kont : frame list }

(* a line bit: [b] the coded bit we would drive (if ours); returns the bit read *)
let line_bit c st fs ~drive b (k : st -> fs -> S.t -> (st * fout) list) =
  cut_points c.o c.kont st (fun st ->
      match burn st 1 with
      | None -> [ ({ st with evs = st.evs }, Fcut (-1)) ]
      | Some st ->
          let rx, st = slot st fs ~drive b in
          (* arbitration: a 1 sent and a 0 read is a loss *)
          let fs =
            if fs.arb && drive then { fs with lost = S.bor fs.lost (S.band b (S.bnot rx)) }
            else if fs.mon && drive then { fs with mon_err = S.bor fs.mon_err (S.neq b rx) }
            else fs
          in
          k st fs rx)

(* stuffing state after a data/stuffed bit [b] *)
let stuff_track fs (b : S.t) =
  match fs.stuff with
  | None -> fs
  | Some _ -> (
      match fs.run_bit with
      | None -> { fs with run_bit = Some b; run_sym = S.of_int ~width:8 1 }
      | Some last -> { fs with run_bit = Some b; run_sym = S.ite (S.eq b last) (S.add fs.run_sym (S.of_int ~width:8 1)) (S.of_int ~width:8 1) })

(* does a stuff bit follow now? *)
let stuff_due fs =
  match (fs.stuff, fs.run_bit) with
  | Some (after, value), Some last ->
      let full = S.eq fs.run_sym (S.of_int ~width:8 after) in
      (match value with None -> full | Some v -> S.band full (S.eq last (S.of_bool v)))
  | _ -> S.fls

(* a bit below chars: stuffing, then coding, then the slot *)
let rec port_bit c st fs ~drive b (k : st -> fs -> S.t -> (st * fout) list) =
  (* send b (coded), read back *)
  let cb, fs = code_bit fs b in
  line_bit c st fs ~drive cb (fun st fs rx ->
      let rb, fs = decode_bit fs rx in
      let fs = { fs with last_rx = rb } in
      (* the bit the items see: ours unless lost (then what was read) *)
      let seen = if drive then (if fs.arb then S.ite fs.lost rb b else b) else rb in
      let fs = stuff_track fs seen in
      let due = stuff_due fs in
      if fs.stuff = None then k st fs seen
      else
        split st due
          (fun st ->
            (* the complement bit; it starts the next run *)
            let last = Option.get fs.run_bit in
            let sb = S.bnot last in
            let cb, fs = code_bit fs sb in
            line_bit c st fs ~drive cb (fun st fs rx ->
                let rb, fs = decode_bit fs rx in
                (* a reader: a stuff bit equal to the run is an error *)
                let fs = if drive then fs else { fs with stuff_err = S.bor fs.stuff_err (S.eq rb last) } in
                let fs = { fs with run_bit = Some (if drive then sb else rb); run_sym = S.of_int ~width:8 1 } in
                k st fs seen))
          (fun st -> k st fs seen))

(* a data bit: CRC, then characters, then the port *)
and data_bit c st fs ~drive (b : S.t) (k : st -> fs -> S.t -> (st * fout) list) =
  let feed fs v =
    { fs with
      crcs =
        List.map
          (fun cr ->
            let msb = S.bit cr.c_reg (cr.c_width - 1) in
            let f = S.xor v msb in
            let sh = S.shl cr.c_reg (S.of_int ~width:cr.c_width 1) in
            { cr with c_reg = S.ite f (S.xor sh (S.of_int ~width:cr.c_width cr.c_poly)) sh })
          fs.crcs }
  in
  match fs.char_cfg with
  | None -> port_bit c st fs ~drive b (fun st fs seen -> k st (feed fs seen) seen)
  | Some (parity, stop, data) ->
      let n, par = match fs.chars with Some x -> x | None -> (0, S.fls) in
      let start k' = if n = 0 then port_bit c st fs ~drive S.fls (fun st fs _ -> k' st fs) else k' st fs in
      start (fun st fs ->
          port_bit c st fs ~drive b (fun st fs seen ->
              let data_rx = fs.last_rx in
              let fs = feed fs seen in
              let par = S.xor par seen in
              if n + 1 < data then k st { fs with chars = Some (n + 1, par) } seen
              else
                (* parity, then the stop bits *)
                let fs = { fs with chars = None } in
                let after_par st fs =
                  let rec stops i st fs =
                    if i = stop then k st { fs with last_rx = data_rx } seen
                    else
                      port_bit c st fs ~drive S.tru (fun st fs sb ->
                          let fs = if drive then fs else { fs with char_bad_stop = S.bor fs.char_bad_stop (S.bnot sb) } in
                          stops (i + 1) st fs)
                  in
                  stops 0 st fs
                in
                match parity with
                | None -> after_par st fs
                | Some p ->
                    let pb = if p = `Even then par else S.bnot par in
                    port_bit c st fs ~drive pb (fun st fs rb ->
                        let fs = if drive then fs else { fs with char_ok = S.band fs.char_ok (S.eq rb pb) } in
                        after_par st fs)))

(* the n bits of [v] in wire order *)
let wire_bits fs (v : S.t) n = List.init n (fun i -> if fs.lsb then S.bit v i else S.bit v (v.width - 1 - i))

(* send a list of bits (ours); the bits the items see and the bits read
   (rx, for ~into), in order *)
let rec send_bits2 c st fs bits (k : st -> fs -> (S.t * S.t) list -> (st * fout) list) =
  match bits with
  | [] -> k st fs []
  | b :: rest -> data_bit c st fs ~drive:true b (fun st fs seen -> let r = fs.last_rx in send_bits2 c st fs rest (fun st fs l -> k st fs ((seen, r) :: l)))

let send_bits c st fs bits k = send_bits2 c st fs bits (fun st fs l -> k st fs (List.map fst l))

let rec recv_bits c st fs n (k : st -> fs -> S.t list -> (st * fout) list) =
  if n = 0 then k st fs []
  else data_bit c st fs ~drive:false S.fls (fun st fs seen -> recv_bits c st fs (n - 1) (fun st fs l -> k st fs (seen :: l)))

(* bits read in wire order into an n-bit value (the rest of [width] zero) *)
let value_of_bits fs bits width =
  let n = List.length bits in
  let arr = Array.of_list bits in
  let bit_at i =
    (* bit i of the value *)
    if fs.lsb then if i < n then arr.(i) else S.fls else
      let j = width - 1 - i in
      if j < n then arr.(j) else S.fls
  in
  S.concat_list (List.init width (fun i -> bit_at (width - 1 - i)))

let const_int (x : expr) = match x.e with Const b when String.length b <= 30 -> Some (int_of_string ("0b" ^ b)) | _ -> None

let rec items c st fs ~recv (l : node list) (k : st -> fs -> (st * fout) list) : (st * fout) list =
  match l with
  | [] -> k st fs
  | n :: rest -> item c st fs ~recv n (fun st fs -> items c st fs ~recv rest k)

and item c st fs ~recv (n : node) (k : st -> fs -> (st * fout) list) =
  (* we drive these items: a send's (not by_receiver), a receive's by_receiver *)
  let drive = fs.ours in
  match n with
  | Field { x; bits; into; order = Some o } when (o = Lsb_first) <> fs.lsb ->
      (* lx (IR v2): the field's own bit order *)
      let lsb = fs.lsb in
      item c st { fs with lsb = o = Lsb_first } ~recv (Field { x; bits; into; order = None }) (fun st fs -> k st { fs with lsb })
  | Field { x; bits; into; order = _ } -> (
      let nb = match bits with None -> x.width | Some b -> (match const_int b with Some n -> min n x.width | None -> unsupported "field ~bits run-time") in
      if drive then (
        let v, st = eval st x in
        let fs0 = fs in
        let fs = { fs with readback = into <> None } in
        send_bits2 c st fs (wire_bits fs v nb) (fun st fs both ->
            let fs = { fs with readback = fs0.readback } in
            let seen = List.map fst both and read = List.map snd both in
            (* after a loss a field is read into itself; ~into: what rx read *)
            let st =
              if fs.arb then
                match x.e with
                | Reg ((Var | Result), _, _) | Concat _ -> assign st x (value_of_bits fs seen x.width)
                | _ -> st
              else st
            in
            let st = match into with Some d -> assign st d (value_of_bits fs read x.width) | None -> st in
            k st fs))
      else
        recv_bits c st fs nb (fun st fs got -> k (assign st x (value_of_bits fs got x.width)) fs))
  | Expect (cst, else_) ->
      if drive then (
        let v, st = eval st cst in
        send_bits c st fs (wire_bits fs v cst.width) (fun st fs _ -> k st fs))
      else
        recv_bits c st fs cst.width (fun st fs got ->
            let v, st = eval st cst in
            let ok = S.eq (value_of_bits fs got cst.width) v in
            split st ok (fun st -> k st fs) (fun st -> [ (st, Felse else_) ]))
  | Reserved cst ->
      if drive then (
        let v, st = eval st cst in
        send_bits c st fs (wire_bits fs v cst.width) (fun st fs _ -> k st fs))
      else recv_bits c st fs cst.width (fun st fs _ -> k st fs)
  | Skip n -> (
      match const_int n with
      | None -> unsupported "skip of a run-time count"
      | Some n ->
          let rec go i st fs = if i = n then k st fs else line_bit c st fs ~drive:false S.fls (fun st fs _ -> go (i + 1) st fs) in
          go 0 st fs)
  | Stream { ch; words; until = None; count = None; into = None; else_; keep = false } -> (
      let nw = match words with None -> 1 | Some w -> (match const_int w with Some n -> n | None -> unsupported "stream ~words run-time") in
      let width = ch.chan_width in
      let rec word i st fs =
        if i = nw then k st fs
        else if drive then
          (* a take: there or not *)
          List.concat_map
            (fun there ->
              let st = if else_ = None && not (c.o.underrun ch.chan_id) then st else emit st (Avail (ch.chan_id, there)) in
              if there then (
                let entries, st =
                  List.fold_left (fun (acc, st) _ -> let e, st = input st (Printf.sprintf "host[%d]" ch.chan_id) 16 in (acc @ [ e ], st)) ([], st)
                    (List.init (chunks width) Fun.id)
                in
                let wv = S.extract (S.concat_list (List.rev entries)) (width - 1) 0 in
                let st = emit st (Pop (ch.chan_id, entries)) in
                send_bits c st fs (wire_bits fs wv width) (fun st fs _ -> word (i + 1) st fs))
              else
                match else_ with
                | Some e -> [ (st, Felse e) ]
                | None -> send_bits c st fs (wire_bits fs (S.zero width) width) (fun st fs _ -> word (i + 1) st fs))
            (if else_ = None && not (c.o.underrun ch.chan_id) then [ true ] else c.o.avail st ch.chan_id)
        else
          recv_bits c st fs width (fun st fs got ->
              let v = value_of_bits fs got width in
              let entries = List.init (chunks width) (fun e -> S.zext (S.extract v (min (width - 1) ((16 * e) + 15)) (16 * e)) 16) in
              word (i + 1) (emit st (Push (ch.chan_id, entries))) fs)
      in
      word 0 st fs)
  | Stream { keep = true; _ } -> unsupported "stream ~keep"
  | Stream _ -> unsupported "stream with ~until / ~count / ~into"
  | Crc { width; poly; init; xor_out; ok; over } ->
      let cr = { c_width = width; c_poly = poly land ((1 lsl width) - 1); c_reg = S.of_int ~width init } in
      items c st { fs with crcs = cr :: fs.crcs } ~recv over (fun st fs ->
          let cr, rest = match fs.crcs with x :: r -> (x, r) | [] -> assert false in
          let fs = { fs with crcs = rest } in
          let sent = S.xor cr.c_reg (S.of_int ~width xor_out) in
          (* x^(width-1) first, whatever the line's order *)
          let bits = List.init width (fun i -> S.bit sent (width - 1 - i)) in
          if drive then send_bits c st fs bits (fun st fs _ -> k st fs)
          else
            recv_bits c st fs width (fun st fs got ->
                let m = S.ands (List.map2 S.eq got bits) in
                match ok with Some d -> k (assign st d m) fs | None -> k st fs))
  | Stuffed { after; value; over; else_ } ->
      let v = match value with None -> None | Some x -> Some (const_int x = Some 1) in
      let fs0 = fs in
      items c st { fs with stuff = Some (after, v); run_bit = None; run_sym = S.zero 8; stuff_err = S.fls } ~recv over (fun st fs ->
          (* the region's last bit may be followed by a stuff bit: port_bit did it *)
          let err = fs.stuff_err in
          let fs = { fs with stuff = fs0.stuff; run_bit = fs0.run_bit; run_sym = fs0.run_sym; stuff_err = fs0.stuff_err } in
          if drive then k st fs
          else match else_ with None -> k st fs | Some e -> split st (S.bnot err) (fun st -> k st fs) (fun st -> [ (st, Felse e) ]))
  | Chars { parity; stop; ok; over; else_; data } ->
      let fs0 = fs in
      items c st { fs with char_cfg = Some (parity, stop, data); chars = None; char_ok = S.tru; char_bad_stop = S.fls } ~recv over (fun st fs ->
          let good = fs.char_ok and bad_stop = fs.char_bad_stop in
          let fs = { fs with char_cfg = fs0.char_cfg; chars = fs0.chars; char_ok = fs0.char_ok; char_bad_stop = fs0.char_bad_stop } in
          if drive then k st fs
          else
            (* a stop read as 0 runs else_; a wrong parity too without ok *)
            let st = match ok with Some d -> assign st d (S.band good (S.bnot bad_stop)) | None -> st in
            let bad = if ok = None then S.bor bad_stop (S.bnot good) else bad_stop in
            match else_ with
            | None -> k st fs
            | Some e -> split st (S.bnot bad) (fun st -> k st fs) (fun st -> [ (st, Felse e) ]))
  | By_receiver l -> items c st { fs with ours = not fs.ours } ~recv l (fun st fs' -> k st { fs' with ours = fs.ours })
  | Monitored { over; else_ } ->
      items c st { fs with mon = true; mon_err = S.fls } ~recv over (fun st fs' ->
          let err = fs'.mon_err in
          let fs' = { fs' with mon = fs.mon; mon_err = fs.mon_err } in
          if not drive then k st fs' else split st (S.bnot err) (fun st -> k st fs') (fun st -> [ (st, Felse else_) ]))
  | Arbitration { won; over } ->
      let st = assign st won (if drive then S.tru else S.fls) in
      items c st { fs with arb = true; lost = S.fls } ~recv over (fun st fs' ->
          let st = if drive then assign st won (S.bnot fs'.lost) else st in
          (* the rest of the frame is a receive once lost *)
          k st { fs' with arb = false })
  | Branch (cnd, a, b) ->
      let v, st = eval st cnd in
      split st v (fun st -> items c st fs ~recv a k) (fun st -> items c st fs ~recv b k)
  (* ---- lx (IR version 2): the cheap ones; the rest are STUBs ---- *)
  | Park cst ->
      (* order level: as a reserved constant (the release at the read is timing) *)
      item c st fs ~recv (Reserved cst) k
  | Feed { acc = { reg; akind = Crc_acc { width; poly; _ }; _ }; over } ->
      (* a CRC over the items, from the accumulator's state; the state after *)
      let v, st = eval st reg in
      let cr = { c_width = width; c_poly = poly land ((1 lsl width) - 1); c_reg = v } in
      items c st { fs with crcs = cr :: fs.crcs } ~recv over (fun st fs ->
          let cr, rest = match fs.crcs with x :: r -> (x, r) | [] -> assert false in
          k (assign st reg cr.c_reg) { fs with crcs = rest })
  | Acc_check { acc = { reg; akind = Crc_acc { width; xor_out; _ }; _ }; ok; else_ } ->
      let v, st = eval st reg in
      let sent = S.xor v (S.of_int ~width xor_out) in
      let bits = List.init width (fun i -> S.bit sent (width - 1 - i)) in
      if drive then send_bits c st fs bits (fun st fs _ -> k st fs)
      else
        recv_bits c st fs width (fun st fs got ->
            let m = S.ands (List.map2 S.eq got bits) in
            let st = match ok with Some d -> assign st d m | None -> st in
            match else_ with None -> k st fs | Some e -> split st m (fun st -> k st fs) (fun st -> [ (st, Felse e) ]))
  | Feed { acc = { akind = Sum_acc _; _ }; _ } | Acc_check { acc = { akind = Sum_acc _; _ }; _ } -> unsupported "sum accumulators"
  | _ -> unsupported "item %s" (String.trim (List.hd (String.split_on_char '\n' (Jscompile.Irshow.node 0 n))))

let new_fs (line : line) ~recv =
  { line; lkey = !line_alias (Names.line_key line); lsb = line.bit_order = Lsb_first; ours = not recv; arb = false; lost = S.fls; mon = false; mon_err = S.fls; crcs = []; chars = None;
    char_cfg = None; char_ok = S.tru; char_bad_stop = S.fls; stuff = None; run_bit = None; run_len = 0; run_sym = S.zero 8; stuff_err = S.fls;
    nrzi = (if line.coding = Nrzi then Some (S.of_bool (line.idle <> Low)) else None); last_rx = S.fls; readback = false }

(* ---------------- Steps ---------------- *)

let finish st fin = { p_pc = List.rev st.pc; p_evs = List.rev st.evs; p_vars = st.vars; p_fin = fin; p_pos = st.pos }

(* lx: line properties this semantics does not model (STUB) *)
let lx_line (l : line) =
  (match l.coding with Cells _ -> unsupported "Coding.cells lines" | _ -> ());
  (match l.timing with Symbols _ -> unsupported "symbol lines" | Clocked { sample = Both; _ } | Clocked_by { sample = Both; _ } -> unsupported "~sample:Both" | _ -> ());
  if l.inverted then unsupported "line ~inverted";
  if l.de <> None then unsupported "line ~de"

(* goto [s] of the nearest machine *)
let rec goto o st kont s =
  let rec unwind = function
    | (Mach { states; _ } as m) :: rest -> (
        match List.assoc_opt s states with Some body -> Some (Steps body :: m :: rest) | None -> unsupported "goto %d: no such state" s)
    | _ :: rest -> unwind rest
    | [] -> None
  in
  match unwind kont with
  | None -> unsupported "goto outside a machine"
  | Some k -> enter_state o st k

and enter_state o st k = if o.on_state st k then [ finish st (At_state k) ] else run o st k

(* a cut by ~on [i] of the armed list: goto its target in its machine *)
and cut o st kont i =
  let ons = armed kont in
  let _, target = List.nth ons i in
  (* the machine that owns it: count from the outermost *)
  let rec owner j = function
    | (Mach { ons; _ } as m) :: rest ->
        let n = List.length ons in
        if i < j + n then (m, rest) else owner (j + n) rest
    | _ :: rest -> owner j rest
    | [] -> assert false
  in
  let outer_first = List.rev kont in
  let rec drop_to m = function (Mach _ as x) :: rest when x == m -> x :: rest | _ :: rest -> drop_to m rest | [] -> assert false in
  let m, _ = owner 0 (List.filter (function Mach _ -> true | _ -> false) outer_first) in
  goto o st (drop_to m kont) target

and run o st (kont : frame list) : path list =
  match kont with
  | [] -> [ finish st Done ]
  | Steps [] :: rest -> run o st rest
  | Mach _ :: rest -> run o st rest (* a state ended without goto: the machine ends *)
  | Steps (n :: more) :: rest -> (
      let k = Steps more :: rest in
      match burn st 1 with None -> [ finish st (Bound "fuel") ] | Some st -> step o st k n)

and frame_end o kont (outs : (st * fout) list) =
  List.concat_map
    (fun (st, f) ->
      match f with
      | Fnormal -> run o st kont
      | Felse steps -> run o st (Steps steps :: kont)
      | Fcut i when i < 0 -> [ finish st (Bound "fuel") ]
      | Fcut i -> cut o st kont i)
    outs

and timed_point o st kont (k : st -> path list) =
  if not o.cuts then k st
  else
    let ons = armed kont in
    List.concat_map (fun i -> if o.fire st i then cut o (emit st (Fired i)) kont i else []) (List.init (List.length ons) Fun.id) @ k st

and step o st kont (n : node) : path list =
  try
    match n with
    | Send (line, its) | Receive (line, None, its) ->
        let recv = match n with Receive _ -> true | _ -> false in
        let c = { o; kont } in
        if (match line.timing with Pulses _ -> true | _ -> false) then unsupported "pulses lines";
        lx_line line;
        frame_end o kont (items c st (new_fs line ~recv) ~recv its (fun st _ -> [ (st, Fnormal) ]))
    | Receive (line, Some h, its) ->
        let c = { o; kont } in
        lx_line line;
        let fs = new_fs line ~recv:true in
        let st = emit st (Hunt fs.lkey) in
        let body st = items c st fs ~recv:true its (fun st _ -> [ (st, Fnormal) ]) in
        let outs =
          match h.within with
          | None -> body st
          | Some _ -> List.concat_map (fun found -> if found then body st else [ (st, Felse h.else_) ]) (o.wait st ("hunt:" ^ fs.lkey))
        in
        frame_end o kont outs
    | Drive (p, l) -> run o (emit st (Drive (p.pin_id, l))) kont
    | Assign (d, x) ->
        let v, st = eval st x in
        run o (assign st d v) kont
    | Hold _ -> timed_point o st kont (fun st -> run o (emit st Hold) kont)
    | Wait (cnd, t, el, else_) ->
        if el <> None then unsupported "wait ~elapsed";
        let key = match cnd.e with Const "1" -> "true" | _ -> cond_key cnd in
        timed_point o st kont (fun st ->
            match t with
            | None -> run o (emit st (Wait (key, true))) kont
            | Some _ ->
                List.concat_map
                  (fun fired -> if fired then run o (emit st (Wait (key, true))) kont else run o (emit st (Wait (key, false))) (Steps else_ :: kont))
                  (o.wait st key))
    | Fail e -> [ finish st (Failed e) ]
    | Goto s -> goto o st kont s
    | Machine { start; states; on } ->
        let m = Mach { m = n; ons = on; states } in
        let body = match List.assoc_opt start states with Some b -> b | None -> unsupported "machine start" in
        (* an ~on true as the machine starts fires at once *)
        let k = Steps body :: m :: kont in
        timed_point o st k (fun st -> enter_state o st k)
    | Pop (ch, x) ->
        timed_point o st kont (fun st ->
            let entries, st =
              List.fold_left (fun (acc, st) _ -> let e, st = input st (Printf.sprintf "host[%d]" ch.chan_id) 16 in (acc @ [ e ], st)) ([], st)
                (List.init (chunks ch.chan_width) Fun.id)
            in
            let v = S.extract (S.concat_list (List.rev entries)) (ch.chan_width - 1) 0 in
            let st = emit st (Pop (ch.chan_id, entries)) in
            let v = if x.width <= v.width then S.extract v (x.width - 1) 0 else S.zext v x.width in
            run o (assign st x v) kont)
    | Push (ch, x) ->
        let v, st = eval st x in
        let w = v.width in
        let entries = List.init (chunks w) (fun e -> S.zext (S.extract v (min (w - 1) ((16 * e) + 15)) (16 * e)) 16) in
        run o (emit st (Push (ch.chan_id, entries))) kont
    | Branch (cnd, a, b) ->
        let v, st = eval st cnd in
        split st v (fun st -> run o st (Steps a :: kont)) (fun st -> run o st (Steps b :: kont))
    (* ---- lx (IR version 2) ---- *)
    (* time is order here: an anchored step is its step; a receive's
       window with ~else_ is a decision (the start came in it or not) *)
    | Timed { step = s; else_ = []; _ } -> step o st kont s
    | Timed { step = s; else_; _ } ->
        timed_point o st kont (fun st ->
            List.concat_map
              (fun inside -> if inside then step o (emit st (Wait ("window", true))) kont s else run o (emit st (Wait ("window", false))) (Steps else_ :: kont))
              (o.wait st "window"))
    | Repeat { count; index; body } -> (
        match const_int count with
        | None -> unsupported "loop with a run-time count"
        | Some n ->
            let pass k = (match index with Some i -> [ Assign (i, { e = Const (String.init i.width (fun b -> if (k lsr (i.width - 1 - b)) land 1 = 1 then '1' else '0')); width = i.width }) ] | None -> []) @ body in
            run o st (Steps (List.concat (List.init n pass)) :: kont))
    | _ -> unsupported "step %s" (String.trim (List.hd (String.split_on_char '\n' (Jscompile.Irshow.node 0 n))))
  with Unsupported m -> [ finish st (Unsup m) ]

(* ---------------- Entry points ---------------- *)

(* every var and result of a process with its width *)
let process_vars (p : process) =
  let tbl = Hashtbl.create 16 in
  let rec ex (x : expr) =
    (match x.e with Reg ((Var | Result | Shared), _, id) -> Hashtbl.replace tbl id x.width | _ -> ());
    List.iter ex (Jscompile.Target.sub_exprs x)
  in
  Jscompile.Target.process_nodes p (fun n -> List.iter ex (Jscompile.Target.node_exprs n));
  Hashtbl.fold (fun id w acc -> (id, w) :: acc) tbl [] |> List.sort compare

let var_name id k = Printf.sprintf "v%d.%d" id k

(* the initial state: every var word symbolic (v<id>.<word>), or given *)
let init ?(ns = "") ?(fuel = 2000) ?vals (p : process) =
  let vs = process_vars p in
  let vars =
    List.fold_left
      (fun m (id, w) ->
        let v =
          match vals with
          | Some f -> f id w
          | None -> S.concat_list (List.rev (List.init (chunks w) (fun k -> S.var (var_name id k) (min 16 (w - (16 * k))))))
        in
        IM.add id v m)
      IM.empty vs
  in
  { vars; widths = List.fold_left (fun m (id, w) -> IM.add id w m) IM.empty vs; pos = SM.empty; ns; evs = []; pc = []; run = 0; fuel; samples = SM.empty }

let run_from o st kont = try run o st kont with Unsupported m -> [ finish st (Unsup m) ]
let run_transaction o st (t : transaction) = run_from o st [ Steps t.body ]

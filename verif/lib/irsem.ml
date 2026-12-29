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
exception Budget_ev of string (* an exploration's budget spent (below: Budget) *)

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
  | Seg of { sline : string; level : level; len : S.t (* 16 bits *) }
    (* a pulse-line segment (verif/tv's soft lines only): the IR's length
       in cycles, the ISA's in its port's ticks *)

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
  | Seg { sline; level; len } -> Printf.sprintf "seg %s %s %s" sline (match level with Low -> "low" | High -> "high" | Released -> "released") (S.show len)

(* timed events: they separate runs (the sample naming) *)
let timed = function Slot _ | Wait _ | Hold | Pop _ | Seg _ -> true | _ -> false

(* does [e] after [prev] (the newest event so far) start a new run? A
   hold after a hold, or a wait after a timed-out wait on the same
   condition, continues one timed step (a long timer in chunks: TV's norm
   merges them), so the run (sample and time naming) does not advance;
   nor does a released pulse segment *)
let advances prev e =
  timed e
  && match (prev, e) with
     (* a released segment drives nothing: a delay before what follows,
        whose length is timing (it does not separate runs) *)
     | _, Seg { level = Released; _ } -> false
     | Hold :: _, Hold -> false
     | Wait (k, false) :: _, Wait (k', _) when k = k' -> false
     | _ -> true

(* ---------------- State ---------------- *)

module IM = Map.Make (Int)
module SM = Map.Make (String)

(* the continuation: the steps left, inside machines *)
type frame =
  | Steps of node list
  | Mach of { m : node; ons : (expr * int) list; states : (int * node list) list }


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
  nrzi_end : (string * int * S.t) option; (* the last Nrzi frame: its line, the run it ended in, its level *)
}


(* Decisions: which outcomes to explore (default: all). [cuts]: explore
   ~on firings at timed events (the spec layer: yes; TV: not yet). *)
type oracle = {
  cuts : bool;
  underrun : int -> bool; (* channel id: a stream without ~else_ may find no word (it sends 0s) *)
  wait : st -> string -> bool list; (* outcomes of a wait with a timeout *)
  avail : st -> int -> bool list;
  on_state : st -> frame list -> bool; (* true: end the path here (At_state) *)
  fire : st -> int -> bool; (* may ~on [i] fire here? *)
  loop : st -> node -> [ `No | `Head | `Body ];
      (* cut a counted loop at its head: before its zero test (Head), or
         past it, at a pass's start (Body) *)
  merge : bool; (* join the two arms of a branch item where they meet (verif/tv) *)
  bitrun : node -> (int * int) option;
      (* a branch item that starts a run of [len] branches on the bits
         j0, j0 + step, ... of one word, with the same arms (verif/tv: the
         certificate's, Barrel_lower.bit_loop): one counted loop over a
         shifted copy of the word *)
}

let default_oracle =
  { cuts = false; underrun = (fun _ -> true); wait = (fun _ _ -> [ true; false ]); avail = (fun _ _ -> [ true; false ]); on_state = (fun _ _ -> false); fire = (fun _ _ -> true); loop = (fun _ _ -> `No); merge = false; bitrun = (fun _ -> None) }

(* the spec layer's fixed inputs (verif/spec/frame_kit.ml: a bus that
   carries a given frame): an input's value by its name, else a symbol *)
let input_value : (string -> int -> S.t option) ref = ref (fun _ _ -> None)

let input st stream width =
  let k = Option.value ~default:0 (SM.find_opt stream st.pos) in
  let name = st.ns ^ stream ^ "#" ^ string_of_int k in
  ((match !input_value name width with Some v -> v | None -> S.var name width), { st with pos = SM.add stream (k + 1) st.pos })

let emits = ref 0
let deadline_hit = ref (fun () -> false)

let emit st e =
  incr emits;
  if !emits land 1023 = 0 && !deadline_hit () then raise (Budget_ev "deadline");
  let adv = advances st.evs e in
  let st = { st with evs = e :: st.evs } in
  if adv then { st with run = st.run + 1; samples = SM.empty } else st

(* the cycle counter (TIME), 16 bits: one value per run (steps take no
   time at this level), named by the run as samples are *)
let time_now st = S.var (st.ns ^ Printf.sprintf "time@%d" st.run) 16

let assume st c = match S.to_bool c with Some true -> Some st | Some false -> None | None -> Some { st with pc = c :: st.pc }

(* a pruning hook (the spec layer's bounds, verif/spec/frame_kit.ml): may
   a fork's side (the state, its new path condition) be taken? Default: yes *)
let feasible : (st -> S.t list -> bool) ref = ref (fun _ _ -> true)

(* The exploration's budget (verif/tv): forks per exploration (a cut's),
   a deadline (Unix time) and a heap cap (words). Past one, a fork ends
   its path as Bound (the step's paths so far are dropped with it): a
   coverage gap reported, not a verdict. *)
exception Budget = Budget_ev

let max_forks = ref (match Sys.getenv_opt "JS_TV_IR_MAX_FORKS" with Some n -> int_of_string n | None -> 200_000)
let deadline = ref infinity
let max_heap_words = ref (match Sys.getenv_opt "JS_TV_MAX_HEAP_MB" with Some n -> int_of_string n * 131072 | None -> max_int)
let forks = ref 0

let over_budget () =
  if !forks > !max_forks then Some "IR forks"
  else if !forks land 15 = 0 && Unix.gettimeofday () > !deadline then Some "deadline"
  else if !forks land 255 = 0 && (Gc.quick_stat ()).heap_words > !max_heap_words then Some "heap"
  else None

(* the ISA side's (Isa_exec.explore): the deadline and the heap cap *)
let over_budget_isa () =
  if Unix.gettimeofday () > !deadline then Some "deadline" else if (Gc.quick_stat ()).heap_words > !max_heap_words then Some "heap" else None

let () = deadline_hit := fun () -> Unix.gettimeofday () > !deadline || (Gc.quick_stat ()).heap_words > !max_heap_words

let budget () = match over_budget () with Some m -> raise (Budget m) | None -> ()

(* fork on a 1-bit condition: the states where it holds and where not *)
let split st c f_true f_false =
  match S.to_bool c with
  | Some true -> f_true st
  | Some false -> f_false st
  | None ->
      incr forks;
      budget ();
      let side c f = let pc = c :: st.pc in if !feasible st pc then f { st with pc } else [] in
      side c f_true @ side (S.bnot c) f_false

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

(* pulse lines whose bits the ISA makes as segments (verif/tv; the
   spec layer leaves it empty: a bit is a slot there). On these a sent
   bit is its symbol's segments, a reply (by_receiver in a receive) waits
   for the other side's start first, a read slot we start is the 1's
   first segment and then the read (a slot), and a readback is a sample
   of the pin after the segments *)
let soft_lines : string list ref = ref []

(* the name of a line's port (lines sharing a port: one name) *)
let line_alias : (string -> string) ref = ref Fun.id

(* An expression's value: Ir_eval's (the one definition, shared with the
   reference interpreter) over Smt terms; the leaves name inputs, read in
   the expression's left-to-right order, the state threaded through. *)
module Ev = Protodsl.Ir_eval.Make (Smt_comb)

let rec eval st (x : expr) : S.t * st =
  let cur = ref st in
  let leaf_v (y : expr) =
    let v, st' = leaf !cur y in
    cur := st';
    v
  in
  let v = try Ev.eval ~leaf:leaf_v x with Protodsl.Ir_eval.Unsupported m -> unsupported "%s" m in
  (v, !cur)

and leaf st (x : expr) : S.t * st =
  match x.e with
  | Reg (Param, _, id) -> (S.var (Names.param id) x.width, st)
  | Reg (_, _, id) -> (read_var st id x.width, st)
  | Is (p, lvl) ->
      let v, st = sample st (Names.pin_key p) in
      ((if lvl = Low then S.bnot v else v), st)
  | Rises _ | Falls _ | Stable _ | Has_data _ | Has_room _ -> sample st (cond_key x)
  (* a var or host array (constant tables are Ir_eval's) *)
  | Index (t, _) -> unsupported "table %s (a var or host array)" t.tbl_name
  | _ -> eval st x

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
  initiator : bool; (* a send (not a receive) *)
  bsh : S.t option; (* a bit run's word (16 bits), shifted to its next bit *)
}

type fout =
  | Fnormal
  | Felse of node list
  | Fcut of int
  (* a loop head the oracle cuts at (verif/tv): the loop's item and its
     ancestors (innermost first, the step last), the passes left (<> 0),
     the frame state, and how to go on from there *)
  | Floop of { item : node; anc : node list; rem : S.t; fs : fs; resume : st -> fs -> S.t -> (st * fout) list }
  | Fjoin of fs (* a branch item's arm at its join (merging: item's Branch) *)

(* the spec layer's bus (verif/spec/frame_kit.ml): a slot's rx from its
   line, its index on the line, and what this side drives (oe, tx) *)
let bus : (string -> int -> S.t -> S.t -> S.t option) ref = ref (fun _ _ _ _ -> None)

let rec slot st fs ~drive (b : S.t) : S.t * st =
  if List.mem fs.lkey !soft_lines && (match fs.line.timing with Pulses _ -> true | _ -> false) then soft_slot st fs ~drive b else
  let reads = (not drive) || fs.arb || fs.mon || fs.readback in
  let oe = if drive then S.bnot fs.lost else S.fls in
  let tx = if drive then b else S.fls in
  let stream = "rx[" ^ fs.lkey ^ "]" in
  let rx, st =
    if reads || not (List.mem fs.lkey !split_lines) then
      let rx, st = input st stream 1 in
      match !bus fs.lkey (SM.find stream st.pos - 1) oe tx with Some v -> (v, st) | None -> (rx, st)
    else (S.fls, st)
  in
  let st = emit st (Slot { line = fs.lkey; oe; tx; rx }) in
  (rx, st)

and soft_slot st fs ~drive b =
  match fs.line.timing with
  | Pulses { zero; one; _ } ->
      let pin = match (fs.line.tx, fs.line.rx) with Some p, _ | None, Some p -> p | None, None -> unsupported "a pulse line without pins" in
      let cyc t = match t with Cycles n -> n | Cycles_of _ -> unsupported "a run-time pulse segment" in
      let seg st (lv, len) = emit st (Seg { sline = fs.lkey; level = lv; len }) in
      if drive then (
        if List.length zero <> List.length one || List.exists2 (fun (a, _) (b, _) -> a <> b) zero one then unsupported "pulse symbols of different shapes";
        (* our reply in a receive: from the other side's start *)
        let st = if fs.initiator then st else emit st (Wait (Printf.sprintf "pinlow%d" pin.pin_id, true)) in
        let st = List.fold_left2 (fun st (lv, t0) (_, t1) -> seg st (lv, S.ite b (S.of_int ~width:16 (cyc t1)) (S.of_int ~width:16 (cyc t0)))) st zero one in
        if fs.arb || fs.mon || fs.readback then
          let key = Names.pin_key pin in
          match SM.find_opt key st.samples with
          | Some v -> (v, st)
          | None ->
              let v = S.var (st.ns ^ Names.sample key st.run) 1 in
              (v, emit { st with samples = SM.add key v st.samples } (Sample (key, v)))
        else (S.fls, st))
      else
        (* a read slot: we start it (a send's by_receiver) with a 1's first segment *)
        let st = if fs.initiator then (match one with (lv, t) :: _ -> seg st (lv, S.of_int ~width:16 (cyc t)) | [] -> st) else st in
        let rx, st = input st ("rx[" ^ fs.lkey ^ "]") 1 in
        (rx, emit st (Slot { line = fs.lkey; oe = S.fls; tx = S.fls; rx }))
  | _ -> unsupported "a soft line that is not a pulse line"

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
type fin =
  | Done
  | Failed of int
  | At_state of frame list (* a machine state's start (the kont, its Steps first) *)
  | At_loop of { item : node; anc : node list; rem : S.t; fs : fs; resume : st -> fs -> S.t -> (st * fout) list; lkont : frame list }
  | Bound of string
  | Unsup of string

type path = { p_pc : S.t list; p_evs : ev list (* in order *); p_vars : S.t IM.t; p_fin : fin; p_pos : int SM.t }

type ctx = { o : oracle; kont : frame list; anc : node list (* the items around, innermost first, the step last *) }

(* a line bit: [b] the coded bit we would drive (if ours); returns the bit read *)
let line_bit c st fs ~drive b (k : st -> fs -> S.t -> (st * fout) list) =
  cut_points c.o c.kont st (fun st ->
      match burn st 1 with
      | None -> [ ({ st with evs = st.evs }, Fcut (-1)) ]
      | Some st ->
          let rx, st = slot st fs ~drive b in
          (* arbitration: a 1 sent and a 0 read is a loss *)
          (* inside a monitored one too, a 0 sent and a 1 read (before a
             loss) is a bit error (the interpreter's [checked]) *)
          let fs =
            if fs.arb && drive then
              let fs = if fs.mon then { fs with mon_err = S.bor fs.mon_err (S.band (S.bnot fs.lost) (S.band (S.bnot b) rx)) } else fs in
              { fs with lost = S.bor fs.lost (S.band b (S.bnot rx)) }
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
  (* send b (coded), read back; a reader codes nothing (decode_bit
     follows the level read) *)
  let cb, fs = if drive then code_bit fs b else (S.fls, fs) in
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
            let cb, fs = if drive then code_bit fs sb else (S.fls, fs) in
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
let const_expr k = { e = Const (String.init 16 (fun i -> if (k lsr (15 - i)) land 1 = 1 then '1' else '0')); width = 16 }

(* a word's 16-bit entries, low first *)
let entry_list (v : S.t) =
  let width = v.width in
  List.init (chunks width) (fun e -> S.zext (S.extract v (min (width - 1) ((16 * e) + 15)) (16 * e)) 16)

(* a loop of [n] passes (the IR's count [node], its value [nv]): a fork
   per pass on whether any are left; constant counts fold. The oracle's
   [loop] may cut it at a pass's start (a loop head: verif/tv). The
   loop's item is the innermost of [c.anc] *)
let counted (c : ctx) st fs (nv : S.t) (pass : st -> fs -> (st -> fs -> (st * fout) list) -> (st * fout) list) k =
  let one = S.of_int ~width:nv.width 1 in
  let item = List.hd c.anc in
  let mode = c.o.loop st item in
  let rec go ?(first = false) rem st fs =
    if mode = `Head && not first then cut st fs rem
    else
      split st (S.eq rem (S.zero rem.width))
        (fun st -> k st fs)
        (fun st -> if mode = `Body && not first then cut st fs rem else body rem st fs)
  and body rem st fs = pass st fs (fun st fs -> go (S.sub rem one) st fs)
  and cut st fs rem =
    (* a Body head is past the zero test: its resume does a pass *)
    let resume st fs rem = if mode = `Body then body rem st fs else go ~first:true rem st fs in
    [ (st, Floop { item; anc = List.tl c.anc; rem; fs; resume }) ]
  in
  go nv st fs

(* ---------------- Merging at joins (the oracle's [merge]) ----------------
   The two arms of a branch item (a per-bit symbol choice, a mux of
   items) that end in states of one shape (the same events but for their
   values, the same inputs read, the same frame state shape) go on as one
   state: values ite(the first arm's own condition, its, the other's), the
   path condition their disjunction. The arms of one fork are disjoint, so
   this is exact (Isa_exec merges at joins the same way). *)
let rec drop_n n l = if n <= 0 then l else match l with [] -> [] | _ :: r -> drop_n (n - 1) r

let split_tail a b =
  let la = List.length a and lb = List.length b in
  let a' = drop_n (la - lb) a and b' = drop_n (lb - la) b in
  let rec go pa pb a b = if a == b then (List.rev pa, List.rev pb, a) else match (a, b) with x :: ra, y :: rb -> go (x :: pa) (y :: pb) ra rb | _ -> (List.rev pa, List.rev pb, a) in
  let pa, pb, tail = go [] [] a' b' in
  let rec take n l = if n <= 0 then [] else match l with [] -> [] | x :: r -> x :: take (n - 1) r in
  (take (la - lb) a @ pa, take (lb - la) b @ pb, tail)

let ev_shape (a : ev) (b : ev) =
  match (a, b) with
  | Slot x, Slot y -> x.line = y.line
  | Seg x, Seg y -> x.sline = y.sline && x.level = y.level
  | Pop (c, l), Pop (c', l') | Push (c, l), Push (c', l') -> c = c' && List.length l = List.length l'
  | Sample (k, v), Sample (k', v') -> k = k' && v == v'
  | Hunt x, Hunt y -> x = y
  | Drive (p, l), Drive (p', l') -> p = p' && l = l'
  | Wait (k, f), Wait (k', f') -> k = k' && f = f'
  | Hold, Hold -> true
  | Avail (c, f), Avail (c', f') -> c = c' && f = f'
  | Fired i, Fired j -> i = j
  | _ -> false

let fs_mergeable (a : fs) (b : fs) =
  a.line == b.line && a.lkey = b.lkey && a.lsb = b.lsb && a.ours = b.ours && a.arb = b.arb && a.mon = b.mon && a.stuff = b.stuff && a.char_cfg = b.char_cfg
  && Option.map fst a.chars = Option.map fst b.chars
  && (a.run_bit = None) = (b.run_bit = None)
  && a.run_len = b.run_len
  && (a.nrzi = None) = (b.nrzi = None)
  && a.readback = b.readback && a.initiator = b.initiator
  && (a.bsh = None) = (b.bsh = None)
  && List.length a.crcs = List.length b.crcs
  && List.for_all2 (fun (x : crc) (y : crc) -> x.c_width = y.c_width && x.c_poly = y.c_poly) a.crcs b.crcs

let st_mergeable (a : st) (b : st) =
  a.ns = b.ns && a.run = b.run
  && SM.equal ( = ) a.pos b.pos
  && SM.equal ( == ) a.samples b.samples
  && IM.equal ( = ) a.widths b.widths
  && IM.equal (fun _ _ -> true) a.vars b.vars
  && (match (a.nrzi_end, b.nrzi_end) with None, None -> true | Some (k, r, _), Some (k', r', _) -> k = k' && r = r' | _ -> false)
  && List.length a.evs = List.length b.evs
  &&
  let ea, eb, _ = split_tail a.evs b.evs in
  List.length ea = List.length eb && List.for_all2 ev_shape ea eb

let merge_states ((a : st), (fa : fs)) ((b : st), (fb : fs)) =
  let ca, cb, common = split_tail a.pc b.pc in
  let ga = S.ands ca and gb = S.ands cb in
  let m x y = if x == y then x else S.ite ga x y in
  let mo x y = match (x, y) with Some x, Some y -> Some (m x y) | x, _ -> x in
  let ea, eb, etail = split_tail a.evs b.evs in
  let mev (x : ev) (y : ev) : ev =
    match (x, y) with
    | Slot p, Slot q -> Slot { p with oe = m p.oe q.oe; tx = m p.tx q.tx; rx = m p.rx q.rx }
    | Seg p, Seg q -> Seg { p with len = m p.len q.len }
    | Pop (c, l), Pop (_, l') -> Pop (c, List.map2 m l l')
    | Push (c, l), Push (_, l') -> Push (c, List.map2 m l l')
    | e, _ -> e
  in
  let st =
    { a with
      vars = IM.merge (fun _ x y -> match (x, y) with Some x, Some y -> Some (m x y) | x, _ -> x) a.vars b.vars;
      evs = List.map2 mev ea eb @ etail;
      pc = (match S.to_bool (S.bor ga gb) with Some true -> common | _ -> S.bor ga gb :: common);
      fuel = min a.fuel b.fuel;
      nrzi_end = (match (a.nrzi_end, b.nrzi_end) with Some (k, r, x), Some (_, _, y) -> Some (k, r, m x y) | x, _ -> x) }
  in
  let fs =
    { fa with
      lost = m fa.lost fb.lost; mon_err = m fa.mon_err fb.mon_err; char_ok = m fa.char_ok fb.char_ok; char_bad_stop = m fa.char_bad_stop fb.char_bad_stop;
      stuff_err = m fa.stuff_err fb.stuff_err; last_rx = m fa.last_rx fb.last_rx; run_sym = m fa.run_sym fb.run_sym; run_bit = mo fa.run_bit fb.run_bit;
      nrzi = mo fa.nrzi fb.nrzi; bsh = mo fa.bsh fb.bsh; chars = (match (fa.chars, fb.chars) with Some (n, p), Some (_, q) -> Some (n, m p q) | x, _ -> x);
      crcs = List.map2 (fun (x : crc) (y : crc) -> { x with c_reg = m x.c_reg y.c_reg }) fa.crcs fb.crcs }
  in
  (st, fs)

(* the joins of a fork's arms, merged where they can be *)
let merge_joins l =
  let rec into x = function
    | [] -> [ x ]
    | y :: ys when st_mergeable (fst y) (fst x) && fs_mergeable (snd y) (snd x) -> merge_states y x :: ys
    | y :: ys -> y :: into x ys
  in
  List.fold_left (fun acc x -> into x acc) [] l

(* the leaves of an expression's regs (None: it reads something else, a pin) *)
let rec expr_regs (x : expr) =
  match x.e with
  | Reg (_, _, id) -> Some [ id ]
  | Const _ -> Some []
  | Is _ | Rises _ | Falls _ | Stable _ | Has_data _ | Has_room _ -> None
  | _ -> List.fold_left (fun acc y -> match (acc, expr_regs y) with Some a, Some b -> Some (a @ b) | _ -> None) (Some []) (Jscompile.Target.sub_exprs x)

(* the bit run the oracle names at the head of [l]: (word, j0, len,
   step, arms, the items after it), checked here: [len] branches on
   Select (v, j, j), j = j0, j0 + step, ... in one 16-bit word of v, the
   same v and arms, v reading only regs no arm mentions (so v is the same
   at every branch, read once) *)
let bit_run_at (o : oracle) (l : node list) =
  match l with
  | (Branch ({ e = Select (v, j0, j0'); _ }, a, b) as n) :: _ when j0 = j0' -> (
      match o.bitrun n with
      | None -> None
      | Some (len, step) ->
          let same x y = try x = y with Invalid_argument _ -> false in
          let arm_regs =
            let out = ref [] in
            let rec ex (x : expr) = (match x.e with Reg (_, _, id) -> out := id :: !out | _ -> ()); List.iter ex (Jscompile.Target.sub_exprs x) in
            List.iter (Jscompile.Target.iter_node (fun m -> List.iter ex (Jscompile.Target.node_exprs m))) (a @ b);
            !out
          in
          let ok_v = match expr_regs v with Some ids -> not (List.exists (fun id -> List.mem id arm_regs) ids) | None -> false in
          let run_ok =
            List.length l >= len && len >= 1 && (step = 1 || step = -1)
            && List.for_all
                 (fun i ->
                   match List.nth l i with
                   | Branch ({ e = Select (v', j, j'); _ }, a', b') -> j = j' && j = j0 + (i * step) && j >= 0 && j < v.width && j / 16 = j0 / 16 && same v v' && same a a' && same b b'
                   | _ -> false)
                 (List.init len Fun.id)
          in
          if ok_v && run_ok then Some (n, v, j0, len, step, a, b, List.filteri (fun i _ -> i >= len) l) else None)
  | _ -> None

let rec items c st fs ~recv (l : node list) (k : st -> fs -> (st * fout) list) : (st * fout) list =
  match l with
  | [] -> k st fs
  | _ :: _ when bit_run_at c.o l <> None ->
      let n, v, j0, len, step, a, b, rest = Option.get (bit_run_at c.o l) in
      bit_run c st fs ~recv n v j0 len step a b (fun st fs -> items c st fs ~recv rest k)
  | n :: rest -> item c st fs ~recv n (fun st fs -> items c st fs ~recv rest k)

(* a bit run as one counted loop (the IR's meaning: branch i tests bit
   j0 + i*step of v, v the same throughout) over v's word, shifted down
   (step 1: bit 0 next) or up (step -1: bit 15 next) by one a pass *)
and bit_run c st fs ~recv n v j0 len step a b k =
  let vv, st = eval st v in
  let w = j0 / 16 and lo = j0 mod 16 and up = step > 0 in
  let word = S.zext (S.extract vv (min (vv.width - 1) ((16 * w) + 15)) (16 * w)) 16 in
  let one = S.of_int ~width:16 1 in
  let sh0 = if up then S.lshr word (S.of_int ~width:16 lo) else S.shl word (S.of_int ~width:16 (15 - lo)) in
  let outer = fs.bsh in
  let c = { c with anc = n :: c.anc } in
  counted c st { fs with bsh = Some sh0 } (S.of_int ~width:16 len)
    (fun st fs k' ->
      let sh = Option.get fs.bsh in
      let next st fs = k' st { fs with bsh = Some (if up then S.lshr sh one else S.shl sh one) } in
      split st (S.bit sh (if up then 0 else 15)) (fun st -> items c st fs ~recv a next) (fun st -> items c st fs ~recv b next))
    (fun st fs -> k st { fs with bsh = outer })

and item c st fs ~recv (n : node) (k : st -> fs -> (st * fout) list) =
  let k_ = k in
  let c = { c with anc = n :: c.anc } in
  (* we drive these items: a send's (not by_receiver), a receive's by_receiver *)
  let drive = fs.ours in
  match n with
  | Field { x; bits; into; order = Some o } when (o = Lsb_first) <> fs.lsb ->
      (* lx (IR v2): the field's own bit order *)
      let lsb = fs.lsb in
      item c st { fs with lsb = o = Lsb_first } ~recv (Field { x; bits; into; order = None }) (fun st fs -> k st { fs with lsb })
  | Field ({ x; bits = Some b; _ } as fld) when const_int b = None ->
      (* a run-time count: a fork per value (n >= the width: all of them) *)
      let n, st = eval st b in
      let at k st = item c st fs ~recv (Field { fld with bits = Some (const_expr k) }) k_ in
      let rec per j st =
        if j >= x.width || (n.width < 62 && j >= (1 lsl n.width) - 1) then at j st
        else split st (S.eq n (S.of_int ~width:n.width j)) (at j) (per (j + 1))
      in
      per 0 st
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
  | Skip n ->
      (* n bit periods, neither side drives: a counted loop *)
      let nv, st = eval st n in
      counted c st fs nv (fun st fs k' -> line_bit c st fs ~drive:false S.fls (fun st fs _ -> k' st fs)) k
  | Stream { ch; words; until = None; count = None; into = None; else_; keep = false } -> (
      let width = ch.chan_width in
      let nv, st = match words with None -> (S.of_int ~width:1 1, st) | Some w -> eval st w in
      let word st fs k' =
        if drive then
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
                send_bits c st fs (wire_bits fs wv width) (fun st fs _ -> k' st fs))
              else
                match else_ with
                | Some e -> [ (st, Felse e) ]
                | None -> send_bits c st fs (wire_bits fs (S.zero width) width) (fun st fs _ -> k' st fs))
            (if else_ = None && not (c.o.underrun ch.chan_id) then [ true ] else c.o.avail st ch.chan_id)
        else
          recv_bits c st fs width (fun st fs got ->
              let v = value_of_bits fs got width in
              k' (emit st (Push (ch.chan_id, entry_list v))) fs)
      in
      counted c st fs nv word k)
  | Stream { keep = true; _ } -> unsupported "stream ~keep"
  | Stream { ch; words = None; until = Some u; count; into = None; else_ = _; keep = false } when not drive ->
      (* a reader until [u]: before each word, [u] either holds (the
         stream ends; a word in progress is dropped: its bits are not
         observed) or a whole word comes. [count]: the words, saturating;
         words beyond what it counts are read but not pushed *)
      let width = ch.chan_width in
      let key = cond_key u in
      let cw = match count with Some d -> d.width | None -> 16 in
      let full = S.ones cw in
      let item = List.hd c.anc in
      let mode = c.o.loop st item in
      let rec word ?(first = false) cnt st fs =
        let stop st =
          let st = match count with Some d -> assign st d cnt | None -> st in
          k st fs
        in
        if mode <> `No && not first then [ (st, Floop { item; anc = List.tl c.anc; rem = cnt; fs; resume = (fun st fs cnt -> word ~first:true cnt st fs) }) ]
        else
        List.concat_map
          (fun fired ->
            let st = emit st (Wait (key, fired)) in
            if fired then stop st
            else
              recv_bits c st fs width (fun st fs got ->
                  let v = value_of_bits fs got width in
                  let room = S.ult cnt full in
                  split st room
                    (fun st -> word (S.add cnt (S.of_int ~width:cw 1)) (emit st (Push (ch.chan_id, entry_list v))) fs)
                    (fun st -> word cnt st fs)))
          (c.o.wait st key)
      in
      word (S.zero cw) st fs
  | Stream { into = Some _; _ } -> unsupported "stream with ~into (a sender in arbitration)"
  | Stream { until = None; count = Some _; _ } -> unsupported "stream ~count without ~until (ended by an ~else_)"
  | Stream _ -> unsupported "stream (this form)"
  | Crc { width; poly; init; xor_out; ok; over } ->
      let cr = { c_width = width; c_poly = poly land ((1 lsl width) - 1); c_reg = S.of_int ~width init } in
      items c st { fs with crcs = cr :: fs.crcs } ~recv over (fun st fs ->
          let cr, rest = match fs.crcs with x :: r -> (x, r) | [] -> assert false in
          let fs = { fs with crcs = rest } in
          let sent = S.xor cr.c_reg (S.of_int ~width xor_out) in
          (* x^(width-1) first, whatever the line's order *)
          let bits = List.init width (fun i -> S.bit sent (width - 1 - i)) in
          (* fs.ours: a sender that lost arbitration inside reads it *)
          if fs.ours then send_bits c st fs bits (fun st fs _ -> k st fs)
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
          if fs.ours then k st fs
          else match else_ with None -> k st fs | Some e -> split st (S.bnot err) (fun st -> k st fs) (fun st -> [ (st, Felse e) ]))
  | Chars { parity; stop; ok; over; else_; data } ->
      let fs0 = fs in
      items c st { fs with char_cfg = Some (parity, stop, data); chars = None; char_ok = S.tru; char_bad_stop = S.fls } ~recv over (fun st fs ->
          let good = fs.char_ok and bad_stop = fs.char_bad_stop in
          let fs = { fs with char_cfg = fs0.char_cfg; chars = fs0.chars; char_ok = fs0.char_ok; char_bad_stop = fs0.char_bad_stop } in
          if fs.ours then k st fs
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
          if not fs'.ours then k st fs' else split st (S.bnot err) (fun st -> k st fs') (fun st -> [ (st, Felse else_) ]))
  | Arbitration { won; over } ->
      let st = assign st won (if drive then S.tru else S.fls) in
      items c st { fs with arb = true; lost = S.fls } ~recv over (fun st fs' ->
          let st = if drive then assign st won (S.bnot fs'.lost) else st in
          (* the rest of the frame is a receive once lost (Proto.arbitration;
             the interpreter's [ours]): its fields, crc, stuffing and
             by_receiver slots as a receiver's *)
          if not drive then k st { fs' with arb = false }
          else split st fs'.lost (fun st -> k st { fs' with arb = false; ours = false; lost = S.fls }) (fun st -> k st { fs' with arb = false; lost = S.fls }))
  | Branch (cnd, a, b) when c.o.merge && not (cut_inside c st (a @ b)) ->
      (* both arms to their join, merged, then on (no loop head inside:
         its resume would end at the join) *)
      let v, st = eval st cnd in
      let join st fs = [ (st, Fjoin fs) ] in
      let outs = split st v (fun st -> items c st fs ~recv a join) (fun st -> items c st fs ~recv b join) in
      let joins = List.filter_map (function st, Fjoin fs -> Some (st, fs) | _ -> None) outs in
      List.filter (function _, Fjoin _ -> false | _ -> true) outs @ List.concat_map (fun (st, fs) -> k st fs) (merge_joins joins)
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

(* does a loop head the oracle cuts sit in [l]? *)
and cut_inside c st l =
  let found = ref false in
  List.iter (Jscompile.Target.iter_node (fun n -> if c.o.loop st n <> `No then found := true)) l;
  !found

let new_fs (line : line) ~recv =
  { line; lkey = !line_alias (Names.line_key line); lsb = line.bit_order = Lsb_first; ours = not recv; arb = false; lost = S.fls; mon = false; mon_err = S.fls; crcs = []; chars = None;
    char_cfg = None; char_ok = S.tru; char_bad_stop = S.fls; stuff = None; run_bit = None; run_len = 0; run_sym = S.zero 8; stuff_err = S.fls;
    nrzi = (if line.coding = Nrzi then Some (S.of_bool (line.idle <> Low)) else None); last_rx = S.fls; readback = false; initiator = not recv; bsh = None }

(* Nrzi's start (proto.mli coding, Grid): a transfer that continues the
   grid of the one before (the same line, nothing timed between) goes on
   from its level; a fresh send from tx's (its idle), a fresh receive
   from the level read just before its first bit (a sample of rx) *)
let nrzi_start st fs ~recv =
  match fs.nrzi with
  | None -> (fs, st)
  | Some idle -> (
      match st.nrzi_end with
      | Some (k, run, lvl) when k = fs.lkey && run = st.run -> ({ fs with nrzi = Some lvl }, st)
      | _ when recv -> (
          match fs.line.rx with
          | Some p ->
              let v, st = sample st (Names.pin_key p) in
              ({ fs with nrzi = Some v }, st)
          | None -> (fs, st))
      | _ -> ({ fs with nrzi = Some idle }, st))

let nrzi_finish st fs = match fs.nrzi with Some lvl -> { st with nrzi_end = Some (fs.lkey, st.run, lvl) } | None -> st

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
      | Fcut i -> cut o st kont i
      | Floop { item; anc; rem; fs; resume } -> [ finish st (At_loop { item; anc; rem; fs; resume; lkont = kont }) ]
      | Fjoin _ -> [ finish st (Unsup "a branch join outside its branch") ])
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
        let c = { o; kont; anc = [ n ] } in
        lx_line line;
        let fs, st = nrzi_start st (new_fs line ~recv) ~recv in
        frame_end o kont (items c st fs ~recv its (fun st fs -> [ (nrzi_finish st fs, Fnormal) ]))
    | Receive (line, Some h, its) ->
        let c = { o; kont; anc = [ n ] } in
        lx_line line;
        let fs, st = nrzi_start st (new_fs line ~recv:true) ~recv:true in
        let st = emit st (Hunt fs.lkey) in
        let body st = items c st fs ~recv:true its (fun st fs -> [ (nrzi_finish st fs, Fnormal) ]) in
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
        let key = match cnd.e with Const "1" -> "true" | _ -> cond_key cnd in
        (* ~elapsed: the cycles from the run the wait starts in to the one
           it ends in (TIME, 16 bits), all 1s past the var's width *)
        let t0 = time_now st in
        let elapsed st =
          match el with
          | None -> st
          | Some d when d.width > 16 ->
              (* TIME is 16 bits here: a longer measure (the ISA counts
                 chunks of a long timer, one wait step here) is not modelled *)
              unsupported "a wait's ~elapsed of %d bits (time is modelled in 16)" d.width
          | Some d ->
              let dt = S.sub (time_now st) t0 in
              let w = d.width in
              let v = if w >= 16 then S.zext dt w else S.ite (S.ult (S.of_int ~width:16 ((1 lsl w) - 1)) dt) (S.ones w) (S.extract dt (w - 1) 0) in
              assign st d v
        in
        timed_point o st kont (fun st ->
            match t with
            | None -> run o (elapsed (emit st (Wait (key, true)))) kont
            | Some _ ->
                List.concat_map
                  (fun fired -> if fired then run o (elapsed (emit st (Wait (key, true)))) kont else run o (elapsed (emit st (Wait (key, false)))) (Steps else_ :: kont))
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
  with
  | Unsupported m -> [ finish st (Unsup m) ]
  | Budget m -> [ finish st (Bound m) ]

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
  { vars; widths = List.fold_left (fun m (id, w) -> IM.add id w m) IM.empty vs; pos = SM.empty; ns; evs = []; pc = []; run = 0; fuel; samples = SM.empty; nrzi_end = None }

let run_from o st kont = try run o st kont with Unsupported m -> [ finish st (Unsup m) ] | Budget m -> [ finish st (Bound m) ]

(* from a loop head (an At_loop's resume, with a frame state and passes
   left), on to the end of its frame and the steps after it *)
let run_loop o st resume fs rem lkont = try frame_end o lkont (resume st fs rem) with Unsupported m -> [ finish st (Unsup m) ] | Budget m -> [ finish st (Bound m) ]
let run_transaction o st (t : transaction) = run_from o st [ Steps t.body ]

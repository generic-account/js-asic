(* The reference interpreter's interface (dsl/interp/interp.mli), over the
   interpreter and the RTL chip (rtl.ml) in lockstep: every call goes to
   both, the interpreter's answer is returned (it is the reference), and the
   RTL's is compared with it.

   Each cycle: the chip's pins as the RTL drives them against the
   interpreter's outputs for the same cycle (enable, and the value where
   enabled), then both step with the same pin levels (the bench's resolved
   nets, from the interpreter's outputs and the outside stimulus). Each
   host call: its RTL result (results, params, vars, FIFO words, levels,
   flags, status, conflicts) against the interpreter's.

   The first mismatch of a chip is printed with its cycle, what differs,
   both sides, and every engine's current word, sequencer and bit-unit
   state in that cycle; the RTL stops there (what follows is consequence).
   COSIM_MAX_CYCLES (environment) bounds the RTL cycles per chip: past it
   the chip is reported matched so far. A summary table is printed at exit. *)
open Protodsl
module R = Protointerp.Interp
module B = Hardcaml.Bits

type out = R.out = { value : bool; enable : bool }

exception Unsupported = R.Unsupported

type status = R.status = Idle | Busy | Done | Failed of int | Stopped

type mismatch = { cycle : int; what : string; interp : string; rtl : string; diag : string }

type t = {
  i : R.t;
  mutable rtl : Rtl.t option;
  prog : string;
  test : string;
  mutable note : string; (* why the RTL is not there *)
  mutable first : mismatch option;
  mutable limit_hit : bool;
  mutable edges : int; (* RTL pin changes seen (enable or value) *)
  mutable checks : int; (* host results compared *)
  mutable last : (bool * bool) array;
  copies : Ir.copy list;
}

(* ---------------- Book-keeping ---------------- *)

let current_test = ref "-"
let chips : t list ref = ref []
let max_cycles = match Sys.getenv_opt "COSIM_MAX_CYCLES" with Some s -> int_of_string s | None -> max_int
let quiet = Sys.getenv_opt "COSIM_QUIET" <> None
let begin_test name = current_test := name

(* COSIM_TRACE=a-b: print each cycle a..b, both sides' driven pins and each
   engine's word and state *)
let trace =
  match Sys.getenv_opt "COSIM_TRACE" with
  | Some s -> ( match String.split_on_char '-' s with [ a; b ] -> Some (int_of_string a, int_of_string b) | _ -> None)
  | None -> None

let show_bits b = Printf.sprintf "0x%x/%d" (B.to_int b) (B.width b)
let show_status = function Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"
let show_out (v, e) = Printf.sprintf "(%d,%d)" (Bool.to_int v) (Bool.to_int e)

let pin_name i = if i < 8 then Printf.sprintf "ui%d" i else if i < 16 then Printf.sprintf "uo%d" (i - 8) else Printf.sprintf "uio%d" (i - 16)

(* Every engine's state in the cycle being looked at. *)
let diag (r : Rtl.t) =
  String.concat "\n"
    (List.map
       (fun (it : Rtl.inst) ->
         let k = it.engine in
         let g n = Rtl.debug r k n in
         let w = B.to_int64 (Rtl.debug_bits r k "word") in
         let shown = try Js_asic.Isa.show (Js_asic.Isa.decode it.p w) with _ -> "?" in
         Printf.sprintf
           "    e%d %s: pc %d word %016Lx [%s]\n\
           \      core: running %d live %d act %d k %d s2 %d cut %d event %d ec %d popst %d hs_wait %d pd %x drive %x/%x set %d push %d finish %d\n\
           \      bit:  room %d released %d active %d e %d rf_we %d rf_w r%d=%x q_n %d em %d cnt %d d_v %d xopen %d own %x drv_tx %d ck_run %d r_now %d cls %d lost %d%s"
           k it.name (g "pc") w shown (g "running") (g "live") (g "act") (g "k") (g "s2") (g "cut") (g "event") (g "ec") (g "popst")
           (g "hs_wait") (g "pd") (g "drive_value") (g "drive_enable") (g "set_no") (g "push") (g "finish") (g "room") (g "released")
           (g "active") (g "e") (g "rf_we") (g "rf_waddr") (g "rf_wdata") (g "bu_q_n") (g "bu_em") (g "bu_cnt") (g "bu_d_v") (g "bu_xopen")
           (g "bu_own") (g "bu_drv_tx") (g "bu_ck_run") (g "bu_r_now") (g "bu_cls") (g "bu_lost")
           (String.concat "" (List.mapi (fun c _ -> Printf.sprintf " ch%d %d" c (g (Printf.sprintf "chan%d" c))) it.c.env.chans)
           ^ String.concat ""
               (List.map
                  (fun n ->
                    let v = g n and fb = Js_asic.Isa.flag_bits it.p in
                    if (v lsr (fb + 1)) land 1 = 1 then Printf.sprintf " %s f%d:=%d" n (v land ((1 lsl fb) - 1)) ((v lsr fb) land 1) else "")
                  [ "fl0"; "fl1" ])
           ^
           let c = g "bu_crc" in
           (if c land 16 = 16 then Printf.sprintf " crc%s%d" (if c land 8 = 8 then ">" else "<-") ((c lsr 2) land 1) else "")
           ^ (if c land 2 = 2 then Printf.sprintf " ck_bad(exp %d)" (c land 1) else "")
           ^ String.concat ""
               (List.filteri (fun i _ -> (c lsr (5 + i)) land 1 = 1) [ " rd_valid"; " wend"; " s_push"; " s_over" ])
           ^ if (c lsr 6) land 1 = 1 then Printf.sprintf " room=%x dest=%d" ((c lsr 9) land 255) ((c lsr 17) land 15) else ""))
       r.insts)

(* COSIM_GO_ON (debugging): the RTL runs on after the first mismatch, so a
   trace shows both sides past it *)
let go_on = Sys.getenv_opt "COSIM_GO_ON" <> None

let report t m =
  t.first <- Some m;
  if not go_on then t.rtl <- None;
  if not quiet then
    Printf.printf "  COSIM MISMATCH %s [%s] cycle %d: %s: interp %s, rtl %s\n%s\n%!" t.test t.prog m.cycle m.what m.interp m.rtl m.diag

let mismatch t ~what ~interp ~rtl ?(diag = "") () =
  match t.first with None -> report t { cycle = R.cycle t.i; what; interp; rtl; diag } | Some _ -> ()

(* Run [f] on the RTL if it is there; an exception there is a mismatch. *)
let on_rtl t what f =
  match t.rtl with
  | None -> ()
  | Some r -> (
      t.checks <- t.checks + 1;
      try f r with
      | Invalid_argument m | Failure m -> mismatch t ~what ~interp:"-" ~rtl:("raised: " ^ m) ()
      | Rtl.Not_compiled m -> mismatch t ~what ~interp:"-" ~rtl:("not compiled: " ^ m) ())

(* ---------------- The interface ---------------- *)

let pins = R.pins
let index = R.index
let resolve = R.resolve

let create (prog : Ir.program) =
  let i = R.create prog in
  let t = { i; rtl = None; prog = prog.prog_name; test = !current_test; note = ""; first = None; limit_hit = false; edges = 0; checks = 0; last = Array.make 24 (false, false); copies = prog.copies } in
  (try t.rtl <- Some (Rtl.create prog) with
  | Rtl.Not_compiled m -> t.note <- "not compiled: " ^ m
  | e -> t.note <- "RTL not built: " ^ Printexc.to_string e);
  if t.note <> "" && not quiet then Printf.printf "  COSIM %s [%s]: %s\n%!" t.test t.prog t.note;
  chips := t :: !chips;
  t

let cycle t = R.cycle t.i
let outputs t = R.outputs t.i

(* A copy of a seen level shows the pin 3 cycles late: in cycles 0..2 it
   shows the time before cycle 0, which the two sides model differently
   (the interpreter: high, then cycle 0's level; the chip: its reset). Not
   compared there. *)
let prehistory t p =
  R.cycle t.i < 3 && List.exists (fun (c : Ir.copy) -> R.index c.pin = p) t.copies

let step t (levels : bool array) =
  (match t.rtl with
  | None -> (
      (* the interpreter alone, once the RTL has stopped *)
      match trace with
      | Some (a, b) when R.cycle t.i >= a && R.cycle t.i <= b ->
          let want = R.outputs t.i in
          let sh o = String.concat "" (List.init 16 (fun q -> let w : out = o.(q + 8) in if not w.enable then "z" else if w.value then "1" else "0")) in
          Printf.printf "  T %d interp %s rtl -\n" (R.cycle t.i) (sh want)
      | _ -> ())
  | Some r ->
      if r.now >= max_cycles then (
        t.limit_hit <- true;
        t.rtl <- None)
      else
        let want = R.outputs t.i in
        Rtl.step r levels ~look:(fun got ->
            let bad = ref None in
            Array.iteri (fun p o -> if o <> t.last.(p) then t.edges <- t.edges + 1) got;
            t.last <- got;
            Array.iteri
              (fun p (v, e) ->
                let w = want.(p) in
                if !bad = None && (not (prehistory t p)) && (e <> w.enable || (e && v <> w.value)) then bad := Some p)
              got;
            (match trace with
            | Some (a, b) when R.cycle t.i >= a && R.cycle t.i <= b ->
                let sh o = String.concat "" (List.init 16 (fun q -> let v, e = o.(q + 8) in if not e then "z" else if v then "1" else "0")) in
                let il =
                  String.concat ""
                    (List.concat_map
                       (fun (it : Rtl.inst) -> List.map (fun (ch : Ir.channel) -> Printf.sprintf " %s=%d" ch.chan_name (R.level t.i it.name ch.chan_name)) it.c.env.chans)
                       r.insts)
                in
                Printf.printf "  T %d interp %s rtl %s\n%s\n      interp chans:%s\n" (R.cycle t.i) (sh (Array.map (fun (w : out) -> (w.value, w.enable)) want)) (sh got) (diag r) il
            | _ -> ());
            (* the FIFOs: whole words held *)
            if !bad = None then
              List.iter
                (fun (it : Rtl.inst) ->
                  List.iteri
                    (fun c (ch : Ir.channel) ->
                      if t.first = None then
                        let rl = Rtl.debug r it.engine (Printf.sprintf "chan%d" c) in
                        let l = R.level t.i it.name ch.chan_name in
                        if l <> rl then
                          mismatch t ~what:(Printf.sprintf "FIFO %s.%s words" it.name ch.chan_name) ~interp:(string_of_int l) ~rtl:(string_of_int rl) ~diag:(diag r) ())
                    it.c.env.chans)
                r.insts;
            match !bad with
            | None -> ()
            | Some p ->
                let w = want.(p) in
                mismatch t ~what:("pin " ^ pin_name p) ~interp:(show_out (w.value, w.enable)) ~rtl:(show_out got.(p)) ~diag:(diag r) ()));
  R.step t.i levels

let rtl_status (s : Rtl.status) =
  if s.busy then Busy else if s.stopped then Stopped else if s.failed then Failed s.err else if s.done_ then Done else Idle

let start t inst name =
  R.start t.i inst name;
  on_rtl t "start" (fun r -> Rtl.start r inst name)

let stop t inst =
  R.stop t.i inst;
  on_rtl t "stop" (fun r -> Rtl.stop r inst)

let status t inst =
  let s = R.status t.i inst in
  on_rtl t ("status " ^ inst) (fun r ->
      let rs = rtl_status (Rtl.status r inst) in
      if rs <> s then mismatch t ~what:("status " ^ inst) ~interp:(show_status s) ~rtl:(show_status rs) ~diag:"" ());
  s

let write t inst name v =
  R.write t.i inst name v;
  on_rtl t ("write " ^ name) (fun r -> Rtl.write r inst name v)

let read t inst name =
  let v = R.read t.i inst name in
  on_rtl t ("read " ^ name) (fun r ->
      let rv = Rtl.read r inst name in
      if B.to_int rv <> B.to_int v || B.width rv <> B.width v then
        mismatch t ~what:(Printf.sprintf "read %s.%s" inst name) ~interp:(show_bits v) ~rtl:(show_bits rv) ());
  v

let check_level t inst name =
  on_rtl t ("level " ^ name) (fun r ->
      let l = R.level t.i inst name and rl = Rtl.level r inst name in
      if l <> rl then mismatch t ~what:(Printf.sprintf "level %s.%s" inst name) ~interp:(string_of_int l) ~rtl:(string_of_int rl) ())

let push t inst name v =
  let ok = R.push t.i inst name v in
  if ok then on_rtl t ("push " ^ name) (fun r -> Rtl.push r inst name v);
  check_level t inst name;
  ok

let pop t inst name =
  let before = R.level t.i inst name in
  let v = R.pop t.i inst name in
  (match v with
  | Some x ->
      on_rtl t ("pop " ^ name) (fun r ->
          let rl = Rtl.level r inst name in
          if rl <> before then mismatch t ~what:(Printf.sprintf "level %s.%s (pop)" inst name) ~interp:(string_of_int before) ~rtl:(string_of_int rl) ()
          else
            let rv = Rtl.pop r inst name (B.width x) in
            if B.to_int rv <> B.to_int x then mismatch t ~what:(Printf.sprintf "pop %s.%s" inst name) ~interp:(show_bits x) ~rtl:(show_bits rv) ())
  | None -> check_level t inst name);
  v

let level t inst name =
  let l = R.level t.i inst name in
  check_level t inst name;
  l

let fifo_flags t inst name =
  let f = R.fifo_flags t.i inst name in
  on_rtl t ("fifo_flags " ^ name) (fun r ->
      let g = Rtl.fifo_flags r inst name in
      let sh (o, u) = Printf.sprintf "ovf %b unf %b" o u in
      if f <> g then mismatch t ~what:(Printf.sprintf "fifo_flags %s.%s" inst name) ~interp:(sh f) ~rtl:(sh g) ());
  f

let clear_fifo_flags t inst name =
  R.clear_fifo_flags t.i inst name;
  on_rtl t "clear_fifo_flags" (fun r -> Rtl.clear_fifo_flags r inst name)

let conflict t x =
  let c = R.conflict t.i x in
  on_rtl t "conflict" (fun r ->
      let rc = Rtl.conflict r x in
      if rc <> c then mismatch t ~what:("conflict " ^ pin_name (R.index x)) ~interp:(string_of_bool c) ~rtl:(string_of_bool rc) ());
  c

let clear_conflict t x =
  R.clear_conflict t.i x;
  on_rtl t "clear_conflict" (fun r -> Rtl.clear_conflict r x)

(* ---------------- Summary ---------------- *)

let result t =
  match t.first, t.note with
  | Some m, _ -> Printf.sprintf "MISMATCH at cycle %d: %s: interp %s, rtl %s" m.cycle m.what m.interp m.rtl
  | None, "" -> if t.limit_hit then Printf.sprintf "matches (RTL to cycle %d, the limit)" max_cycles else Printf.sprintf "matches (%d cycles, %d RTL pin changes, %d host calls)" (R.cycle t.i) t.edges t.checks
  | None, n -> n

let () =
  at_exit (fun () ->
      Printf.printf "\n=== co-simulation: %d chips\n" (List.length !chips);
      List.iter (fun t -> Printf.printf "%-22s %-18s %s\n" t.test t.prog (result t)) (List.rev !chips))

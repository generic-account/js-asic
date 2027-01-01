(* One chip of an e2e bench (W10a: core-native): a core board
   (Jscore.Board), its image (compile/core: Core_barrel.compile_board,
   Barrel_image.build) on the barrel chip's RTL (rtl.ml), against the
   closed-loop reference, the core interpreter (Core_interp.create_board).

   The bench gives the chip, once a cycle, the levels at its pins ([step])
   and, between cycles, the host calls ([start], [write], [push], [pop],
   ...): the RTL's host queues them (its SPI frames), the reference takes
   each at the cycle the RTL's host completed it (the chip took it:
   Rtl.on_host), so the RTL's SPI latency is not a timing difference. The
   chip's own start latency is checked: the first change on a started
   instance's pins after a later start is within [-edge, bound] of the
   reference's (Trace.compare, [late]), bound = the ready-cycle model's
   (Barrel_image.ready_cycles) from the entry at the worst slot phase,
   plus [latch_slack]. A start or param write the reference refuses
   (busy) waits there until idle (as the RTL host waits); a pop the RTL
   made is the reference's next value within [pop_slack] cycles.

   Closed nets ([closed], [peer], [twin]): a model of the other side of a
   clock the chip drives (e2e/peers.ml) or another chip's program (a
   twin) answers the edges it sees, a copy in each of two worlds, the
   RTL's and the reference's, each resolving the closed nets from its
   side's drive.

   At [result]: the RTL's host finishes its queue, each instance's final
   status is taken on both sides, both run [tail] cycles more, and the
   traces are compared by the board's rules (E2e_rules.board_rules) up to
   the last cycle less [tail]. [opened]: the bench's own (open-loop) host
   values, where it has them: a difference from the closed-loop
   reference's is noted ("open-loop ref differs"). *)
module C = Jscore.Core_interp
module Trace = Jstrace.Trace
module B = Hardcaml.Bits
module Board = Jscore.Board
module CB = Jscore_compile.Core_barrel
module Reg = Jscore_boards.Registry

type out = C.out = { value : bool; enable : bool }

(* ---- images, by board ---- *)

type image = { img : Js_asic.Bhost.image; takes : (string * int) list (* instance -> Window.take lag *); aborts : (string * int) list (* instance -> Window.abort lag *); unchecked : string list }

let images : (string, (image, string) result) Hashtbl.t = Hashtbl.create 16

let board_key (b : Board.t) = b.b_name ^ ":" ^ String.concat "," (List.map (fun (i : Board.inst) -> i.name ^ "=" ^ i.key) b.insts)

let image (b : Board.t) =
  let key = board_key b in
  match Hashtbl.find_opt images key with
  | Some r -> r
  | None ->
      let r =
        try
          let l, bank, rows = CB.compile_board ~min_period:Reg.min_period b in
          let takes = ref [] and aborts = ref [] and unchecked = ref [] in
          List.iter2
            (fun (i : Board.inst) (_, (c : CB.compiled)) ->
              (match (c.inst.error, c.take) with None, Some l -> takes := (i.name, l) :: !takes | _ -> ());
              (match (c.inst.error, c.abort) with None, Some l -> aborts := (i.name, l) :: !aborts | _ -> ());
              Option.iter (fun w -> unchecked := (i.name ^ " (" ^ CB.unchecked_class w ^ ")") :: !unchecked) c.inst.unchecked;
              Printf.printf "  core %s (%s): words %d slots %s%s%s\n" i.name i.key c.inst.a_words
                (match c.slots with Some k -> string_of_int k | None -> ">8")
                (match c.inst.error with Some m -> " ERROR " ^ m | None -> "")
                (if c.why = "" then "" else " (check: " ^ c.why ^ ")"))
            b.insts l;
          if bank <> [] then Printf.printf "  core bank (%s): %d rows of %d\n" b.b_name rows (List.length bank);
          flush stdout;
          let built = Jscompile.Barrel_image.build ~bank ~board:b.b_name (List.map (fun (m, (c : CB.compiled)) -> (m, c.inst)) l) ~copies:[] in
          (match Sys.getenv_opt "E2E_IMAGES" with
          | Some dir ->
              Out_channel.with_open_text (Filename.concat dir (b.b_name ^ ".img")) (fun oc -> output_string oc (Js_asic.Bhost.to_string built.image));
              Out_channel.with_open_text (Filename.concat dir (b.b_name ^ ".dis")) (fun oc ->
                  Array.iteri (fun k w -> Printf.fprintf oc "%4d %08x %s\n" k w (try Js_asic.Bisa.show (Js_asic.Bisa.decode_a w) with _ -> "?")) built.image.prog)
          | None -> ());
          if built.image.gaps <> [] then Printf.printf "  image gaps (%s): %s\n" b.b_name (String.concat "; " built.image.gaps);
          if built.problems = [] then Ok { img = built.image; takes = !takes; aborts = !aborts; unchecked = List.rev !unchecked } else Error ("image: " ^ String.concat "; " built.problems)
        with e -> Error ("compile: " ^ Printexc.to_string e)
      in
      Hashtbl.replace images key r;
      r

(* ---- tests' rules ---- *)

(* r4-lowerfix: the timing switches' tests (named flag_...) compare pins
   strictly: every change within [strict_k] cycles of the reference's, its
   absolute cycle and each interval, inside frames or not; 4 by default *)
let strict_ks = [ ("flag_holds", 10); ("flag_drive_release", 20); ("flag_hoist", 10); ("flag_rest_after_send", 20); ("mdio_absent", 2) ]
let strict test = (String.length test > 5 && String.sub test 0 5 = "flag_") || List.mem_assoc test strict_ks
let strict_k test = Option.value (List.assoc_opt test strict_ks) ~default:4

let max_cycles test = match Sys.getenv_opt "E2E_MAX_CYCLES" with Some s -> int_of_string s | None -> Caps.cap test

(* ---- worlds (closed nets) ---- *)

type world = {
  wnets : (string * int list) array; (* a closed net: the chip's pins on it *)
  wlast : bool array;
  mutable wouts : out array;
  mutable wnow : int;
  mutable ticks : (unit -> unit) list; (* the models (reversed) *)
  mutable drives : (int * bool option ref) list;
  mutable twins : (C.t * (int * int list) list * (int list * (unit -> bool)) list) list;
}

let world_create nets =
  let wnets = Array.of_list nets in
  { wnets; wlast = Array.make (Array.length wnets) true; wouts = Array.make C.pins { value = false; enable = false }; wnow = 0; ticks = []; drives = []; twins = [] }

let world_net w name =
  let rec go i = if i >= Array.length w.wnets then None else if fst w.wnets.(i) = name then Some i else go (i + 1) in
  go 0

let world_step w (outs : out array) levels =
  w.wouts <- outs;
  List.iter (fun f -> f ()) (List.rev w.ticks);
  let touts = List.map (fun (r, _, _) -> C.outputs r) w.twins in
  let lv = Array.copy levels in
  Array.iteri
    (fun i (_, pins) ->
      let ds =
        List.map (fun p -> outs.(p)) pins
        @ List.concat (List.map2 (fun (_, tp, _) (o : out array) -> List.map (fun p -> o.(p)) (Option.value ~default:[] (List.assoc_opt i tp))) w.twins touts)
        @ List.filter_map (fun (j, r) -> if j = i then Option.map (fun v -> { value = v; enable = true }) !r else None) w.drives
      in
      let v = C.resolve ds in
      w.wlast.(i) <- v;
      List.iter (fun p -> lv.(p) <- v) pins)
    w.wnets;
  List.iter2
    (fun (r, tp, others) (o : out array) ->
      let wires = Array.map (fun x -> C.resolve [ x ]) o in
      List.iter (fun (i, ps) -> List.iter (fun p -> wires.(p) <- w.wlast.(i)) ps) tp;
      List.iter (fun (ps, f) -> let v = f () in List.iter (fun p -> wires.(p) <- v) ps) others;
      ignore (C.step r wires))
    w.twins touts;
  w.wnow <- w.wnow + 1;
  lv

(* ---- the chip ---- *)

type t = {
  test : string;
  board : Board.t;
  mutable rtl : Rtl.t option;
  mutable note : string; (* why there is no RTL *)
  mutable stopped : string list;
  mutable limit_hit : bool;
  mutable steps : int; (* the bench's cycles *)
  c : C.t; (* the closed-loop reference *)
  ctrace : Trace.t;
  crec : Trace.pins;
  cwait : (string * (unit -> unit)) Queue.t; (* calls waiting for an instance to be idle *)
  cpops : (string * string * int) Queue.t; (* pops the RTL made: instance, channel, the last cycle *)
  mutable cnote : string; (* a call the reference refused *)
  mutable worlds : (world * world) option;
  mutable mirrors : C.t list; (* this chip's twins in other chips' worlds *)
  widths : (string * string, int) Hashtbl.t; (* a param's width, from the bench's calls *)
  mutable opened : Trace.t option; (* the bench's own host values *)
  unchecked : string list;
}

let chips : t list ref = ref []

let latch_slack = 4

let hex b =
  if B.width b <= 62 then Printf.sprintf "%x" (B.to_int b)
  else
    let n = (B.width b + 3) / 4 in
    let s = String.concat "" (List.init n (fun k -> let lo = 4 * (n - 1 - k) in Printf.sprintf "%x" (B.to_int (B.select b (min (B.width b - 1) (lo + 3)) lo)))) in
    let rec strip s = if String.length s > 1 && s.[0] = '0' then strip (String.sub s 1 (String.length s - 1)) else s in
    strip s

let show_status = function C.Idle -> "idle" | Busy -> "busy" | Done -> "done" | Failed k -> Printf.sprintf "failed %d" k | Stopped -> "stopped"

let tolerances t =
  let take (i : string) = if Sys.getenv_opt "CORE_TAKE" <> Some "late" then 0 else Option.value ~default:(snd (Jscore.Core.Window.take ~now:0 ())) (C.take_lag t.c i) in
  (* an aborted pin's edge: the image's Window.abort lag (Core.Window.abort) *)
  let aborts = match image t.board with Ok i -> i.aborts | Error _ -> [] in
  let abort (i : string) = Option.value ~default:Jscore.Core.Window.abort_slack (List.assoc_opt i aborts) in
  let tol = E2e_rules.board_tolerances ~take ~abort ~bits:(C.bits t.c) ~min_period:Reg.min_period t.board in
  if strict t.test then (let k = strict_k t.test in fun _ -> { Trace.edge = k; gap = max_int; start = max k 4 }) else tol

let rules t = let tol = tolerances t in if strict t.test then fun p -> Trace.Edges (tol p) else E2e_rules.board_rules ~tol t.board

(* a pop's slack on the RTL: the largest start tolerance (>= 64) *)
let pop_slack t = let tol = tolerances t in List.fold_left (fun acc p -> max acc (tol p).Trace.start) 64 (List.init C.pins Fun.id)

let late t (img : Js_asic.Bhost.image) =
  let ops = lazy (Array.map (fun w -> try Js_asic.Bisa.decode_a w with _ -> Js_asic.Bisa.Nop) img.prog) in
  fun inst tr ->
    match (List.find_opt (fun (i : Board.inst) -> i.name = inst) t.board.insts, Js_asic.Bhost.thread img inst) with
    | Some i, Some th -> (
        match List.assoc_opt tr th.entries with
        | Some pc -> Some { Trace.l_pins = List.map snd i.at; bound = Jscompile.Barrel_image.ready_cycles ~first:7 (Lazy.force ops) pc th.t_slots + latch_slack }
        | None -> None)
    | _ -> None

let crecord t now op inst name value = Trace.add t.ctrace (Host { t = now; op; inst; name; value })
let cwhen_idle t inst f = if Queue.is_empty t.cwait && C.status t.c inst <> Busy then f () else Queue.add (inst, f) t.cwait
let crefuse t what e = if t.cnote = "" then t.cnote <- Printf.sprintf "the closed-loop reference refused %s: %s" what (Printexc.to_string e)

let cbits t inst name v =
  let w = Option.value ~default:62 (Hashtbl.find_opt t.widths (inst, name)) in
  if w <= 62 then B.of_int ~width:w (int_of_string ("0x" ^ v))
  else B.uresize (B.concat_msb (List.init (String.length v) (fun k -> B.of_int ~width:4 (int_of_string ("0x" ^ String.make 1 v.[k]))))) w

let cpops_run t now =
  let rec go () =
    match Queue.peek_opt t.cpops with
    | None -> ()
    | Some (inst, name, last) -> (
        match C.pop t.c inst name with
        | Some x -> ignore (Queue.take t.cpops); crecord t now "pop" inst name (hex x); go ()
        | None -> if now >= last then (ignore (Queue.take t.cpops); go ()))
  in
  go ()

let elt name = try Scanf.sscanf name "%[^[][%d]%!" (fun a i -> Some (a, i)) with _ -> None

let on_host t r op inst name v =
  let now = Rtl.now r in
  match (op, v) with
  | "start", _ -> cwhen_idle t inst (fun () -> (try C.start t.c inst name with e -> crefuse t "a start" e); crecord t (Rtl.now r) "start" inst name "-")
  | "stop", _ -> C.stop t.c inst; crecord t now "stop" inst "-" "-"
  | "write", Some v ->
      let w () = match elt name with Some (a, i) -> C.write_elt t.c inst a i (cbits t inst name v) | None -> C.write t.c inst name (cbits t inst name v) in
      cwhen_idle t inst (fun () -> (try w () with e -> crefuse t "a write" e); crecord t (Rtl.now r) "write" inst name v)
  | "push", Some v -> if C.push t.c inst name (B.of_int ~width:16 (int_of_string ("0x" ^ v))) then crecord t now "push" inst name v else crefuse t "a push" (Failure "full")
  | "read", _ -> crecord t now "read" inst name (hex (match elt name with Some (a, i) -> C.read_elt t.c inst a i | None -> C.read t.c inst name))
  | "pop", Some _ -> Queue.add (inst, name, now + pop_slack t) t.cpops; cpops_run t now
  | "pop", None -> Queue.add (inst, name, now) t.cpops; cpops_run t now
  | "status", _ -> crecord t now "status" inst "-" (show_status (C.status t.c inst))
  | _ -> ()

let on_cycle t n levels =
  if C.cycle t.c <> n then failwith (Printf.sprintf "e2e: the closed-loop reference at %d, the RTL at %d" (C.cycle t.c) n);
  let rec idle () =
    match Queue.peek_opt t.cwait with
    | Some (inst, f) when C.status t.c inst <> Busy -> ignore (Queue.take t.cwait); f (); idle ()
    | _ -> ()
  in
  idle ();
  cpops_run t n;
  let outs = C.outputs t.c in
  Trace.sample t.crec n (Array.map (fun (o : out) -> (o.enable && o.value, o.enable)) outs);
  let levels = match t.worlds with Some (_, w) -> world_step w outs levels | None -> levels in
  ignore (C.step t.c levels)

let create ~test (b : Board.t) =
  let im = image b in
  let take_lag n = match im with Ok i -> List.assoc_opt n i.takes | Error _ -> None in
  let ctrace = Trace.create () in
  let t =
    { test; board = b; rtl = None; note = ""; stopped = []; limit_hit = false; steps = 0; c = C.create_board ~take_lag b; ctrace; crec = Trace.pins ctrace;
      cwait = Queue.create (); cpops = Queue.create (); cnote = ""; worlds = None; mirrors = []; widths = Hashtbl.create 8; opened = None;
      unchecked = (match im with Ok i -> i.unchecked | Error _ -> []) }
  in
  (match im with
  | Ok i -> (
      try
        let r = Rtl.create i.img in
        r.on_cycle <- on_cycle t;
        r.first_item_zero <- true;
        r.on_host <- on_host t r;
        t.rtl <- Some r
      with e -> t.note <- "RTL not built: " ^ Printexc.to_string e)
  | Error m -> t.note <- m);
  chips := t :: !chips;
  t

(* [nets] (each a name and the chip's pins on it) closed in the chip's worlds *)
let closed t ~nets =
  if t.worlds = None then (
    let wr = world_create nets and wc = world_create nets in
    t.worlds <- Some (wr, wc);
    match t.rtl with
    | Some r -> r.inputs <- (fun lv -> world_step wr (Array.map (fun (value, enable) -> { value; enable }) (Rtl.drive r)) lv)
    | None -> ())

(* a model in each world: [make] its tick there *)
let peer t (make : E2e_peers.Peers.world -> unit -> unit) =
  match t.worlds with
  | None -> invalid_arg "Chip.peer: no closed nets (Chip.closed)"
  | Some (wr, wc) ->
      List.iter
        (fun w ->
          let lvl name = match world_net w name with Some i -> w.wlast.(i) | None -> true in
          let pin name =
            match world_net w name with
            | Some i -> let r = ref None in w.drives <- (i, r) :: w.drives; r
            | None -> invalid_arg ("Chip.peer: " ^ name ^ " is not a closed net")
          in
          w.ticks <- make { E2e_peers.Peers.lvl; pin; outs = (fun () -> w.wouts); time = (fun () -> w.wnow) } :: w.ticks)
        [ wr; wc ]

(* [other]'s board in each of [t]'s worlds; [other]'s host calls are made
   there too (mirror) *)
let twin t (other : Board.t) ~nets ~others =
  match t.worlds with
  | None -> invalid_arg "Chip.twin: no closed nets (Chip.closed)"
  | Some (wr, wc) ->
      List.map
        (fun w ->
          let r = C.create_board other in
          let tp = List.filter_map (fun (n, ps) -> Option.map (fun i -> (i, ps)) (world_net w n)) nets in
          w.twins <- w.twins @ [ (r, tp, others) ];
          r)
        [ wr; wc ]

let on_rtl t f =
  match t.rtl with
  | None -> ()
  | Some r -> ( try f r with e -> t.note <- "RTL host: " ^ Printexc.to_string e; t.rtl <- None)

let step t (levels : bool array) =
  if not t.limit_hit then
    on_rtl t (fun r ->
        if not (Rtl.started r) then (
          r.levels <- Array.copy levels;
          Rtl.flush_pushes r;
          Rtl.go r);
        if Rtl.now r >= max_cycles t.test then t.limit_hit <- true
        else (
          r.levels <- Array.copy levels;
          ignore (Rtl.cycle r)));
  t.steps <- t.steps + 1

(* the host calls (what the RTL's host is given); a value wider than 62
   bits goes as its 16-bit words (Core.Host) *)
let words16 v = List.init ((B.width v + 15) / 16) (fun k -> B.to_int (B.select v (min (B.width v - 1) ((16 * k) + 15)) (16 * k)))

let start t inst tr = on_rtl t (fun r -> Rtl.start r inst tr)
let stop t inst = t.stopped <- inst :: t.stopped; on_rtl t (fun r -> Rtl.stop r inst)

let write t inst name v =
  Hashtbl.replace t.widths (inst, name) (B.width v);
  on_rtl t (fun r -> if B.width v > 62 then Rtl.write_words r inst name ~shown:(hex v) (words16 v) else Rtl.write r inst name (B.to_int v))

let read t inst name ~wait = on_rtl t (fun r -> if wait then Rtl.wait_done r inst; Rtl.read r inst name)
let push t inst name w = on_rtl t (fun r -> Rtl.push r inst name w)
let flow t inst name w = on_rtl t (fun r -> Rtl.push_flow r inst name w)
let pop t inst name = let until = t.steps + pop_slack t in on_rtl t (fun r -> Rtl.pop r ~until inst name)

(* ---- the verdict ---- *)

let isa = lazy (try Rtl.isa_probe () with e -> Error ("probe raised " ^ Printexc.to_string e))
let traces_n = ref 0

let result t =
  match t.rtl with
  | None -> ("SKIP", if t.note = "" then "no RTL" else t.note)
  | Some _ when t.steps = 0 -> ("SKIP", "the test never stepped this chip")
  | Some r -> (
      let finish () =
        Rtl.flush_pushes r;
        if not (Rtl.started r) then Rtl.go r;
        ignore (Rtl.run_until_idle ~limit:200_000 r);
        List.iter (fun (i : Board.inst) -> Rtl.status r i.name ~stopped:(List.mem i.name t.stopped) ()) t.board.insts;
        ignore (Rtl.run_until_idle ~limit:200_000 r)
      in
      match finish () with
      | exception e -> ("FAIL", "RTL host: " ^ Printexc.to_string e)
      | () -> (
          let tail = pop_slack t in
          for _ = 1 to tail do
            ignore (Rtl.cycle r)
          done;
          let cut = Rtl.now r - tail in
          let want = t.ctrace and got = r.trace in
          (match Sys.getenv_opt "E2E_TRACES" with
          | Some dir ->
              incr traces_n;
              let f s = Filename.concat dir (Printf.sprintf "%s.%s.%d.%s.trace" t.test t.board.b_name !traces_n s) in
              Out_channel.with_open_text (f "interp") (fun oc -> output_string oc (Trace.to_string want));
              Out_channel.with_open_text (f "rtl") (fun oc -> output_string oc (Trace.to_string got))
          | None -> ());
          let stretch = ref [] in
          let div, lats = Trace.compare_report ~rule:(rules t) ~interval:E2e_rules.interval ~stretch ~late:(late t r.img) ~cut want got in
          let stretch = match List.sort (fun (_, a) (_, b) -> compare b a) !stretch with (p, s) :: _ -> Printf.sprintf "; stretch %s %d" (Trace.pin_name p) s | [] -> "" in
          let per_start = Hashtbl.create 8 in
          List.iter
            (fun (l : Trace.latency) ->
              let k = (l.inst, l.s_at) in
              match Hashtbl.find_opt per_start k with Some (l' : Trace.latency) when l'.ref_lat <= l.ref_lat -> () | _ -> Hashtbl.replace per_start k l)
            lats;
          let per_inst = Hashtbl.create 4 in
          Hashtbl.iter
            (fun _ (l : Trace.latency) ->
              let n, mx, b = Option.value ~default:(0, min_int, l.lbound) (Hashtbl.find_opt per_inst l.inst) in
              Hashtbl.replace per_inst l.inst (n + 1, max mx (l.rtl_lat - l.ref_lat), b))
            per_start;
          let latency = Hashtbl.fold (fun inst (n, mx, b) acc -> Printf.sprintf "%s %d starts excess max %d/%d" inst n mx b :: acc) per_inst [] |> List.sort compare |> String.concat ", " in
          let latency = if latency = "" then "" else "; later-start latency: " ^ latency in
          let hosts (tr : Trace.t) = { Trace.timed = false; rev = List.filter (function Trace.Host _ -> true | _ -> false) tr.rev } in
          let drift = match t.opened with Some o -> Trace.compare (hosts o) (hosts want) | None -> None in
          let capped = match drift with Some d when t.limit_hit -> Printf.sprintf "the RTL cut at %d (E2E_MAX_CYCLES, e2e/caps.ml) before the bench's results: open-loop ref %s" (max_cycles t.test) (Trace.show_div d) | _ -> "" in
          let cnote = String.concat "; " (List.filter (( <> ) "") [ t.cnote; capped ]) in
          let drift = match drift with Some d when capped = "" -> "; open-loop ref differs: " ^ Trace.show_div d | _ -> "" in
          let note = if cnote = "" then "" else "; " ^ cnote in
          match div with
          | None when cnote = "" ->
              ( "PASS",
                Printf.sprintf "%d cycles%s, %d pin changes%s%s%s" t.steps (if t.limit_hit then Printf.sprintf " (RTL to %d)" (max_cycles t.test) else "")
                  (List.length (List.filter (function Trace.Pin _ -> true | _ -> false) (Trace.events got))) latency stretch drift )
          | None -> ("FAIL", cnote ^ latency ^ stretch)
          | Some d ->
              let n f = List.length (List.filter f (Trace.events got)) in
              ( "FAIL",
                Printf.sprintf "%s [RTL: %d pin changes, %d host results, %d faults]%s%s%s%s" (Trace.show_div d)
                  (n (function Trace.Pin _ -> true | _ -> false))
                  (n (function Trace.Host _ -> true | _ -> false))
                  (n (function Trace.Fault _ -> true | _ -> false)) note latency stretch drift )))

(* each chip's verdict: printed, and with E2E_OUT=file appended there as
   "e2e <test> <board> <PASS|FAIL|SKIP> <detail>" *)
let report () =
  let out = Option.map (fun f -> open_out_gen [ Open_append; Open_creat ] 0o644 f) (Sys.getenv_opt "E2E_OUT") in
  let isa_line = match Lazy.force isa with Ok m -> "isa ok " ^ m | Error m -> "isa FAIL " ^ m in
  Printf.printf "\n=== e2e (barrel chip RTL vs the core interpreter): %d chips\n%s\n" (List.length !chips) isa_line;
  Option.iter (fun oc -> Printf.fprintf oc "%s\n" isa_line) out;
  List.iter
    (fun t ->
      let v, d = result t in
      let d = String.map (fun c -> if c = '\n' then ' ' else c) d in
      let d = if t.unchecked = [] then d else d ^ "; UNCHECKED schedule (core_time failed at every slot count): " ^ String.concat ", " t.unchecked in
      Printf.printf "%-22s %-18s %s %s\n%!" t.test t.board.b_name v d;
      Option.iter (fun oc -> Printf.fprintf oc "e2e %s %s %s %s\n%!" t.test t.board.b_name v d) out)
    (List.rev !chips);
  (* the two lists (W5g): each UNCHECKED instance once, by board *)
  let all = List.sort_uniq compare (List.concat_map (fun t -> List.map (fun u -> t.board.b_name ^ "/" ^ u) t.unchecked) !chips) in
  let has w s = let n = String.length w in let rec go i = i + n <= String.length s && (String.sub s i n = w || go (i + 1)) in go 0 in
  let refused, gaps = List.partition (has "(refused with witness)") all in
  List.iter
    (fun (h, l) ->
      let line = Printf.sprintf "%s: %d%s" h (List.length l) (if l = [] then "" else " (" ^ String.concat ", " l ^ ")") in
      print_endline line;
      Option.iter (fun oc -> Printf.fprintf oc "e2e-list %s\n" line) out)
    [ ("refused with witness", refused); ("tool gap (UNCHECKED)", gaps) ];
  Option.iter close_out out;
  chips := []

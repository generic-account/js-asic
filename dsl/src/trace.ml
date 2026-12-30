(* The trace format and its comparator. Interface version [version] = 1.
   The owner: this file. Writers: the reference interpreter's runs (e2e/,
   from Interp.outputs and the host calls), the RTL chip (e2e/rtl.ml), and
   the ISA interpreter (compile/barrel_check.ml's runs, through
   compile/barrel_trace.ml: untimed).

   ==== 1. Events ====
   A trace is a list of events in time order, each stamped with the cycle
   it happens in (60 MHz cycles from the chip's cycle 0; the RTL's cycle 0
   is the cycle its first item is written to a port (the port bus in W),
   as the core reference's first Put is at its cycle 0 (Core.Window.start), or,
   when no thread writes one by the board's ready cycle (the board's
   ready cycles after the cycle its slot table takes effect, see
   hw/src/bhost.ml "go", "first" and "ready"), that cycle; the bench
   holds its cycle-0 levels until the ready cycle, so a bench never drives
   a line before the chip's threads are ready (e2e/rtl.ml "go"). Pin
   changes the RTL makes before its cycle 0 are stamped with negative
   cycles):
     Pin  (t, pin, level, oe)   pin p (the IR's index: ui 0..7, uo 8..15,
                                uio 16..23) changes what the chip does to
                                it in cycle t: drives [level] (oe) or
                                releases it (not oe; level then false).
                                Only changes are events; every pin starts
                                released (uo: driven low).
     Host (t, op, inst, name, value)
                                a host call and what it returned or sent:
                                op = start | stop | write | read | push |
                                pop | status (value: hex, or a word), or
                                isa (an ISA-level effect, untimed traces
                                of compile/barrel_trace.ml); t is
                                when the call took effect (interpreter:
                                the cycle before which it was made; RTL:
                                the cycle its last SPI frame completed).
     Fault (t, what)            something that fails the run whatever the
                                pins do: a late port (a tport underrun or
                                overrun flag), a thread FAIL not in the
                                reference, a load error.
   An untimed trace (the ISA interpreter) stamps events with their order;
   the comparator then checks order and values only.

   Text form: one event a line: "p <t> <pin> <0|1> <0|1>", "h <t> <op>
   <inst> <name> <value>", "f <t> <what...>". A file starts with
   "js-asic-trace <version> <timed|untimed>".

   ==== 2. Comparing (reference = the interpreter) ====
   [compare ~tol ref got]: the first divergence, or None.
   - Faults: any Fault in [got] is a divergence.
   - Pins, per pin, by its [rule] (section 3; the harness derives them,
     e2e/rules): the same sequence of states (level/released). An [Edges]
     pin's timing, with [tol] = { edge; gap; start }: the first change within
     [start] cycles of the reference's (a state both sides have at or
     before cycle 0, an idle level set up before it, is the pin's initial
     state: the change after it counts as the first; a change before cycle
     0, one the RTL made before its ready cycle, counts at cycle 0); the
     reference's cycle 0 and the RTL's are both the cycle every thread
     started before it is ready, so [start] is the slack of the port's
     first item only, not of a thread's setup; an interval between two changes
     that the reference has shorter than [gap] (inside a frame: the port
     times these) within [edge] cycles of the reference's; a longer one (a
     gap between frames: run lengths differ by target) may be anything >= 1.
     A change after a later host start (one after cycle 0) of an instance
     whose pins it is ([late]: the start's pins and its latency bound): the
     reference is closed-loop (e2e/interp.ml: its host calls are made at
     the cycles the RTL's host made them, so both sides start in the same
     cycle), and the first change on each such pin after the start is
     within [-edge, bound] of the reference's: the chip's start latency
     past the reference's (reported: [compare_report]'s latencies). [cut]:
     the reference's pins after it are not compared, and the RTL's after
     it only against the reference's left (the RTL's lag at the run's end).
     A [Clock] pin (a clock the chip drives) is timed as an [Edges] pin up
     to its first change (and after a later start), then every interval by
     the caller's [interval] (Core.Window.interval: it may only stretch,
     within the line's bound), the worst stretch reported. A [Data] pin of
     such a clock: its states in order and its state before each of the
     clock's sample edges (the k-th on both sides), not its times.
   - Host: per (op, inst, name), the same sequence of values for push, pop
     (successful ones), write, read of results, start and stop; status
     and level are time-dependent and only the last status of each
     instance is compared.
   The divergence names the pin or host call, the index of the event, and
   both sides. *)

let version = 1

type ev =
  | Pin of { t : int; pin : int; level : bool; oe : bool }
  | Host of { t : int; op : string; inst : string; name : string; value : string }
  | Fault of { t : int; what : string }

type t = { timed : bool; mutable rev : ev list }

let create ?(timed = true) () = { timed; rev = [] }
let add tr e = tr.rev <- e :: tr.rev
let events tr = List.rev tr.rev
let stamp = function Pin { t; _ } | Host { t; _ } | Fault { t; _ } -> t

let pin_name i = if i < 8 then Printf.sprintf "ui%d" i else if i < 16 then Printf.sprintf "uo%d" (i - 8) else Printf.sprintf "uio%d" (i - 16)

(* the state of a pin: 'z' released, '0', '1' *)
let state ~level ~oe = if not oe then 'z' else if level then '1' else '0'

let show = function
  | Pin { t; pin; level; oe } -> Printf.sprintf "p %d %d %d %d" t pin (Bool.to_int level) (Bool.to_int oe)
  | Host { t; op; inst; name; value } -> Printf.sprintf "h %d %s %s %s %s" t op inst name value
  | Fault { t; what } -> Printf.sprintf "f %d %s" t what

let to_string tr =
  String.concat "\n" (Printf.sprintf "js-asic-trace %d %s" version (if tr.timed then "timed" else "untimed") :: List.map show (events tr)) ^ "\n"

let of_string s =
  match String.split_on_char '\n' s |> List.filter (fun l -> String.trim l <> "") with
  | [] -> failwith "Trace.of_string: empty"
  | h :: rest ->
      let timed =
        match String.split_on_char ' ' h with
        | [ "js-asic-trace"; v; m ] when int_of_string v = version -> m = "timed"
        | _ -> failwith "Trace.of_string: not a version-1 trace"
      in
      let ev l =
        match String.split_on_char ' ' l with
        | [ "p"; t; p; v; e ] -> Pin { t = int_of_string t; pin = int_of_string p; level = v = "1"; oe = e = "1" }
        | [ "h"; t; op; inst; name; value ] -> Host { t = int_of_string t; op; inst; name; value }
        | "f" :: t :: w -> Fault { t = int_of_string t; what = String.concat " " w }
        | _ -> failwith ("Trace.of_string: " ^ l)
      in
      { timed; rev = List.rev_map ev rest }

(* ---------------- Recording pins ---------------- *)

(* A recorder of a chip's 24 pins: [sample r t outs] adds an event per
   pin whose state differs from the last. *)
type pins = { tr : t; last : char array; skip : int list }

(* [skip]: pins not recorded (the TT top's host SPI: ui5-7, uo7) *)
let tt_spi = [ 5; 6; 7; 15 ]

let pins ?(skip = tt_spi) tr = { tr; last = Array.init 24 (fun p -> if p >= 8 && p < 16 then '0' else 'z'); skip }

let sample r t (outs : (bool * bool) array) =
  Array.iteri
    (fun p (level, oe) ->
      let s = state ~level ~oe in
      if p < Array.length r.last && s <> r.last.(p) && not (List.mem p r.skip) then (
        r.last.(p) <- s;
        add r.tr (Pin { t; pin = p; level = oe && level; oe })))
    outs

(* ---------------- Pin rules ---------------- *)

(* How a pin is compared (the harness derives them from the program:
   e2e/rules): [Edges tol]: every change timed by the harness's slack
   [tol] (section 2); [Clock]: a clock the chip drives (a Clock_out line):
   its first change as an [Edges] pin's, each interval after by
   [interval] (Core.Window.interval: it may only stretch, by at most
   [stretch]; the comparator has no rule of its own); [Data]: a data pin
   of such a clock: its states in order and its state at each of the
   clock's [sample] edges (the k-th on both sides), not its times. *)
type tol = { edge : int; gap : int; start : int }

type rule = Edges of tol | Clock of { tol : tol; stretch : int option } | Data of { clock : int; sample : [ `Rise | `Fall | `Both ] }

(* Core.Window.interval's signature: the comparator's caller passes it *)
type interval = edge:int -> stretch:int option -> want:int -> got:int -> (int, string) result

let default_tol = { edge = 2; gap = 0; start = 64 }

(* ---------------- Comparing ---------------- *)

type divergence = { where : string; index : int; want : string; got : string; at : int (* the reference's cycle, or -1 *) }

let show_div d = Printf.sprintf "%s #%d (cycle %d): want %s, got %s" d.where d.index d.at d.want d.got

let pin_events evs p = List.filter_map (function Pin x when x.pin = p -> Some (x.t, state ~level:x.level ~oe:x.oe) | _ -> None) evs

(* a later start: the pins it moves and the bound on the chip's start
   latency past the reference's (cycles) *)
type late = { l_pins : int list; bound : int }

(* the first change on a pin after a later start, both sides: cycles from
   the start *)
type latency = { inst : string; tr : string; s_at : int; lpin : int; ref_lat : int; rtl_lat : int; lbound : int }

(* a [Clock] pin's intervals: [interval]; the worst stretch into [worst] *)
let compare_pin ?(starts = []) ?cut ?(lat = ref []) ?clock ~timed ~tol p want got =
  let name = pin_name p in
  (* the first change: within [start] of the reference's; a change the RTL
     made before its cycle 0 (its ready cycle) counts at cycle 0 *)
  let first tw tg = if abs (max 0 tg - tw) > tol.start then Some (Printf.sprintf "first change within %d cycles" tol.start) else None in
  (* the latest later start between the previous reference change and this one *)
  let after_start pw tw = List.fold_left (fun acc ((s, _, _, _) as x) -> if s > 0 && pw < s && s <= tw then (match acc with Some (s', _, _, _) when s' >= s -> acc | _ -> Some x) else acc) None starts in
  let rec go i prev_w prev_g = function
    | [], [] -> None
    | (tw, sw) :: _, [] -> Some { where = name; index = i; want = Printf.sprintf "%c at %d" sw tw; got = "no more changes"; at = tw }
    | [], (tg, _) :: _ when (match cut with Some c -> tg > c | None -> false) -> None
    | [], (tg, sg) :: _ -> Some { where = name; index = i; want = "no more changes"; got = Printf.sprintf "%c at %d" sg tg; at = -1 }
    | (tw, sw) :: rw, (tg, sg) :: rg ->
        if sw <> sg then Some { where = name; index = i; want = Printf.sprintf "%c at %d" sw tw; got = Printf.sprintf "%c at %d" sg tg; at = tw }
        else if not timed then go (i + 1) (Some tw) (Some tg) (rw, rg)
        else
          let bad =
            match (after_start (Option.value ~default:min_int prev_w) tw, prev_w, prev_g) with
            (* after a later start: the start latency, closed loop *)
            | Some (s, bound, inst, tr), _, _ ->
                lat := { inst; tr; s_at = s; lpin = p; ref_lat = tw - s; rtl_lat = tg - s; lbound = bound } :: !lat;
                if tg - tw < - tol.edge || tg - tw > bound then Some (Printf.sprintf "after %s.%s's start at %d: the chip's latency past the reference's in [-%d, %d]" inst tr s tol.edge bound)
                else if (match prev_g with Some pg -> tg - pg < 1 | None -> false) then Some "a later change"
                else None
            (* the first change, or the first after the state both sides
               have at cycle 0 (an idle level set before cycle 0, or a
               state the RTL took before its ready cycle) *)
            | None, None, _ | None, _, None -> first tw tg
            | None, Some pw, Some pg when pw <= 0 && pg <= 0 -> first tw tg
            | None, Some pw, Some pg ->
                let dw = tw - pw and dg = tg - pg in
                match clock with
                | Some ((interval : interval), stretch, worst) -> (
                    match interval ~edge:tol.edge ~stretch ~want:dw ~got:dg with
                    | Ok x -> worst := max !worst x; if dg < 1 then Some "a later change" else None
                    | Error m -> Some m)
                | None -> if dw < tol.gap && abs (dg - dw) > tol.edge then Some (Printf.sprintf "interval %d +- %d" dw tol.edge) else if dg < 1 then Some "a later change" else None
          in
          match bad with
          | Some m ->
              Some { where = name; index = i; want = Printf.sprintf "%c at %d (%s)" sw tw m; got = Printf.sprintf "%c at %d (interval %s)" sg tg (match prev_g with Some pg -> string_of_int (tg - pg) | None -> "-"); at = tw }
          | None -> go (i + 1) (Some tw) (Some tg) (rw, rg)
  in
  go 0 None None (want, got)

(* a [Data] pin: its states in order (untimed), and its state just before
   each of the clock's sample edges, the k-th on both sides (the clock's
   own comparison checks the edges' count and times) *)
let compare_data ?cut ~sample ~clock:(cw, cg) p want got =
  let name = pin_name p in
  let edges evs =
    let rec go prev acc = function
      | [] -> List.rev acc
      | (t, s) :: rest ->
          (* released is high (the pull-up) *)
          let hi c = c <> '0' in
          let hit = prev <> '?' && hi prev <> hi s && match sample with `Rise -> hi s | `Fall -> not (hi s) | `Both -> true in
          go s (if hit then t :: acc else acc) rest
    in
    go '?' [] evs
  in
  let at evs t = List.fold_left (fun acc (t', s) -> if t' < t then s else acc) 'z' evs in
  match compare_pin ?cut ~timed:false ~tol:default_tol p want got with
  | Some d -> Some d
  | None ->
      let ew = edges cw and eg = edges cg in
      let ew = match cut with Some c -> List.filter (fun t -> t <= c) ew | None -> ew in
      let rec go i = function
        | tw :: rw, tg :: rg ->
            let a = at want tw and b = at got tg in
            if a <> b then Some { where = name; index = i; want = Printf.sprintf "%c at the clock's sample edge %d (cycle %d)" a i tw; got = Printf.sprintf "%c (cycle %d)" b tg; at = tw } else go (i + 1) (rw, rg)
        | _ -> None
      in
      go 0 (ew, eg)

let host_key = function Host { op; inst; name; _ } -> Some (op, inst, name) | _ -> None

(* [rule p] (default [Edges (tol p)]); [interval]: Core.Window.interval
   (needed by [Clock] pins; without it they are [Edges]); [stretch]: each
   [Clock] pin's worst stretch, (pin, cycles) *)
let compare_report ?(tol = fun _ -> default_tol) ?rule ?interval ?(stretch = ref []) ?(late = fun _ _ -> None) ?cut (want : t) (got : t) =
  let rule = match rule with Some r -> r | None -> fun p -> Edges (tol p) in
  let lat = ref [] in
  let we = events want and ge = events got in
  let we = match cut with Some c -> List.filter (function Pin { t; _ } -> t <= c | _ -> true) we | None -> we in
  let timed = want.timed && got.timed in
  let fault = List.find_map (function Fault { t; what } -> Some { where = "fault"; index = 0; want = "none"; got = what; at = t } | _ -> None) ge in
  match fault with
  | Some d -> (Some d, [])
  | None ->
      (* pins, in the order of each pin's first reference change *)
      let pins = List.sort_uniq compare (List.filter_map (function Pin { pin; _ } -> Some pin | _ -> None) (we @ ge)) in
      let pin_divs =
        let starts = List.filter_map (function Host { t; op = "start"; inst; name; _ } when t > 0 -> Option.map (fun l -> (t, l, inst, name)) (late inst name) | _ -> None) we in
        let starts p = List.filter_map (fun (t, l, inst, name) -> if List.mem p l.l_pins then Some (t, l.bound, inst, name) else None) starts in
        List.filter_map
          (fun p ->
            let w = pin_events we p and g = pin_events ge p in
            match (rule p, interval) with
            | Edges tol, _ | Clock { tol; _ }, None -> compare_pin ~starts:(starts p) ?cut ~lat ~timed ~tol p w g
            | Clock { tol; stretch = m }, Some iv ->
                let worst = ref 0 in
                let d = compare_pin ~starts:(starts p) ?cut ~lat ~clock:(iv, m, worst) ~timed ~tol p w g in
                stretch := (p, !worst) :: !stretch;
                d
            | Data { clock; sample }, _ when timed -> compare_data ?cut ~sample ~clock:(pin_events we clock, pin_events ge clock) p w g
            | Data _, _ -> compare_pin ?cut ~timed ~tol:default_tol p w g)
          pins
        |> List.sort (fun a b -> compare (if a.at < 0 then max_int else a.at) (if b.at < 0 then max_int else b.at))
      in
      (* host calls *)
      let seq evs op =
        List.filter_map (function Host h when h.op = op -> Some ((h.inst, h.name), h.value) | _ -> None) evs
      in
      let host_div =
        List.find_map
          (fun op ->
            let w = seq we op and g = seq ge op in
            let keys = List.sort_uniq compare (List.map fst (w @ g)) in
            List.find_map
              (fun k ->
                let vs l = List.filter_map (fun (k', v) -> if k' = k then Some v else None) l in
                let rec go i = function
                  | [], [] -> None
                  | a :: ra, b :: rb -> if a = b then go (i + 1) (ra, rb) else Some (i, a, b)
                  | a :: _, [] -> Some (i, a, "nothing")
                  | [], b :: _ -> Some (i, "nothing", b)
                in
                match go 0 (vs w, vs g) with
                | Some (i, a, b) -> Some { where = Printf.sprintf "host %s %s.%s" op (fst k) (snd k); index = i; want = a; got = b; at = -1 }
                | None -> None)
              keys)
          [ "start"; "stop"; "write"; "push"; "pop"; "read"; "isa" ]
      in
      let last_status evs =
        let tbl = Hashtbl.create 4 in
        List.iter (function Host { op = "status"; inst; value; _ } -> Hashtbl.replace tbl inst value | _ -> ()) evs;
        tbl
      in
      let sw = last_status we and sg = last_status ge in
      let status_div =
        Hashtbl.fold
          (fun inst v acc ->
            match acc with
            | Some _ -> acc
            | None -> (
                match Hashtbl.find_opt sg inst with
                | Some g when g <> v -> Some { where = "final status " ^ inst; index = 0; want = v; got = g; at = -1 }
                | _ -> None))
          sw None
      in
      let div = match pin_divs with d :: _ -> Some d | [] -> ( match host_div with Some d -> Some d | None -> status_div) in
      (div, List.rev !lat)

let compare ?tol ?rule ?interval ?late ?cut want got = fst (compare_report ?tol ?rule ?interval ?late ?cut want got)

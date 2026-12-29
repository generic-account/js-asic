(* The trace format and its comparator. Interface version [version] = 1.
   The owner: this file. Writers: the reference interpreter's runs (e2e/,
   from Interp.outputs and the host calls), the RTL chip (e2e/rtl.ml), and
   the ISA interpreter (compile/barrel_check.ml's runs, through
   compile/barrel_trace.ml: untimed).

   ==== 1. Events ====
   A trace is a list of events in time order, each stamped with the cycle
   it happens in (60 MHz cycles from the chip's cycle 0; the RTL's cycle 0
   is its ready cycle: the board's ready cycles after the cycle its slot
   table takes effect, see hw/src/bhost.ml "go", "first" and "ready"; the
   bench holds its cycle-0 levels until then, so a bench never drives a
   line before the chip's threads are ready. Pin changes the RTL makes
   before its cycle 0 are stamped with negative cycles):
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
   - Pins, per pin: the same sequence of states (level/released). Timing
     per pin, with [tol p] = { edge; gap; start }: the first change within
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
     [tolerances] derives them from the program's lines: gap = 3 bit
     times, edge = max 2 (bit/8) (the DSL's timing is exact for the port's
     edges; the slack is the synchroniser's and the run's phase), start =
     the gap. On the pins of a clock we drive with ~stretch:m (r4-fit,
     proto.mli Timing.clocked), each phase lasts its nominal to m cycles,
     so an interval may only grow: from the reference's less edge up to
     its m / (the shortest phase) times plus edge.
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

(* ---------------- Tolerances ---------------- *)

type tol = { edge : int; gap : int; start : int; stretch : (int * int) option (* r4-fit: (m, the shortest phase) *) }

let default_tol = { edge = 2; gap = 0; start = 64; stretch = None }

let rec time_cycles (x : Ir.time) = match x with Ir.Cycles n -> Some n | Cycles_of (_, Some lo) -> time_cycles lo | Cycles_of (_, None) -> None

(* each pin's longest bit time over the lines on it (None: none known);
   [stretch]: each pin's loosest (m, shortest phase) over its ~stretch lines *)
let bit_times ?(stretch = Hashtbl.create 1) (prog : Ir.program) =
  let tbl = Hashtbl.create 16 in
  let add pin c = match c with Some c -> Hashtbl.replace tbl pin (max c (Option.value ~default:0 (Hashtbl.find_opt tbl pin))) | None -> () in
  let add_stretch pin (m, ph) =
    match Hashtbl.find_opt stretch pin with
    | Some (m', ph') when m' * ph >= m * ph' -> ()
    | _ -> Hashtbl.replace stretch pin (m, ph)
  in
  List.iter
    (fun (inst : Ir.instance) ->
      let phys = Hashtbl.create 8 in
      List.iter
        (fun ((p : Ir.pin), ph) ->
          let i = match ph with Ir.Ui i -> i | Uo i -> 8 + i | Uio i -> 16 + i in
          Hashtbl.replace phys p.pin_id i;
          match p.kind with Lanes l -> List.iteri (fun k (q : Ir.pin) -> Hashtbl.replace phys q.pin_id (i + k)) l | _ -> ())
        inst.pins;
      let pin_of (p : Ir.pin) = Hashtbl.find_opt phys p.pin_id in
      let line (l : Ir.line) =
        let bit =
          match l.timing with
          | Period { bit; _ } -> time_cycles bit
          | Clocked { t_low; t_high; _ } -> ( match (time_cycles t_low, time_cycles t_high) with Some a, Some b -> Some (a + b) | _ -> None)
          | Clocked_by { min_period; _ } -> time_cycles min_period
          | Pulses { zero; one; _ } | Symbols { zero; one; _ } ->
              let sum l = List.fold_left (fun acc (_, t) -> match (acc, time_cycles t) with Some a, Some b -> Some (a + b) | _ -> None) (Some 0) l in
              ( match (sum zero, sum one) with Some a, Some b -> Some (max a b) | _ -> None)
        in
        let pins_of = function None -> [] | Some (p : Ir.pin) -> ( match p.kind with Lanes l -> p :: l | _ -> [ p ]) in
        let clk = match l.timing with Clocked { clock; _ } | Clocked_by { clock; _ } -> [ clock ] | _ -> [] in
        List.iter (fun p -> Option.iter (fun i -> add i bit) (pin_of p)) (pins_of l.tx @ pins_of l.rx @ clk);
        (match l.timing with
        | Clocked { stretch = Some m; t_low; t_high; _ } -> (
            match (time_cycles t_low, time_cycles t_high) with
            | Some a, Some b -> List.iter (fun p -> Option.iter (fun i -> add_stretch i (m, max 1 (min a b))) (pin_of p)) (pins_of l.tx @ pins_of l.rx @ clk)
            | _ -> ())
        | _ -> ())
      in
      let rec node (n : Ir.node) =
        match n with
        | Send (l, items) | Receive (l, _, items) -> line l; List.iter node items
        | Expect (_, l) -> List.iter node l
        | Crc { over; _ } | By_receiver over | Arbitration { over; _ } -> List.iter node over
        | Stuffed { over; else_; _ } | Chars { over; else_; _ } -> List.iter node over; Option.iter (List.iter node) else_
        | Monitored { over; else_ } -> List.iter node over; List.iter node else_
        | Branch (_, a, b) -> List.iter node a; List.iter node b
        | Wait (_, _, _, l) -> List.iter node l
        | Machine { states; _ } -> List.iter (fun (_, l) -> List.iter node l) states
        | Stream { else_; _ } -> Option.iter (List.iter node) else_
        | Timed { step; else_; _ } -> node step; List.iter node else_ (* lx-timing *)
        | _ -> ()
      in
      List.iter (fun (t : Ir.transaction) -> List.iter node t.body) inst.process.transactions)
    prog.instances;
  tbl

let tolerances (prog : Ir.program) =
  let stretch = Hashtbl.create 4 in
  let bt = bit_times ~stretch prog in
  fun pin ->
    match Hashtbl.find_opt bt pin with
    | Some b when b > 0 -> { edge = max 2 (b / 8); gap = 3 * b; start = max 64 (3 * b); stretch = Hashtbl.find_opt stretch pin }
    | _ -> default_tol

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

let compare_pin ?(starts = []) ?cut ?(lat = ref []) ~timed ~tol p want got =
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
                let out =
                  match tol.stretch with
                  | None -> abs (dg - dw) > tol.edge
                  | Some (m, ph) -> dg < dw - tol.edge || dg > ((dw * m) + ph - 1) / ph + tol.edge
                in
                if dw < tol.gap && out then
                  Some
                    (match tol.stretch with
                    | None -> Printf.sprintf "interval %d +- %d" dw tol.edge
                    | Some (m, ph) -> Printf.sprintf "interval %d - %d .. x %d/%d + %d (stretch)" dw tol.edge m ph tol.edge)
                else if dg < 1 then Some "a later change"
                else None
          in
          match bad with
          | Some m ->
              Some { where = name; index = i; want = Printf.sprintf "%c at %d (%s)" sw tw m; got = Printf.sprintf "%c at %d (interval %s)" sg tg (match prev_g with Some pg -> string_of_int (tg - pg) | None -> "-"); at = tw }
          | None -> go (i + 1) (Some tw) (Some tg) (rw, rg)
  in
  go 0 None None (want, got)

let host_key = function Host { op; inst; name; _ } -> Some (op, inst, name) | _ -> None

let compare_report ?(tol = fun _ -> default_tol) ?(late = fun _ _ -> None) ?cut (want : t) (got : t) =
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
        List.filter_map (fun p -> compare_pin ~starts:(starts p) ?cut ~lat ~timed ~tol:(tol p) p (pin_events we p) (pin_events ge p)) pins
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

let compare ?tol ?late ?cut want got = fst (compare_report ?tol ?late ?cut want got)

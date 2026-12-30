(* A bench: chips wired pin to pin. Each net joins chip pins (and may have
   an outside driver); its level is [Interp.resolve] of every driver on it
   (open drain and transceiver buses: low wins), with a pull-up. A chip pin
   on no net sees its own drive (or the pull-up). The bench records each
   net's edges: (cycle, level) where the level differs from the cycle
   before. *)
open Protodsl
open Dut
module I = Interp

type bench = {
  chips : I.t array;
  nets : (string * (int * int) list) array; (* name, (chip, pin) *)
  ext : (int -> I.out option) array; (* per net: an outside driver, by cycle *)
  mutable now : int;
  edges : (int * bool) list array; (* reversed *)
  last : bool option array;
  mutable vcd : Vcd.t option;
  mutable pre : (unit -> unit) list; (* r5-w8b: peers ticked by [step] (Harness.peer ~auto) *)
}

let bench ?vcd chips nets =
  let nets = Array.of_list (List.map (fun (n, l) -> (n, List.map (fun (c, x) -> (c, I.index x)) l)) nets) in
  let b =
    {
      chips = Array.of_list (List.map I.create chips);
      nets;
      ext = Array.map (fun _ _ -> None) nets;
      now = 0;
      edges = Array.map (fun _ -> []) nets;
      last = Array.map (fun _ -> None) nets;
      vcd = None;
      pre = [];
    }
  in
  Option.iter (fun f -> b.vcd <- Some (Vcd.create f (Array.to_list (Array.map fst nets)))) vcd;
  b

let net b name =
  let rec go i = if i >= Array.length b.nets then invalid_arg ("no net " ^ name) else if fst b.nets.(i) = name then i else go (i + 1) in
  go 0

let drive b name f = b.ext.(net b name) <- f
let chip b i = b.chips.(i)

let step b =
  List.iter (fun f -> f ()) b.pre;
  let outs = Array.map I.outputs b.chips in
  let wires = Array.map (fun o -> Array.map (fun x -> I.resolve [ x ]) o) outs in
  let levels =
    Array.mapi
      (fun i (_, ends) ->
        let ds = List.map (fun (c, p) -> outs.(c).(p)) ends @ Option.to_list (b.ext.(i) b.now) in
        let v = I.resolve ds in
        List.iter (fun (c, p) -> wires.(c).(p) <- v) ends;
        (match b.last.(i) with Some l when l <> v -> b.edges.(i) <- (b.now, v) :: b.edges.(i) | _ -> ());
        b.last.(i) <- Some v;
        v)
      b.nets
  in
  Option.iter (fun v -> Vcd.sample v b.now (Array.to_list levels)) b.vcd;
  Array.iteri (fun i c -> ignore (I.step c wires.(i))) b.chips;
  b.now <- b.now + 1

let run b n =
  for _ = 1 to n do
    step b
  done

(* Step until [f] holds (checked before each cycle), at most [limit] cycles. *)
let run_until ?(limit = 5_000_000) b f =
  let n = ref 0 in
  while not (f ()) do
    if !n >= limit then failwith (Printf.sprintf "run_until: not after %d cycles (at %d)" limit b.now);
    step b;
    incr n
  done

(* ---------------- Peers (r5-w8b) ---------------- *)

(* A peer: a model of the other side of a clock a chip drives (a flash,
   a PHY, a card, an encoder, a TAP, an SWD target), written against a
   [world]: the levels of the cycle before ([lvl]: a net's), its drivers
   ([pin]: None released, Some v driven; on its net from this cycle on),
   the chip's drive in this cycle ([outs]) and the world's cycle ([time]).
   [peer b make] makes the bench's copy (its tick: the test runs it before
   each step, [sim]; with [~auto] each [step] does) and gives [make] to the chip's machine, which makes a
   copy per world it has (e2e/interp.ml: the RTL's and the closed-loop
   reference's, each ticked once a cycle on its own side's pins). So every
   side meets a peer that follows the clock it sees. [make]'s state is its
   own (a copy each); [each p f] does f to every copy (the test's changes
   to the model between transactions). *)
type world = { lvl : string -> bool; pin : string -> bool option ref; outs : unit -> I.out array; time : unit -> int }

let bench_world b c =
  {
    lvl = (fun n -> match b.last.(net b n) with Some v -> v | None -> true);
    pin =
      (fun n ->
        let r = ref None in
        drive b n (fun _ -> Option.map (fun v -> { I.value = v; enable = true }) !r);
        r);
    outs = (fun () -> I.outputs b.chips.(c));
    time = (fun () -> b.now);
  }

(* the bench's level of a net, and a driver on it *)
let lvl b name = (bench_world b 0).lvl name
let pin b name = (bench_world b 0).pin name

(* (level, rose, fell) of the cycle before, once a cycle *)
let watch (w : world) name =
  let prev = ref (w.lvl name) in
  fun () ->
    let v = w.lvl name in
    let r = (v, v && not !prev, (not v) && !prev) in
    prev := v;
    r

(* chip [c]'s closed nets with [twins]: each net with an end on c and
   every end on c or a twin; (name, c's pins) *)
let closed_nets b c twins =
  Array.to_list b.nets
  |> List.filter (fun (_, ends) -> List.exists (fun (k, _) -> k = c) ends && List.for_all (fun (k, _) -> k = c || List.mem k twins) ends)
  |> List.map (fun (n, ends) -> (n, List.filter_map (fun (k, p) -> if k = c then Some p else None) ends))

type 'a peer = { mine : 'a; tick : unit -> unit; all : 'a list ref }

let peer ?(chip = 0) ?(auto = false) b make =
  let a, tick = make (bench_world b chip) in
  if auto then b.pre <- b.pre @ [ tick ];
  let all = ref [ a ] in
  I.closed b.chips.(chip) ~nets:(closed_nets b chip []);
  I.peer b.chips.(chip) (fun ~lvl ~pin ~outs ~now ->
      let a, t = make { lvl; pin; outs; time = now } in
      all := a :: !all;
      t);
  { mine = a; tick; all }

let each p f = List.iter f !(p.all)

(* [twin b c k]: chip k (the other side of a clock chip c drives: an SPI
   target) as a peer of chip c: its program in each of c's worlds, the
   test's calls on k made there too; call it before the test's first
   call on k *)
let twin b c k =
  I.closed b.chips.(c) ~nets:(closed_nets b c [ k ]);
  let mine = closed_nets b c [ k ] |> List.map fst in
  let on n = List.filter_map (fun (j, p) -> if j = k then Some p else None) (List.assoc n (Array.to_list b.nets)) in
  let nets = List.map (fun n -> (n, on n)) mine in
  let others =
    Array.to_list b.nets
    |> List.filter (fun (n, _) -> not (List.mem n mine))
    |> List.filter_map (fun (n, _) -> match on n with [] -> None | ps -> Some (ps, fun () -> lvl b n))
  in
  I.twin b.chips.(c) b.chips.(k) ~nets ~others

(* Step until [until] holds (checked before each cycle), running [tick]
   (the bench's peers) before each step *)
let sim ?(limit = 20_000_000) b ~until tick =
  let n = ref 0 in
  while not (until ()) do
    if !n >= limit then failwith (Printf.sprintf "sim: not after %d cycles (at %d)" limit b.now);
    tick ();
    step b;
    incr n
  done

let sim_for b n tick =
  for _ = 1 to n do
    tick ();
    step b
  done

let edges b name = List.rev b.edges.(net b name)
let finish b = Option.iter Vcd.close b.vcd

(* ---------------- Checks ---------------- *)

let failures = ref 0

let check name ok =
  if ok then Printf.printf "  ok   %s\n" name
  else (
    incr failures;
    Printf.printf "  FAIL %s\n" name)

let check_eq name show want got =
  if want = got then Printf.printf "  ok   %s = %s\n" name (show got)
  else (
    incr failures;
    Printf.printf "  FAIL %s: want %s, got %s\n" name (show want) (show got))

(* a value the core reference gives ([core]) or, until W10 deletes the
   old interpreter, the old model's ([old]): the benches run on both *)
let check_either name show ~core ~old got =
  if got = old && got <> core then check name true else check_eq name show core got

let show_int = string_of_int
let show_hex x = Printf.sprintf "0x%x" x
let show_edges l = String.concat " " (List.map (fun (c, v) -> Printf.sprintf "%d%s" c (if v then "^" else "v")) l)
let show_ints l = "[" ^ String.concat "; " (List.map show_int l) ^ "]"
let show_hexes l = "[" ^ String.concat "; " (List.map show_hex l) ^ "]"

let show_status = function
  | I.Idle -> "idle"
  | Busy -> "busy"
  | Done -> "done"
  | Failed k -> Printf.sprintf "failed %d" k
  | Stopped -> "stopped"

let bits w v = Hardcaml.Bits.of_int ~width:w v
let int b = Hardcaml.Bits.to_int b

(* Pop every word of a to_host FIFO. *)
let drain c inst ch =
  let rec go acc = match I.pop c inst ch with Some v -> go (int v :: acc) | None -> List.rev acc in
  go []

(* The edges of a net from cycle [from] on. *)
let edges_from b name from = List.filter (fun (c, _) -> c >= from) (edges b name)

let program name instances = Proto.ir (Proto.Declare.program name (Proto.chip instances))

(* A bench of core boards (r5 W10c; dsl/interp/test/harness.ml's, on the
   core): chips wired pin to pin. Each net joins chip pins (and may have
   an outside driver); its level is [Interp.resolve] of every driver on it
   (open drain and transceiver buses: low wins), with a pull-up. A chip pin
   on no net sees its own drive (or the pull-up). The bench records each
   net's edges: (cycle, level) where the level differs from the cycle
   before. A chip is a core board (Jscore.Board: its pins are its
   programs'), [Interp] the tap (../tap: Core_interp; ../rtltap: the RTL).
   Every bench is registered, so the oracle can dump its nets. *)
module I = Interp
module Board = Jscore.Board
module Reg = Jscore_boards.Registry

type bench = {
  chips : I.t array;
  boards : Board.t array;
  nets : (string * (int * int) list) array; (* name, (chip, chip pin) *)
  ext : (int -> I.out option) array; (* per net: an outside driver, by cycle *)
  mutable now : int;
  edges : (int * bool) list array; (* reversed *)
  last : bool option array;
  mutable pre : (unit -> unit) list; (* peers ticked by [step] (peer ~auto) *)
}

let benches : bench list ref = ref [] (* reversed *)

(* chip pins by name: ui k, uo k, uio k (Board's numbering) *)
let ui k = k
let uo k = 8 + k
let uio k = 16 + k

(* the chip pin of an instance's program pin on a board *)
let at (b : Board.t) inst pin = Board.phys b (inst, pin)

(* a board of registered programs: one program alone, or several *)
let solo key = Reg.solo (Reg.get key)
let board ?ties name keys = Reg.board ?ties name keys
let multi name = List.find (fun (b : Board.t) -> b.b_name = name) Reg.multi

let bench boards nets =
  let nets = Array.of_list nets in
  let b =
    { chips = Array.of_list (List.map I.create boards); boards = Array.of_list boards; nets; ext = Array.map (fun _ _ -> None) nets; now = 0;
      edges = Array.map (fun _ -> []) nets; last = Array.map (fun _ -> None) nets; pre = [] }
  in
  benches := b :: !benches;
  b

(* a net of chip [c]'s instance pins, by name *)
let pins b_ c l = List.map (fun (inst, p) -> (c, at b_ inst p)) l

let net b name =
  let rec go i = if i >= Array.length b.nets then invalid_arg ("no net " ^ name) else if fst b.nets.(i) = name then i else go (i + 1) in
  go 0

let drive b name f = b.ext.(net b name) <- f
let chip b i = b.chips.(i)

let step b =
  List.iter (fun f -> f ()) b.pre;
  let outs = Array.map I.outputs b.chips in
  let wires = Array.map (fun o -> Array.map (fun x -> I.resolve [ x ]) o) outs in
  Array.iteri
    (fun i (_, ends) ->
      let ds = List.map (fun (c, p) -> outs.(c).(p)) ends @ Option.to_list (b.ext.(i) b.now) in
      let v = I.resolve ds in
      List.iter (fun (c, p) -> wires.(c).(p) <- v) ends;
      (match b.last.(i) with Some l when l <> v -> b.edges.(i) <- (b.now, v) :: b.edges.(i) | _ -> ());
      b.last.(i) <- Some v)
    b.nets;
  Array.iteri (fun i c -> I.step c wires.(i)) b.chips;
  b.now <- b.now + 1

let run b n = for _ = 1 to n do step b done

(* Step until [f] holds (checked before each cycle), at most [limit] cycles. *)
let run_until ?(limit = 5_000_000) b f =
  let n = ref 0 in
  while not (f ()) do
    if !n >= limit then failwith (Printf.sprintf "run_until: not after %d cycles (at %d)" limit b.now);
    step b;
    incr n
  done

(* ---------------- Peers ---------------- *)

(* A peer: a model of the other side (e2e/peers.ml's world): the levels of
   the cycle before ([lvl]: a net's), its drivers ([pin]: None released,
   Some v driven), the chip's drive ([outs]) and the cycle ([time]). The
   bench runs it (its tick: before each step, [sim]; with [~auto] each
   [step] does). *)
type world = E2e_peers.Peers.world = { lvl : string -> bool; pin : string -> bool option ref; outs : unit -> I.out array; time : unit -> int }

let bench_world b c =
  { lvl = (fun n -> match b.last.(net b n) with Some v -> v | None -> true);
    pin =
      (fun n ->
        let r = ref None in
        drive b n (fun _ -> Option.map (fun v -> { I.value = v; enable = true }) !r);
        r);
    outs = (fun () -> I.outputs b.chips.(c));
    time = (fun () -> b.now) }

let lvl b name = (bench_world b 0).lvl name
let pin b name = (bench_world b 0).pin name
let watch = E2e_peers.Peers.watch

(* a model on the bench: [make] gives its state and tick *)
let peer ?(chip = 0) ?(auto = false) b make =
  let a, tick = make (bench_world b chip) in
  if auto then b.pre <- b.pre @ [ tick ];
  (a, tick)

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

let sim_for b n tick = for _ = 1 to n do tick (); step b done
let edges b name = List.rev b.edges.(net b name)

(* The host driver's words (Host_bytes, docs/arch.md 7 c): queued per
   chip channel, pushed by the bench as room allows (before each step). *)
let flow_qs : ((I.t * string * string) * Hardcaml.Bits.t Queue.t) list ref = ref []

let flow b c inst ch words =
  match List.find_opt (fun ((c', i, n), _) -> c' == c && i = inst && n = ch) !flow_qs with
  | Some (_, q) -> List.iter (fun w -> Queue.add w q) words
  | None ->
      let q = Queue.of_seq (List.to_seq words) in
      flow_qs := ((c, inst, ch), q) :: !flow_qs;
      let rec go () = match Queue.peek_opt q with Some w when I.room c inst ch >= (Hardcaml.Bits.width w + 15) / 16 && I.push c inst ch w -> ignore (Queue.pop q); go () | _ -> () in
      go ();
      b.pre <- b.pre @ [ go ]

(* ---------------- Checks ---------------- *)

let failures = ref 0

let check name ok =
  if ok then Printf.printf "  ok   %s\n" name
  else (
    incr failures;
    Printf.printf "  FAIL %s\n" name)

let bits w v = Hardcaml.Bits.of_int ~width:w v
let int b = Hardcaml.Bits.to_int b

(* Pop every word of a to_host channel. *)
let drain ?w c inst ch =
  let rec go acc = match I.pop ?w c inst ch with Some v -> go (int v :: acc) | None -> List.rev acc in
  go []

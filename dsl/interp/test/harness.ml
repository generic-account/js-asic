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

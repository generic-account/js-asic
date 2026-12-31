(* Kept scenarios (W10a): e2e/scenarios/<test>.scn, the e2e benches that
   ran on the old DSL's boards, as data. Each chip of a test is its core
   programs (registry names), and what its RTL and its closed-loop
   reference were given: the levels at its programs' pins each cycle, the
   host calls between the cycles, the closed nets and their models or
   twins. A chip replays on its core board (Board.place: the pins are the
   programs'; a level follows its program pin, not the old chip pin).

     scenario 1 <test>
     chip <k> <board>                    a chip of the test
     inst <name> <registry name> <pin>=<old chip pin> ...
     lv <24 levels>                      the first cycle's levels (0 / 1)
     s <n>                               n cycles, no level changes
     d <old chip pin> ...                a cycle, these pins changed
     c start <inst> <transaction>        host calls (before the next cycle)
     c stop <inst>
     c write <inst> <name> <hex> <width>
     c read <inst> <name> <0|1>          1: after the transaction's end
     c push <inst> <channel> <hex> <width>   (16-bit words, low first)
     c flow <inst> <channel> <hex>       the host driver's (Host_bytes)
     c pop <inst> <channel> <width>      (16-bit words)
     closed <net> <old chip pin> ...     a net the chip's worlds resolve
     peer                                a model on them (e2e/peers.ml)
     twin <k> <net>=<pin>,...            chip k's programs on them
     o <op> <inst> <name> <value>        the bench's own host values
     end <cycles>
*)
module Board = Jscore.Board
module Reg = Jscore_boards.Registry
module B = Hardcaml.Bits
module Trace = Jstrace.Trace

type ev = Lv of bool array | S of int | D of int list | Call of string list | Closed of string * int list | Peer | Twin of int * (string * int list) list

type chip = { idx : int; prog : string; insts : (string * string * (string * int) list) list; evs : ev list; opened : string list list; cycles : int }

let words w = (w + 15) / 16

let parse file =
  let lines = In_channel.with_open_text file In_channel.input_all |> String.split_on_char '\n' in
  let test = ref "" and chips = ref [] and cur = ref None in
  let push_ev e = match !cur with Some c -> cur := Some { c with evs = e :: c.evs } | None -> () in
  List.iter
    (fun l ->
      match List.filter (( <> ) "") (String.split_on_char ' ' l) with
      | [ "scenario"; "1"; t ] -> test := t
      | [ "chip"; k; p ] -> cur := Some { idx = int_of_string k; prog = p; insts = []; evs = []; opened = []; cycles = 0 }
      | "inst" :: n :: key :: pins ->
          let pins = List.map (fun s -> match String.split_on_char '=' s with [ a; b ] -> (a, int_of_string b) | _ -> failwith ("pin " ^ s)) pins in
          Option.iter (fun c -> cur := Some { c with insts = c.insts @ [ (n, key, pins) ] }) !cur
      | [ "lv"; v ] -> push_ev (Lv (Array.init (String.length v) (fun i -> v.[i] = '1')))
      | [ "s"; n ] -> push_ev (S (int_of_string n))
      | "d" :: ps -> push_ev (D (List.map int_of_string ps))
      | "c" :: args -> push_ev (Call args)
      | "closed" :: n :: ps -> push_ev (Closed (n, List.map int_of_string ps))
      | [ "peer" ] -> push_ev Peer
      | "twin" :: k :: nets ->
          push_ev (Twin (int_of_string k, List.map (fun s -> match String.split_on_char '=' s with [ n; ps ] -> (n, List.map int_of_string (String.split_on_char ',' ps)) | _ -> (s, [])) nets))
      | "o" :: rest -> Option.iter (fun c -> cur := Some { c with opened = rest :: c.opened }) !cur
      | [ "end"; n ] -> Option.iter (fun c -> chips := { c with evs = List.rev c.evs; opened = List.rev c.opened; cycles = int_of_string n } :: !chips) !cur; cur := None
      | _ -> ())
    lines;
  (!test, List.rev !chips)

(* a chip's core board: its programs placed by Board.place; the old
   instance names -> the board's, the old chip pins -> the board's *)
let board_of (c : chip) =
  match List.find_opt (fun (_, k, _) -> Reg.find k = None) c.insts with
  | Some (n, _, _) -> Error (Printf.sprintf "no core program for %s (old DSL only)" n)
  | None ->
      let b = Reg.board c.prog (List.map (fun (_, k, _) -> k) c.insts) in
      let names = List.map2 (fun (n, _, _) (i : Board.inst) -> (n, i.name)) c.insts b.insts in
      let map = Array.make 24 [] in
      List.iter2 (fun (_, _, pins) (i : Board.inst) -> List.iter (fun (p, old) -> match List.assoc_opt p i.at with Some x -> map.(old) <- x :: map.(old) | None -> ()) pins) c.insts b.insts;
      Ok (b, (fun n -> Option.value ~default:n (List.assoc_opt n names)), map)

(* the levels of a chip's board pins, cycle by cycle *)
type levels = { mutable old : bool array; map : int list array; mutable rest : ev list; mutable pending : int (* cycles of the current run left *) }

let new_levels map evs = { old = Array.make 24 true; map; rest = evs; pending = 0 }

let board_levels l =
  let lv = Array.make 24 true in
  Array.iteri (fun o ns -> List.iter (fun n -> lv.(n) <- l.old.(o)) ns) l.map;
  lv

(* the host calls of chip [c] per cycle (a twin's: its own cycles) *)
let calls_by_cycle (c : chip) =
  let tbl = Hashtbl.create 16 and n = ref 0 in
  List.iter
    (function
      | Lv _ | D _ -> incr n
      | S k -> n := !n + k
      | Call a -> Hashtbl.replace tbl !n (Option.value ~default:[] (Hashtbl.find_opt tbl !n) @ [ a ])
      | _ -> ())
    c.evs;
  tbl

let hexw w v = (* the 16-bit words of a hex value of width w, low first *)
  let b = B.uresize (B.concat_msb (List.init (String.length v) (fun k -> B.of_int ~width:4 (int_of_string ("0x" ^ String.make 1 v.[k]))))) (16 * words w) in
  List.init (words w) (fun k -> B.to_int (B.select b ((16 * k) + 15) (16 * k)))

let bits_of w v =
  if w <= 62 then B.of_int ~width:w (int_of_string ("0x" ^ v))
  else B.uresize (B.concat_msb (List.init (String.length v) (fun k -> B.of_int ~width:4 (int_of_string ("0x" ^ String.make 1 v.[k]))))) w

let apply (t : Chip.t) name call =
  match call with
  | [ "start"; i; tr ] -> Chip.start t (name i) tr
  | [ "stop"; i ] -> Chip.stop t (name i)
  | [ "write"; i; n; v; w ] -> Chip.write t (name i) n (bits_of (int_of_string w) v)
  | [ "read"; i; n; w ] -> Chip.read t (name i) n ~wait:(w = "1")
  | [ "push"; i; n; v; w ] -> List.iter (Chip.push t (name i) n) (hexw (int_of_string w) v)
  | [ "flow"; i; n; v ] -> Chip.flow t (name i) n (int_of_string ("0x" ^ v))
  | [ "pop"; i; n; w ] -> for _ = 1 to words (int_of_string w) do Chip.pop t (name i) n done
  | _ -> failwith ("scenario: call " ^ String.concat " " call)

(* a twin's host calls on its copies (as far as they go) *)
let mirror (rs : Jscore.Core_interp.t list) name call =
  let module C = Jscore.Core_interp in
  let each f = List.iter (fun r -> try ignore (f r) with _ -> ()) rs in
  match call with
  | [ "start"; i; tr ] -> each (fun r -> C.start r (name i) tr)
  | [ "stop"; i ] -> each (fun r -> C.stop r (name i))
  | [ "write"; i; n; v; w ] -> each (fun r -> match Chip.elt n with Some (a, k) -> C.write_elt r (name i) a k (bits_of (int_of_string w) v) | None -> C.write r (name i) n (bits_of (int_of_string w) v))
  | [ "push"; i; n; v; w ] -> List.iter (fun x -> each (fun r -> C.push r (name i) n (B.of_int ~width:16 x))) (hexw (int_of_string w) v)
  | [ "flow"; i; n; v ] -> each (fun r -> C.push r (name i) n (B.of_int ~width:16 (int_of_string ("0x" ^ v))))
  | [ "pop"; i; n; w ] -> for _ = 1 to words (int_of_string w) do each (fun r -> C.pop r (name i) n) done
  | _ -> ()

(* the bench's host values, as the core reference's trace has them (wide
   pushes and pops as their 16-bit words) *)
let opened (c : chip) name =
  let widths = Hashtbl.create 4 in
  List.iter (function Call [ ("push" | "pop"); i; n; _; w ] | Call [ "pop"; i; n; w ] -> Hashtbl.replace widths (i, n) (int_of_string w) | _ -> ()) c.evs;
  let tr = Trace.create ~timed:false () in
  List.iter
    (function
      | [ op; i; n; v ] when (op = "pop" || op = "push") && Option.value ~default:16 (Hashtbl.find_opt widths (i, n)) > 16 ->
          List.iter (fun x -> Trace.add tr (Host { t = 0; op; inst = name i; name = n; value = Printf.sprintf "%x" x })) (hexw (Hashtbl.find widths (i, n)) v)
      | [ op; i; n; v ] -> Trace.add tr (Host { t = 0; op; inst = name i; name = n; value = v })
      | _ -> ())
    c.opened;
  tr

let play_chip ~test ~(peers : Chip.t -> unit) (all : chip list) (c : chip) =
  match board_of c with
  | Error m ->
      (* recorded only: the verdict line (no chip to run) *)
      Printf.printf "%-22s %-18s SKIP %s\n%!" test c.prog m;
      Option.iter (fun f -> Out_channel.with_open_gen [ Open_append; Open_creat ] 0o644 f (fun oc -> Printf.fprintf oc "e2e %s %s SKIP %s\n" test c.prog m)) (Sys.getenv_opt "E2E_OUT")
  | Ok (b, name, map) ->
      let t = Chip.create ~test b in
      t.opened <- Some (opened c name);
      let lv = new_levels map c.evs in
      let twins = ref [] in
      let rec run = function
        | [] -> ()
        | e :: rest -> (
            match e with
            | Lv a -> lv.old <- Array.copy a; cycle (); run rest
            | D ps -> List.iter (fun p -> lv.old.(p) <- not lv.old.(p)) ps; cycle (); run rest
            | S n -> for _ = 1 to n do cycle () done; run rest
            | Call a -> apply t name a; run rest
            | Closed _ ->
                (* the closed nets come together (one Chip.closed) *)
                let rec gather acc = function Closed (n, ps) :: r -> gather ((n, List.concat_map (fun p -> map.(p)) ps) :: acc) r | r -> (List.rev acc, r) in
                let nets, rest = gather [] (e :: rest) in
                Chip.closed t ~nets;
                run rest
            | Peer -> peers t; run rest
            | Twin (k, nets) -> twin k nets; run rest)
      and twin k nets =
        match List.find_opt (fun (x : chip) -> x.idx = k) all with
        | None -> ()
        | Some o -> (
            match board_of o with
            | Error _ -> ()
            | Ok (ob, oname, omap) ->
                (* the twin's pins on the closed nets (its board's), its other pins at its own recorded levels *)
                let nets = List.map (fun (n, ps) -> (n, List.concat_map (fun p -> omap.(p)) ps)) nets in
                let on_closed = List.concat_map snd nets in
                let olv = new_levels omap o.evs in
                let others = List.concat_map (fun (i : Board.inst) -> List.filter_map (fun (_, x) -> if List.mem x on_closed then None else Some ([ x ], fun () -> (board_levels olv).(x))) i.at) ob.insts in
                let rs = Chip.twin t ob ~nets ~others in
                twins := (rs, oname, calls_by_cycle o, olv) :: !twins)
      and cycle () =
        (* the twins' calls at this cycle, then their levels *)
        List.iter (fun (rs, oname, calls, _) -> List.iter (mirror rs oname) (Option.value ~default:[] (Hashtbl.find_opt calls t.steps))) !twins;
        List.iter (fun (_, _, _, olv) -> advance olv) !twins;
        Chip.step t (board_levels lv)
      and advance (l : levels) =
        (* one cycle of a twin's recorded levels *)
        if l.pending > 0 then l.pending <- l.pending - 1
        else
          let rec go = function
            | Lv a :: r -> l.old <- Array.copy a; l.rest <- r
            | D ps :: r -> List.iter (fun p -> l.old.(p) <- not l.old.(p)) ps; l.rest <- r
            | S n :: r -> l.pending <- n - 1; l.rest <- r
            | _ :: r -> go r
            | [] -> l.rest <- []
          in
          go l.rest
      in
      run c.evs;
      if t.steps <> c.cycles then Printf.printf "  scenario %s chip %d: %d cycles replayed, %d recorded\n" test c.idx t.steps c.cycles

(* the k-th model line of a test takes its k-th model (E2e_peers.Peers.scenarios) *)
let peers ~test =
  let n = ref 0 in
  fun chip ->
    (match Option.bind (List.assoc_opt test E2e_peers.Peers.scenarios) (fun l -> List.nth_opt l !n) with
    | Some m -> Chip.peer chip m
    | None -> Printf.printf "  scenario %s: no model %d (e2e/peers/peers.ml)\n" test !n);
    incr n

let play ?(peers = peers) file =
  let test, chips = parse file in
  Printf.printf "%s (scenario %s)\n%!" test (Filename.basename file);
  List.iter (play_chip ~test ~peers:(peers ~test) chips) chips;
  Chip.report ()

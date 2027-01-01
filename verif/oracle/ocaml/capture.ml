(* The board tests (kind board) on the core (r5 W10c): each kept scenario
   (e2e/scenarios/<test>.scn, the old board tests recorded as data, W10a)
   replayed on its chips' core boards, as e2e/play.ml does, closed loop
   (its closed nets, models and twins: e2e/chip.ml's world), every chip on
   the tap (Interp: the core interpreter; on the RTL target, the e2e
   chip), the chips in lock step.

   The trace's benches are the old bench's, as the recording shows them:
   each instance pin is at its recorded old chip pin, and pins whose
   recorded levels are the same throughout (and move), on one chip or on
   several, were one net of the old bench (a bus, a loopback, a tie), so
   they are one net here, and chips joined by a net are one bench. A net's
   name: the closed net's (the old bench's name, recorded), else the
   common stem of its pins' names (ir_out, ir_in: ir; can_tx, can_rx:
   can), else its first pin's; a name two nets of a chip would share is
   <instance>.<pin>, one two chips' nets would share the first chip's
   (the others' <name>@<chip>). A net's level each
   cycle: the AND of what its driving members drive (a pin a chip drives
   is the chip's level, not the recording's), else its line's (the
   recorded level, or the closed net's). *)
module P = E2e.Play
module Chip = E2e.Chip
module Board = Jscore.Board
module B = Hardcaml.Bits
module I = Interp

let dir = ref "e2e/scenarios"
let file test = Filename.concat !dir (test ^ ".scn")
let exists test = Sys.file_exists (file test)

(* a chip's pins by their recorded levels: per old pin, its first level
   and its edges' cycles *)
let signature (c : P.chip) =
  let tr = Array.make Jscore.Core_interp.pins [] and init = Array.make Jscore.Core_interp.pins true and cur = Array.make Jscore.Core_interp.pins true in
  let t = ref 0 and first = ref true in
  let set p v = if v <> cur.(p) then (tr.(p) <- !t :: tr.(p); cur.(p) <- v) in
  List.iter
    (function
      | P.Lv a -> if !first then (Array.blit a 0 init 0 (Array.length a); Array.blit a 0 cur 0 (Array.length a); first := false) else Array.iteri set a; incr t
      | D ps -> List.iter (fun p -> set p (not cur.(p))) ps; incr t
      | S n -> t := !t + n
      | _ -> ())
    c.evs;
  fun old -> if tr.(old) = [] then None else Some (init.(old), tr.(old))

(* a member of a net: chip k (the scenario's), its old pin, its board pin,
   its instance and program pin *)
type member = { k : int; old : int; x : int; inst : string; pn : string; out : bool (* an [`Out] pin *) }

let stem l =
  let ns = List.sort_uniq compare (List.map (fun m -> m.pn) l) in
  match ns with
  | [ n ] -> n
  | n :: rest ->
      let k = ref (String.length n) in
      List.iter (fun m -> let j = ref 0 in while !j < min !k (String.length m) && n.[!j] = m.[!j] do incr j done; k := !j) rest;
      let s = String.sub n 0 !k in
      let s = if String.length s > 0 && s.[String.length s - 1] = '_' then String.sub s 0 (String.length s - 1) else s in
      if String.length s >= 2 then s else n
  | [] -> "?"

(* one scenario chip on the tap, stepped a cycle at a time *)
type chip = { k : int; t : I.t; b : Board.t; vals : (int, bool) Hashtbl.t (* board pin -> its level this cycle *); drv : (int, bool) Hashtbl.t (* board pin -> driven this cycle *); mutable alive : bool; step : unit -> bool; finish : unit -> unit }

let make_chip ~test ~now (all : P.chip list) (k : int) (c : P.chip) (b, name, map) =
  let t = I.create b in
  let lv = P.new_levels map c.evs in
  let vals = Hashtbl.create 24 and drv = Hashtbl.create 24 in
  let world = ref None in
  let twins = ref [] in
  let models = ref 0 in
  let got = Hashtbl.create 4 (* (instance, channel) -> the scenario's pops that got a word *) in
  (* starts and writes wait for the instance to be idle, in order (as
     the e2e chip's host: Chip.cwhen_idle) *)
  let waiting = Queue.create () in
  (* the host driver's words (Host_bytes: "flow"), pushed as room allows *)
  let flows = Queue.create () in
  let rec drain_flows () =
    match Queue.peek_opt flows with
    | Some ((i, n), w) when I.push t i n w -> ignore (Queue.pop flows); drain_flows ()
    | _ -> ()
  in
  let when_idle ?(read = false) i f = if Queue.is_empty waiting && I.status t i <> Busy then f () else Queue.add (i, f, read) waiting in
  let rec drain_waiting () =
    match Queue.peek_opt waiting with
    | Some (i, f, _) when I.status t i <> Busy -> ignore (Queue.pop waiting); f (); drain_waiting ()
    | _ -> ()
  in
  let apply call =
    match call with
    | [ "start"; i; tr ] -> when_idle (name i) (fun () -> I.start t (name i) tr)
    | [ "stop"; i ] -> I.stop t (name i)
    | [ "write"; i; n; v; w ] ->
        let v = P.bits_of (int_of_string w) v in
        when_idle (name i) (fun () -> I.write t (name i) n v)
    (* a read after the transaction's end: in the host's order (before a later start) *)
    | [ "read"; i; n; w ] -> if w = "1" then when_idle ~read:true (name i) (fun () -> ignore (I.read t (name i) n)) else ignore (I.read t (name i) n)
    (* a host value as the test gave it (the tap splits it into words) *)
    | [ "push"; i; n; v; w ] -> ignore (I.push t (name i) n (P.bits_of (int_of_string w) v))
    | [ "flow"; i; n; v ] -> Queue.add ((name i, n), B.of_int ~width:16 (int_of_string ("0x" ^ v))) flows
    | [ "pop"; i; n; w ] -> if I.pop ~w:(int_of_string w) t (name i) n <> None then Hashtbl.replace got (name i, n) (1 + Option.value ~default:0 (Hashtbl.find_opt got (name i, n)))
    | _ -> failwith ("scenario: call " ^ String.concat " " call)
  in
  let twin k tnets =
    match (!world, List.find_opt (fun (x : P.chip) -> x.idx = k) all) with
    | Some w, Some o -> (
        match P.board_of o with
        | Error _ -> ()
        | Ok (ob, oname, omap) ->
            let tnets = List.map (fun (n, ps) -> (n, List.concat_map (fun p -> omap.(p)) ps)) tnets in
            let on_closed = List.concat_map snd tnets in
            let olv = P.new_levels omap o.evs in
            let others = List.concat_map (fun (i : Board.inst) -> List.filter_map (fun (_, x) -> if List.mem x on_closed then None else Some ([ x ], fun () -> (P.board_levels olv).(x))) i.at) ob.insts in
            let r = Jscore.Core_interp.create_board ob in
            let tp = List.filter_map (fun (n, ps) -> Option.map (fun i -> (i, ps)) (Chip.world_net w n)) tnets in
            w.twins <- w.twins @ [ (r, tp, others) ];
            twins := ([ r ], oname, P.calls_by_cycle o, olv) :: !twins)
    | _ -> ()
  in
  let advance (l : P.levels) =
    if l.pending > 0 then l.pending <- l.pending - 1
    else
      let rec go = function
        | P.Lv a :: r -> l.old <- Array.copy a; l.rest <- r
        | D ps :: r -> List.iter (fun p -> l.old.(p) <- not l.old.(p)) ps; l.rest <- r
        | S n :: r -> l.pending <- n - 1; l.rest <- r
        | _ :: r -> go r
        | [] -> l.rest <- []
      in
      go l.rest
  in
  let cycle () =
    List.iter (fun (rs, oname, calls, _) -> List.iter (P.mirror rs oname) (Option.value ~default:[] (Hashtbl.find_opt calls !now))) !twins;
    List.iter (fun (_, _, _, (l : P.levels)) -> advance l) !twins;
    drain_waiting ();
    drain_flows ();
    let levels = P.board_levels lv in
    let outs = I.outputs t in
    let levels = match !world with Some w -> Chip.world_step w outs levels | None -> levels in
    Array.iteri (fun x (o : I.out) -> Hashtbl.replace drv x o.enable; Hashtbl.replace vals x (if o.enable then o.value else levels.(x))) outs;
    I.step t levels
  in
  let evs = ref c.evs and pending = ref 0 in
  (* past the recording's end, while a transaction runs that had ended in
     the recording: the old bench's length cut a slower core transaction
     short (its inputs hold), up to a quarter of the recording more (at
     least 2000 cycles, at most 20000) *)
  let length = List.fold_left (fun n -> function P.Lv _ | D _ -> n + 1 | S k -> n + k | _ -> n) 0 c.evs in
  let extra = ref (min 20000 (max 2000 (length / 4))) in
  (* the old bench's final statuses (the recording's): run on while an
     instance has not reached its own (a recorded "busy" runs on no further) *)
  let want = List.filter_map (function "status" :: i :: "-" :: st when st <> [ "busy" ] -> Some (name i, String.concat " " st) | _ -> None) c.opened in
  let busy () = List.exists (fun (i, st) -> I.status t i = Busy && I.status_now t i <> st) want in
  (* the events up to the next cycle, and that cycle; false at the end *)
  let rec step () =
    if !pending > 0 then (decr pending; cycle (); true)
    else
      match !evs with
      | [] when !extra > 0 && busy () -> decr extra; cycle (); true
      | [] -> false
      | e :: rest -> (
          evs := rest;
          match e with
          | P.Lv a -> lv.old <- Array.copy a; cycle (); true
          | D ps -> List.iter (fun p -> lv.old.(p) <- not lv.old.(p)) ps; cycle (); true
          | S n -> if n > 0 then (pending := n - 1; cycle (); true) else step ()
          | Call a -> apply a; step ()
          | Closed _ ->
              let rec gather acc = function P.Closed (n, ps) :: r -> gather ((n, List.concat_map (fun p -> map.(p)) ps) :: acc) r | r -> (List.rev acc, r) in
              let ns, rest = gather [] (e :: rest) in
              evs := rest;
              if !world = None then world := Some (Chip.world_create ns);
              step ()
          | Peer ->
              (match (!world, Option.bind (List.assoc_opt test E2e_peers.Peers.scenarios) (fun l -> List.nth_opt l !models)) with
              | Some w, Some m ->
                  let lvl n = match Chip.world_net w n with Some i -> w.wlast.(i) | None -> true in
                  let pin n = match Chip.world_net w n with Some i -> let r = ref None in w.drives <- (i, r) :: w.drives; r | None -> invalid_arg ("peer: " ^ n) in
                  w.ticks <- m { E2e_peers.Peers.lvl; pin; outs = (fun () -> w.wouts); time = (fun () -> w.wnow) } :: w.ticks
              | _ -> Tap.notef "model" "no model %d" !models);
              incr models;
              step ()
          | Twin (k, tnets) -> twin k tnets; step ())
  in
  let finish () =
    (* reads still waiting for their transaction's end: read now *)
    Queue.iter (fun (_, f, read) -> if read then f ()) waiting;
    (* the old board test's pops a slower core had no word for yet, popped
       now; a to-host channel the recording never pops, drained (the old
       test's last drain: the recording has only its bench's own pops) *)
    let recorded i ch = List.length (List.filter (function "pop" :: i' :: ch' :: _ -> name i' = i && ch' = ch | _ -> false) c.opened) in
    List.iter
      (fun (bi : Board.inst) ->
        List.iter
          (fun (ch : Jscore.Core.chan) ->
            if ch.to_host then
              let k = recorded bi.name ch.c_name and j = Option.value ~default:0 (Hashtbl.find_opt got (bi.name, ch.c_name)) in
              if k = 0 then ignore (I.final_pops t bi.name ch.c_name)
              else for _ = j + 1 to k do ignore (I.pop t bi.name ch.c_name) done)
          bi.pr.chans)
      b.insts;
    (* the final statuses, as the board test's last reads *)
    List.iter (fun (bi : Board.inst) -> I.record t "status" bi.name "" (I.status_now t bi.name)) b.insts
  in
  { k; t; b; vals; drv; alive = true; step; finish }

(* a kept scenario, every chip *)
let run test =
  let _, scn = P.parse (file test) in
  let now = ref 0 in
  let chips =
    List.concat
      (List.mapi
         (fun k (c : P.chip) ->
           match P.board_of c with
           | Error m -> Tap.notef (Printf.sprintf "chip%d" c.idx) "not run: %s" m; []
           | Ok ((b, name, _) as placed) ->
               let sg = signature c in
               let ms =
                 List.concat_map
                   (fun (oname, _, pins) ->
                     let i = name oname in
                     List.filter_map (fun (p, old) -> let out = List.exists (fun ((q : Jscore.Core.pin), d) -> q.p_name = p && d = `Out) (Board.inst b i).pr.pins in
                     Option.map (fun x -> (({ k; old; x; inst = i; pn = p; out } : member), sg old)) (List.assoc_opt p (Board.inst b i).at)) pins)
                   c.insts
               in
               [ (make_chip ~test ~now scn k c placed, ms) ])
         scn)
  in
  (* the closed nets, by (chip, old pin): a chip's own, and its twins' pins on them *)
  let closed =
    List.concat_map
      (fun (c : P.chip) ->
        List.concat_map
          (function
            | P.Closed (n, ps) -> List.map (fun p -> ((c.idx, p), (c.idx, n))) ps
            | Twin (k, tn) -> List.concat_map (fun (n, ps) -> List.map (fun p -> ((k, p), (c.idx, n))) ps) tn
            | _ -> [])
          c.evs)
      scn
  in
  let idx_of k = (List.nth scn k).P.idx in
  (* the nets: a closed net's members; members with the same moving levels
     (on one chip; on several only with a pin that is not an output among
     them: a wire one chip reads, a bus; two outputs alike are two chips
     doing the same), else a pin alone *)
  let groups = Hashtbl.create 16 and order = ref [] in
  let cross = Hashtbl.create 8 in
  List.iter (fun (_, ms) -> List.iter (fun ((m : member), sg) -> match sg with Some s -> Hashtbl.replace cross s ((m.k, m.out) :: Option.value ~default:[] (Hashtbl.find_opt cross s)) | None -> ()) ms) chips;
  let joined s = let l = Option.value ~default:[] (Hashtbl.find_opt cross s) in List.length (List.sort_uniq compare (List.map fst l)) > 1 && List.exists (fun (_, o) -> not o) l in
  List.iter
    (fun (_, ms) ->
      List.iter
        (fun ((m : member), sg) ->
          let key =
            match (List.assoc_opt (idx_of m.k, m.old) closed, sg) with
            | Some n, _ -> `Closed n
            | None, Some s when joined s -> `Lv (s, -1)
            | None, Some s -> `Lv (s, m.k)
            | None, None -> `Pin (m.k, m.old)
          in
          (match Hashtbl.find_opt groups key with Some l -> Hashtbl.replace groups key (l @ [ m ]) | None -> Hashtbl.replace groups key [ m ]; order := key :: !order))
        ms)
    chips;
  let nets = List.rev_map (fun key -> Hashtbl.find groups key) !order in
  (* the benches: chips joined by a net *)
  let ks = List.map (fun ((c : chip), _) -> c.k) chips in
  let root = Hashtbl.create 8 in
  List.iter (fun k -> Hashtbl.replace root k k) ks;
  let rec find k = let r = Hashtbl.find root k in if r = k then k else find r in
  List.iter (fun (l : member list) -> match l with m :: rest -> List.iter (fun (o : member) -> Hashtbl.replace root (find o.k) (find m.k)) rest | [] -> ()) nets;
  let benches = List.sort_uniq compare (List.map find ks) in
  let built =
    List.map
      (fun r ->
        let cs = List.filter (fun ((c : chip), _) -> find c.k = r) chips |> List.map fst in
        let pos k = let rec go i = function (c : chip) :: rest -> if c.k = k then i else go (i + 1) rest | [] -> 0 in go 0 cs in
        let ns = List.filter (fun (l : member list) -> match l with m :: _ -> find m.k = r | [] -> false) nets in
        let named = List.map (fun (l : member list) -> ((match List.find_map (fun (m : member) -> List.assoc_opt (idx_of m.k, m.old) closed) l with Some (_, n) -> n | None -> stem l), l)) ns in
        let chip_of (l : member list) = match l with m :: _ -> m.k | [] -> -1 in
        (* a name two nets share: on one chip, <instance>.<pin>; on several,
           the first chip's keeps it, the others' get @<chip> *)
        let named =
          List.map
            (fun (n, l) ->
              if List.exists (fun (n', l') -> n' = n && l' != l && chip_of l' = chip_of l) named then ((match l with (m : member) :: _ -> m.inst ^ "." ^ m.pn | [] -> n), l) else (n, l))
            named
        in
        let named =
          List.map
            (fun (n, l) -> if List.exists (fun (n', l') -> n' = n && l' != l && chip_of l' < chip_of l) named then (Printf.sprintf "%s@%d" n (chip_of l), l) else (n, l))
            named
        in
        let bn =
          { Harness.chips = Array.of_list (List.map (fun (c : chip) -> c.t) cs); boards = Array.of_list (List.map (fun (c : chip) -> c.b) cs);
            nets = Array.of_list (List.map (fun (n, l) -> (n, List.sort_uniq compare (List.map (fun (m : member) -> (pos m.k, m.old)) l))) named);
            ext = Array.of_list (List.map (fun _ _ -> None) named); now = 0; edges = Array.make (List.length named) []; last = Array.make (List.length named) None; pre = [] }
        in
        Harness.benches := bn :: !Harness.benches;
        (bn, cs, List.map snd named))
      benches
  in
  let all = List.map fst chips in
  let running () = List.exists (fun (c : chip) -> c.alive) all in
  while running () do
    List.iter (fun (c : chip) -> if c.alive then c.alive <- c.step ()) all;
    if running () then begin
      List.iter
        (fun ((bn : Harness.bench), (cs : chip list), ns) ->
          List.iteri
            (fun i (l : member list) ->
              (* the members on the chips that drive the net now (their
                 drive and line), else every member's line: a chip that
                 drives is the source, not another chip's replayed input *)
              let at (m : member) = List.find_opt (fun (c : chip) -> c.k = m.k) cs in
              let drives (m : member) = match at m with Some c -> Option.value ~default:false (Hashtbl.find_opt c.drv m.x) | None -> false in
              let src = let d = List.filter (fun (m : member) -> List.exists (fun (o : member) -> o.k = m.k && drives o) l) l in if d = [] then l else d in
              let v = List.for_all (fun (m : member) -> match at m with Some c -> Option.value ~default:true (Hashtbl.find_opt c.vals m.x) | None -> true) src in
              (match bn.last.(i) with Some p when p <> v -> bn.edges.(i) <- (bn.now, v) :: bn.edges.(i) | _ -> ());
              bn.last.(i) <- Some v)
            ns;
          bn.now <- bn.now + 1)
        built;
      incr now
    end
  done;
  List.iter (fun (c : chip) -> c.finish ()) all

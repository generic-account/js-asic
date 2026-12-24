(* The line layer's toolkit (docs/verification.md, layer 3b): symbolic
   waveforms over bit-vector positions, adversary constraints, samplers,
   and the obligation runner. Every lemma is

     adversary constraints  /\  not claim      unsat?

   over a bounded run (a fixed number of bits/characters; positions are
   bounded by their width). A wire is not a per-cycle array but a list of
   segments: a start position (an SMT bit-vector, a time in some unit) and
   the level from there on. Levels between segment starts are constant, so
   every question about edges ("the first fall after x") only has to look
   at the segment starts; a per-cycle view ([cycles]) is there for the
   transition-system samplers (filters).

   Time units: a lemma picks one. Cycle-level lemmas use "sampled cycle"
   positions: the cycle in which a pin's synchroniser input takes a level
   (the engine sees it 2 cycles later, interp.ml; the 2 cancels out of
   every read, which is relative to an edge seen the same way). Lemmas
   about real-time margins use [u] units a cycle: an output for pin cycle c
   changes at (c-1)*u + co (clock-to-out co), and the sample for wire(c)
   is taken at c*u - di (input delay di), so with co + di <= u a pin we
   drive is seen with the new level in the cycle it changes (interp's
   convention). *)
open Jsverif
module S = Smt

(* ---------------- Terms ---------------- *)

let counter = ref 0

let fresh ~w pre =
  incr counter;
  S.var (Printf.sprintf "%s~%d" pre !counter) w

let fresh_bit pre = fresh ~w:1 pre
let c ~w n = S.of_int ~width:w n
let width (t : S.t) = t.S.width
let ( +: ) = S.add
let ( -: ) = S.sub
let ( +! ) a n = S.add a (c ~w:(width a) n)
let ( -! ) a n = S.sub a (c ~w:(width a) n)
let ( <: ) = S.ult
let ( <=: ) = S.ule
let ( >: ) a b = S.ult b a
let ( >=: ) a b = S.ule b a
let ( =: ) = S.eq
let ( &&: ) = S.band
let ( ||: ) = S.bor

(* k * x for a constant k >= 0 *)
let mulc k x =
  let w = width x in
  let rec go k i acc = if k = 0 then acc else go (k lsr 1) (i + 1) (if k land 1 = 1 then acc +: S.shl x (c ~w i) else acc) in
  go k 0 (c ~w 0)

let between lo x hi = lo <=: x &&: (x <=: hi)
let max_ a b = S.ite (a <: b) b a
let maj3 a b d = (a &&: b) ||: (a &&: d) ||: (b &&: d)

(* at least half (rounded up) of [l] are 1 *)
let majority l =
  match l with
  | [ x ] -> x
  | [ a; b; d ] -> maj3 a b d
  | _ ->
      let n = List.length l in
      let w = 8 in
      let sum = List.fold_left (fun acc x -> acc +: S.zext x w) (c ~w 0) l in
      c ~w ((n + 1) / 2) <=: sum

(* the bits of a ppm tolerance: floor/ceil of m*(1 -/+ tol) *)
let lo_of m tol_ppm = m * (1_000_000 - tol_ppm) / 1_000_000
let hi_of m tol_ppm = ((m * (1_000_000 + tol_ppm)) + 999_999) / 1_000_000
let pct ppm = Printf.sprintf "%g%%" (float_of_int ppm /. 10_000.)

(* ---------------- Waveforms ---------------- *)

(* [segs]: (start, level) in time order (a later one with the same start
   wins); [init] the level before the first; [glitches]: [start, end)
   intervals where the level is inverted. *)
(* A signal: its level at any place, and every place it can change (it is
   constant between them). Built from segments, or by filtering one. *)
type wave = { level : S.t -> S.t; cands : S.t list }

let wave ?(glitches = []) init segs =
  let level x =
    let base = List.fold_left (fun acc (s, l) -> S.ite (s <=: x) l acc) init segs in
    S.xor base (S.ors (List.map (fun (a, b) -> (a <=: x) &&: (x <: b)) glitches))
  in
  { level; cands = List.map fst segs @ List.concat_map (fun (a, b) -> [ a; b ]) glitches }

let level_at wv x = wv.level x
let candidates wv = wv.cands

(* a majority-of-[n] filter (as a pad filter would be: the output in
   cycle x is the majority of the input in x-n+1 .. x); it changes only
   within n-1 cycles after a change of its input *)
let filtered ~n wv =
  if n <= 1 then wv
  else { level = (fun x -> majority (List.init n (fun i -> wv.level (x -! i)))); cands = List.concat_map (fun x -> List.init n (fun i -> x +! i)) wv.cands }

let changes_at wv x = S.neq (level_at wv x) (level_at wv (x -! 1))

(* the first candidate x > after (or >= with [~incl]) where [pred x];
   found, and the place *)
let first_where ?(incl = false) wv ~after pred =
  List.fold_left
    (fun (found, best) x ->
      let ok = (if incl then after <=: x else after <: x) &&: pred x in
      let take = ok &&: (S.bnot found ||: (x <: best)) in
      (found ||: ok, S.ite take x best))
    (S.fls, after) (candidates wv)

(* the first rise/fall strictly after [after] *)
let first_edge wv ~rise ~after =
  first_where wv ~after (fun x -> (level_at wv x =: S.of_bool rise) &&: (level_at wv (x -! 1) =: S.of_bool (not rise)))

(* the first time >= [from] with level [lvl] (continuous time) *)
let first_level wv lvl ~from =
  let here = level_at wv from =: lvl in
  let found, x = first_where wv ~after:from (fun x -> level_at wv x =: lvl) in
  (here ||: found, S.ite here from x)

(* no change in (a, b] *)
let stable wv a b = S.ands (List.map (fun x -> S.bnot ((a <: x) &&: (x <=: b) &&: changes_at wv x)) (candidates wv))

(* an asynchronous sample at instant [x]: a change in the aperture
   (x - win, x] may resolve either way (metastability) *)
let sample ?(win = 0) wv x = if win = 0 then level_at wv x else S.ite (stable wv (x -! win) x) (level_at wv x) (fresh_bit "meta")

(* the sample index P of an asynchronous edge at instant [t]: P*u - di is
   the first sample instant >= t, or the one after it if that was within
   the aperture [win]. Gives P and its constraint. *)
let capture ~u ~di ?(win = 0) t =
  let p = fresh ~w:(width t) "cap" in
  let s = mulc u p -: di in
  (p, (s >=: t) &&: (s <: t +! (u + win)) &&: (mulc u p >=: di))

(* the wave as one 1-bit term per cycle 0 .. h-1 *)
let cycles wv ~w h = Array.init h (fun t -> level_at wv (c ~w t))

(* ---------------- Transmitters (adversaries) ---------------- *)

(* A character transmitter on a period line (UART-like): characters of
   bits, each char's bit boundaries I_0 .. I_n (I_n: the end of the last
   bit) spaced like a clock of period p*(1 +/- tol) (every pair: I_b - I_a
   within floor/ceil of (b-a)*p*(1 -/+ tol), which every fixed-rate
   transmitter quantised to cycles satisfies); the edges at A_k within
   [jitter] of I_k (k < n; synchroniser metastability is 1); a char starts
   at least [idle_min] after the last one's end (any idle, up to
   [idle_max] if given); every edge in [start_min, max_pos]. *)
(* x_i < x_j for every i < j: implied by a chain x_0 < x_1 < ..., but bit-
   blasted solvers do not see transitivity; stating every pair makes "which
   segment holds at x" nearly propositional *)
let order xs =
  let a = Array.of_list xs in
  let r = ref [] in
  Array.iteri (fun i x -> Array.iteri (fun j y -> if i < j then r := (x <: y) :: !r) a) a;
  S.ands !r

type period_adv = { p : int; tol_ppm : int; jitter : int; idle_min : int; idle_max : int option; start_min : int; start_max : int option; max_pos : int }

(* [edges]: per char, its bits' edges A_k; [ideal]: I_0 .. I_n *)
type tx = { wsegs : (S.t * S.t) list; edges : S.t list list; ideal : S.t list list; cs : S.t }

let period_tx ~w (a : period_adv) (chars : S.t list list) =
  let cs = ref [] in
  let add x = cs := x :: !cs in
  let prev_end = ref None in
  let edges =
    List.mapi
      (fun ci bits ->
        let n = List.length bits in
        let i = Array.init (n + 1) (fun k -> fresh ~w (Printf.sprintf "I%d_%d" ci k)) in
        let e = Array.init n (fun k -> fresh ~w (Printf.sprintf "A%d_%d" ci k)) in
        for x = 0 to n do
          for y = x + 1 to n do
            let m = (y - x) * a.p in
            add (between (i.(x) +! lo_of m a.tol_ppm) i.(y) (i.(x) +! hi_of m a.tol_ppm))
          done
        done;
        Array.iteri
          (fun k ek ->
            add ((ek +! a.jitter) >=: i.(k));
            add (ek <=: (i.(k) +! a.jitter));
            add (ek <=: c ~w a.max_pos);
            if k > 0 then add (ek >: e.(k - 1)))
          e;
        add (i.(n) <=: c ~w a.max_pos);
        (match !prev_end with
        | None ->
            add (e.(0) >=: c ~w a.start_min);
            add (i.(0) >=: c ~w a.start_min);
            Option.iter (fun m -> add (i.(0) <=: c ~w m)) a.start_max
        | Some (pi, pe) ->
            add (i.(0) >=: (pi +! a.idle_min));
            add (e.(0) >: pe);
            Option.iter (fun m -> add (i.(0) <=: (pi +! m))) a.idle_max);
        prev_end := Some (i.(n), e.(n - 1));
        (Array.to_list e, i))
      chars
  in
  let segs = List.concat (List.map2 (fun (e, _) bits -> List.combine e bits) edges chars) in
  { wsegs = segs; edges = List.map fst edges; ideal = List.map (fun (_, i) -> Array.to_list i) edges; cs = S.ands (order (List.map fst segs) :: !cs) }

(* positions of [n] cycles need this many bits, with room for sums *)
let width_for n =
  let rec go b = if 1 lsl b > n then b else go (b + 1) in
  go 1 + 1

(* ---------------- Samplers (the DSL side) ---------------- *)

(* A [period] receive of [chars] chars of [n] bits (proto.mli: Timings
   period, Due: "its reader must be waiting for its fall"; interp.ml
   period_bit): wait for the start bit's fall (an edge strictly after the
   last read), then read bit k at fall + k*p + sample. Positions in sampled
   cycles: the engine's view is 2 cycles later for the fall and the reads
   alike. Gives per char (found, fall, reads). *)
let period_rx ~p ~sample ~n ~chars wv ~from =
  let rec go k from =
    if k = 0 then []
    else
      let found, f = first_edge wv ~rise:false ~after:from in
      let pts = List.init n (fun b -> f +! ((b * p) + sample)) in
      let reads = List.map (level_at wv) pts in
      (found, f, reads, pts) :: go (k - 1) (List.nth pts (n - 1))
  in
  go chars from

(* The same receiver as a transition system over per-cycle levels xs.(t)
   (cycle t, sampled): state = hunting, the fall's cycle, the char index;
   unrolled over the horizon inside SMT. Also gives, per cycle, whether
   the receiver looks at that cycle's level (a hunt compares t and t-1).
   Reads never taken in the horizon stay unconstrained. *)
let period_rx_cycles ~p ~sample ~n ~chars ~w (xs : S.t array) =
  let h = Array.length xs in
  let hunting = ref S.tru and f = ref (c ~w 0) and ch = ref (c ~w:4 0) in
  let reads = Array.init chars (fun j -> Array.init n (fun k -> fresh_bit (Printf.sprintf "unread%d_%d" j k))) in
  let found = Array.make chars S.fls in
  let looks = Array.make h S.fls in
  for t = 1 to h - 1 do
    let x = xs.(t) and xp = xs.(t - 1) in
    let fall = !hunting &&: S.bnot x &&: xp in
    let tt = c ~w t in
    let hits = List.init n (fun k -> S.bnot !hunting &&: (tt =: (!f +! ((k * p) + sample)))) in
    List.iteri (fun k hit -> for j = 0 to chars - 1 do reads.(j).(k) <- S.ite (hit &&: (!ch =: c ~w:4 j)) x reads.(j).(k) done) hits;
    for j = 0 to chars - 1 do
      found.(j) <- found.(j) ||: (fall &&: (!ch =: c ~w:4 j))
    done;
    looks.(t) <- looks.(t) ||: !hunting ||: S.ors hits;
    looks.(t - 1) <- looks.(t - 1) ||: !hunting;
    let stop = List.nth hits (n - 1) in
    f := S.ite fall tt !f;
    ch := S.ite stop (!ch +! 1) !ch;
    hunting := S.ite fall S.fls (S.ite stop S.tru !hunting)
  done;
  (Array.to_list found, Array.to_list (Array.map Array.to_list reads), looks)

(* ---------------- Standard receivers ---------------- *)

(* A UART receiver as the 16550 family builds it (16x oversampling): on
   a tick that sees the line low while hunting it starts; bit k is the
   majority of ticks 16k+7, +8, +9 from there; it hunts again after the
   stop bit's ninth tick. Continuous time: ticks every [q] (an SMT term,
   the receiver's own clock), the first tick at or after the low begins
   is anywhere in [low, low + q) (any phase), or a tick later
   ([meta]: the synchroniser missed it). Synchroniser latency delays the
   detection and the samples alike, so it cancels. *)
type uart16 = { found : S.t; low : S.t; tick0 : S.t; reads : S.t list; ticks : (S.t * S.t * S.t) list; rehunt : S.t }

let uart16_rx ?(meta = 0) ?from ~q ~n ~chars wv =
  let cs = ref [] in
  let rec go k from =
    if k = 0 then []
    else
      let found, low = first_level wv S.fls ~from in
      let d = fresh ~w:(width q) "tick0" in
      cs := (low <=: d &&: (d <: (low +: mulc (1 + meta) q))) :: !cs;
      let tick t = d +: mulc t q in
      let ticks = List.init n (fun b -> (tick ((16 * b) + 7), tick ((16 * b) + 8), tick ((16 * b) + 9))) in
      let reads = List.map (fun (a, b, x) -> maj3 (level_at wv a) (level_at wv b) (level_at wv x)) ticks in
      let rehunt = tick ((16 * (n - 1)) + 9) in
      { found; low; tick0 = d; reads; ticks; rehunt } :: go (k - 1) rehunt
  in
  let r = go chars (match from with Some f -> f | None -> c ~w:(width q) 0) in
  (r, S.ands !cs)

(* ---------------- Obligations ---------------- *)

let solver () = match Sys.getenv_opt "JS_SMT" with Some s when s <> "" -> s | _ -> "bitwuzla"

(* [steps]: intermediate claims, proved in order, each under [assume] and
   the steps before it, then [goal] under all of them (so assume => goal;
   the steps only cut the solver's work). [show ev] prints a model, with
   [ev : S.t -> int]. *)
type problem = { assume : S.t; steps : S.t list; goal : S.t; show : (S.t -> int) -> string }

let problem ?(steps = []) assume goal show = { assume; steps; goal; show }
let ev_of m t = match S.to_int (S.eval (S.env_of m) t) with Some v -> v | None -> -1
let bits_str ev l = String.concat "" (List.map (fun b -> string_of_int (ev b)) l)
let ints_str ev l = String.concat "," (List.map (fun x -> string_of_int (ev x)) l)

(* Unsat if assume => every step and the goal; else the first that fails
   (Sat: a counterexample to it under the steps before) *)
let debug = Sys.getenv_opt "JS_LINES_DEBUG" <> None

let run_check s pb =
  let rec go i known = function
    | [] -> S.Solver.Unsat
    | x :: rest -> (
        let t0 = Unix.gettimeofday () in
        let r = S.Solver.check s (pb.assume &&: known &&: S.bnot x) in
        if debug then Printf.eprintf "    step %d: %.2fs\n%!" i (Unix.gettimeofday () -. t0);
        match r with S.Solver.Unsat -> go (i + 1) (known &&: x) rest | r -> r)
  in
  go 0 S.tru (pb.steps @ [ pb.goal ])

let report ~subject ~claim ~bound status time : Report.t = { layer = "spec/line"; subject; claim; bound = bound ^ " [" ^ solver () ^ "]"; status; time }

(* assume => goal for every assignment *)
let prove ~subject ~claim ~bound (mk : unit -> problem) =
  let (st : Report.status), time =
    Report.time (fun () ->
        let pb = mk () in
        let s = S.Solver.create ~name:(solver ()) () in
        let r = match run_check s pb with S.Solver.Unsat -> Report.Proved | Sat m -> Refuted (pb.show (ev_of m)) | Unknown x -> Unknown x in
        S.Solver.close s;
        r)
  in
  report ~subject ~claim ~bound st time

(* teeth: the claim must fail here (a counterexample exists) *)
let teeth ~subject ~claim ~bound (mk : unit -> problem) =
  let (st : Report.status), time =
    Report.time (fun () ->
        (* the goal itself: a counterexample to a step need not be one to it *)
        let pb = { (mk ()) with steps = [] } in
        let s = S.Solver.create ~name:(solver ()) () in
        let r =
          match run_check s pb with
          | S.Solver.Sat m ->
              Printf.eprintf "  [cex] %s: %s\n    %s\n%!" subject claim (pb.show (ev_of m));
              Report.Proved
          | Unsat -> Refuted "no counterexample: the lemma has no teeth here"
          | Unknown x -> Unknown x
        in
        S.Solver.close s;
        r)
  in
  report ~subject ~claim ~bound st time

(* The largest v in lo..hi (step) where [mk v] proves, for a claim
   monotone in v (holds up to some v, fails beyond): gives the proof at v
   and the teeth at v + step as two obligations. [name v]: the parameter. *)
let boundary ?teeth_with ~subject ~claim ~bound ~lo ~hi ~step ~(name : int -> string) (mk : int -> problem) =
  (* the teeth may use another problem (e.g. a direct BMC where a failed
     induction step's postcondition is only sufficient) *)
  let teeth_mk, teeth_note = match teeth_with with Some (f, note) -> (f, note) | None -> (mk, "") in
  let holds = Hashtbl.create 8 in
  let t0 = Unix.gettimeofday () in
  let check v =
    match Hashtbl.find_opt holds v with
    | Some r -> r
    | None ->
        let s = S.Solver.create ~name:(solver ()) () in
        let r = match run_check s (mk v) with S.Solver.Unsat -> `Holds | Sat _ -> `Fails | Unknown x -> `Unknown x in
        S.Solver.close s;
        Hashtbl.replace holds v r;
        r
  in
  (* bisect on the grid *)
  let rec go a b =
    (* invariant: a holds, b fails *)
    if b - a <= step then (a, b)
    else
      let m = a + ((b - a) / step / 2 * step) in
      match check m with `Holds -> go m b | _ -> go a m
  in
  let time () = Unix.gettimeofday () -. t0 in
  match (check lo, check hi) with
  | `Holds, `Holds -> [ report ~subject ~claim:(claim ^ ": holds up to the search's top " ^ name hi) ~bound Proved (time ()) ]
  | `Holds, _ ->
      let a, b = go lo hi in
      let t = time () in
      let r = prove ~subject ~claim:(claim ^ " at " ^ name a ^ " (the limit)") ~bound (fun () -> mk a) in
      [ { r with time = r.time +. t };
        teeth ~subject ~claim:("teeth: fails at " ^ name b ^ teeth_note) ~bound (fun () -> teeth_mk b) ]
  | _ -> [ report ~subject ~claim:(claim ^ ": fails already at " ^ name lo) ~bound (Refuted "boundary search: the lowest value fails") (time ()) ]

(* Line lemmas for a [period] line, on dsl/examples/uart.ml (8E1, LSB
   first, p = baud_divisor >= 16, read at p/2 after the change; the reader
   waits for each start bit's fall and resyncs to it).
   - rx: every waveform a UART transmitter within the tolerance makes,
     sampled where the DSL reads (Line_kit.period_rx), gives exactly the
     sent start/data/parity/stop bits;
   - tx: our waveform (an edge exactly every p cycles from the start bit,
     any idle between characters) is decoded by a 16550-style receiver
     (16x oversampling, majority of 3, any clock phase, clock within
     +/- tol) as exactly our bits;
   - glitches (per-cycle transition-system receiver, Line_kit.
     period_rx_cycles): a 1-cycle glitch at a read point or in the hunt
     for a start bit breaks rx (the engine has no pad filter); away from
     every cycle the receiver looks at, or behind a majority filter of
     width W against glitches of at most (W-1)/2 cycles, rx holds. *)
open Line_kit
module S = Jsverif.Smt

let pf = Printf.sprintf

(* start, 8 data LSB first, even parity, stop *)
let char_bits d = (S.fls :: d) @ [ List.fold_left S.xor S.fls d; S.tru ]
let data ~chars = List.init chars (fun j -> List.init 8 (fun i -> fresh_bit (pf "d%d_%d" j i)))
let n_bits = 11

(* ---------------- rx ---------------- *)

(* proof steps (Line_kit.problem): per char, the receiver finds the start
   bit's own fall, then every read lies inside its bit (the stop bit's
   before the next start) *)
let timing_steps rx edges =
  let rec go = function
    | [] -> []
    | ((found, f, _, pts), e) :: rest ->
        let next = match rest with (_, e') :: _ -> Some (List.hd e') | [] -> None in
        let inside =
          List.concat
            (List.mapi
               (fun k pt ->
                 let upper = if k < n_bits - 1 then [ pt <: List.nth e (k + 1) ] else match next with Some x -> [ pt <: x ] | None -> [] in
                 (List.nth e k <=: pt) :: upper)
               pts)
        in
        (found :: (f =: List.hd e) :: inside) @ go rest
  in
  go (List.combine rx edges)

(* [Step]: one character; the receiver hunts from any point h before its
   start fall at which the line idles (as after the previous character's
   stop-bit read, or at the start); the claim adds that the stop bit's
   read comes before the next start can fall (I_11 - jitter), where the
   line still idles: the precondition for the next character, so by
   induction every character of any stream is read right.
   [Bmc n]: n back-to-back characters from the start, any idle between
   (a direct check of the same thing). *)
type mode = Step | Bmc of int

(* [sample]: where the receiver reads a bit, from the start's fall (the
   old DSL's read_point by default; the core's from Port_spec, line_core.ml) *)
let rx_problem ?sample ~p ~tol_ppm ~jitter ~mode () =
  let sample = match sample with Some s -> s | None -> Protodsl.Ir.read_point Nrz p in
  let chars = match mode with Step -> 1 | Bmc n -> n in
  let start_max = 4 * p in
  let span = start_max + (chars * (hi_of (12 * p) tol_ppm + jitter + 2)) in
  let w = width_for (match mode with Step -> span | Bmc _ -> 2 * span) in
  let bits = List.map char_bits (data ~chars) in
  (* positions are relative: the receiver only compares them, so the
     first start is WLOG within 4p of 0; with Bmc, idle is anything up to
     the width *)
  let adv = { p; tol_ppm; jitter; idle_min = 0; idle_max = None; start_min = 2; start_max = Some start_max; max_pos = (1 lsl (w - 1)) - (12 * p) } in
  let tx = period_tx ~w adv bits in
  let segs, edges, cs = (tx.wsegs, tx.edges, tx.cs) in
  let wv = wave S.tru segs in
  let h = fresh ~w "hunt" in
  let from, cs = match mode with Step -> (h, cs &&: (h <: List.hd (List.hd edges))) | Bmc _ -> (c ~w 0, cs) in
  let rx = period_rx ~p ~sample ~n:n_bits ~chars wv ~from in
  let post =
    match mode with
    | Step ->
        let _, _, _, pts = List.hd rx in
        [ List.nth pts (n_bits - 1) +! jitter <: List.nth (List.hd tx.ideal) n_bits ]
    | Bmc _ -> []
  in
  let goal = S.ands (post @ List.map2 (fun (found, _, reads, _) b -> S.ands (found :: List.map2 S.eq reads b)) rx bits) in
  let show ev =
    String.concat "; "
      (List.map2
         (fun ((found, f, reads, pts), e) b ->
           pf "sent %s read %s (found %d, fall %d, reads at %s; edges %s)" (bits_str ev b) (bits_str ev reads) (ev found) (ev f) (ints_str ev pts) (ints_str ev e))
         (List.combine rx edges) bits)
  in
  problem ~steps:(timing_steps rx edges) cs goal show

let rx_bound ?sample ~p ~tol_ppm ~jitter ~mode () =
  pf "p=%d s=%d tol=+/-%s jit=%d, %s" p (match sample with Some s -> s | None -> p / 2) (pct tol_ppm) jitter
    (match mode with Step -> "any chars (induction)" | Bmc n -> pf "%d chars, any idle" n)

let rx_claim = function Step -> "every char's sampled bits = sent; stop read < next fall" | Bmc _ -> "sampled start/data/parity/stop = sent bits"

let rx ?(subject = "uart rx") ?sample ~p ~tol_ppm ~jitter ~mode () = prove ~subject ~claim:(rx_claim mode) ~bound:(rx_bound ?sample ~p ~tol_ppm ~jitter ~mode ()) (rx_problem ?sample ~p ~tol_ppm ~jitter ~mode)

let rx_limit ?(subject = "uart rx") ?sample ~p ~jitter ~mode () =
  boundary ~subject ~claim:"tolerance" ~bound:(rx_bound ?sample ~p ~tol_ppm:0 ~jitter ~mode () ^ " (tol searched)") ~lo:0 ~hi:100_000 ~step:1_000
    ~teeth_with:((fun tol_ppm -> rx_problem ?sample ~p ~tol_ppm ~jitter ~mode:(Bmc 2) ()), " (2 chars misread)")
    ~name:(fun v -> "+/-" ^ pct v)
    (fun tol_ppm -> rx_problem ?sample ~p ~tol_ppm ~jitter ~mode ())

(* ---------------- tx ---------------- *)

(* time unit: 1/k cycle; the receiver's tick q = k*p/16 * (1 +/- tol) *)
(* Our side (proto.mli: period, "A [chars] start bit is never due for its
   sender (tx idles until it is ready)"; interp.ml period_bit): a char's
   bit k changes exactly at T + k*p, T at least 11p after the last T (the
   stop bit lasts a whole bit). Real time in 1/k cycle: our edges are on
   the clock, the receiver's ticks are not.
   [Step]: one char at T = 1 cycle (the receiver's clock phase is free, so
   WLOG), the receiver hunting from any instant H before its start; claim
   adds that it hunts again within the stop bit, before our next start can
   fall: the precondition for the next char (induction on chars).
   [Bmc n]: n chars from the start, any idle up to 4096 cycles. *)
let tx_problem ~p ~tol_ppm ~meta ~mode () =
  let chars = match mode with Step -> 1 | Bmc n -> n in
  let k = 1000 in
  let w = width_for (k * ((chars * ((12 * p) + 4096)) + 2)) in
  let bits = List.map char_bits (data ~chars) in
  let cs = ref [] in
  (* starts in real time; a later one anywhere from 11p on (also between
     cycles: more than our clock does, which is sound) *)
  let starts = List.init chars (fun j -> if j = 0 then c ~w k else fresh ~w (pf "T%d" j)) in
  List.iteri
    (fun j t -> if j > 0 then (let pt = List.nth starts (j - 1) in cs := between (pt +! (n_bits * p * k)) t (pt +! (((n_bits * p) + 4096) * k)) :: !cs))
    starts;
  let at t i = t +! (i * p * k) in
  let segs = List.concat (List.map2 (fun t b -> List.mapi (fun i l -> (at t i, l)) b) starts bits) in
  cs := order (List.map fst segs) :: !cs;
  let wv = wave S.tru segs in
  let qn = k * p / 16 in
  let q = fresh ~w "q" in
  cs := between (c ~w (lo_of qn tol_ppm)) q (c ~w (hi_of qn tol_ppm)) :: !cs;
  let h = fresh ~w "hunt" in
  let from = match mode with Step -> cs := (h <=: at (List.hd starts) 0) :: !cs; Some h | Bmc _ -> None in
  let rx, rcs = uart16_rx ~meta ?from ~q ~n:n_bits ~chars wv in
  let inside t i x = (at t i <=: x) &&: (x <: at t (i + 1)) in
  (* steps: the start's own low found; for every bit, the middle tick and
     one beside it inside the bit (exactly what the majority needs) *)
  let steps =
    List.concat
      (List.map2
         (fun (r : uart16) t ->
           r.found :: (r.low =: at t 0) :: List.mapi (fun i (a, b, x) -> inside t i b &&: (inside t i a ||: inside t i x)) r.ticks)
         rx starts)
  in
  let post =
    match mode with
    | Step ->
        let r = List.hd rx and t = List.hd starts in
        [ at t (n_bits - 1) <=: r.rehunt; r.rehunt <=: at t n_bits ]
    | Bmc _ -> []
  in
  let goal = S.ands (post @ List.map2 (fun (r : uart16) b -> S.ands (r.found :: List.map2 S.eq r.reads b)) rx bits) in
  let show ev =
    pf "q=%d/%d cycles; " (ev q) k
    ^ String.concat "; "
        (List.map2
           (fun ((r : uart16), t) b -> pf "sent %s at %d decoded %s (found %d, first tick %d, rehunt %d; times in 1/%d cycle)" (bits_str ev b) (ev t) (bits_str ev r.reads) (ev r.found) (ev r.tick0) (ev r.rehunt) k)
           (List.combine rx starts) bits)
  in
  problem ~steps (S.ands (rcs :: !cs)) goal show

let tx_bound ~p ~tol_ppm ~meta ~mode =
  pf "p=%d rx 16x maj3 tol=+/-%s meta=%d, %s" p (pct tol_ppm) meta (match mode with Step -> "any chars (induction)" | Bmc n -> pf "%d chars" n)

let tx ~p ~tol_ppm ~meta ~mode =
  prove ~subject:"uart tx" ~claim:"16550-style receiver decodes exactly our bits" ~bound:(tx_bound ~p ~tol_ppm ~meta ~mode) (tx_problem ~p ~tol_ppm ~meta ~mode)

let tx_limit ~p ~meta ~mode =
  boundary ~subject:"uart tx" ~claim:"16550-style rx, tolerance" ~bound:(tx_bound ~p ~tol_ppm:0 ~meta ~mode ^ " (tol searched)") ~lo:0 ~hi:100_000 ~step:1_000
    ~name:(fun v -> "+/-" ^ pct v)
    (* beyond it a slow receiver still waits in our stop bit when the next
       start falls; it starts late (it hunts a low level), and back to
       back the lateness adds up char by char: 2 chars still decode at
       +/-3% (a 205 s BMC), so the teeth are the induction step's *)
    ~teeth_with:((fun tol_ppm -> tx_problem ~p ~tol_ppm ~meta ~mode ()), " (rx in stop at next start)")
    (fun tol_ppm -> tx_problem ~p ~tol_ppm ~meta ~mode ())

(* ---------------- glitches ---------------- *)

type where = Anywhere | Avoid_reads | In_data | In_idle

(* A cross-check of the two DSL samplers: the per-cycle transition system
   (Line_kit.period_rx_cycles, unrolled over every cycle) and the
   positional one (Line_kit.period_rx) read the same from one char from
   idle (equivalence, so it holds beyond the tolerance too) *)
let cycle_problem ~p ~tol_ppm ~jitter () =
  let start_max = p in
  let h = start_max + hi_of (n_bits * p) tol_ppm + jitter + p + 8 in
  let w = width_for (h + (12 * p)) in
  let bits = [ char_bits (List.hd (data ~chars:1)) ] in
  let adv = { p; tol_ppm; jitter; idle_min = 0; idle_max = None; start_min = 2; start_max = Some start_max; max_pos = h - p - 2 } in
  let tx = period_tx ~w adv bits in
  let wv = wave S.tru tx.wsegs in
  let found, reads, _ = period_rx_cycles ~p ~sample:(Protodsl.Ir.read_point Nrz p) ~n:n_bits ~chars:1 ~w (cycles wv ~w h) in
  let pfound, _, preads, _ = List.hd (period_rx ~p ~sample:(Protodsl.Ir.read_point Nrz p) ~n:n_bits ~chars:1 wv ~from:(c ~w 0)) in
  let goal = S.ands ((List.hd found =: pfound) :: List.map2 S.eq (List.hd reads) preads) in
  let show ev = pf "sent %s per-cycle read %s positional %s (edges %s)" (bits_str ev (List.hd bits)) (bits_str ev (List.hd reads)) (bits_str ev preads) (ints_str ev (List.hd tx.edges)) in
  (problem tx.cs goal show, h)

(* Glitches: [ng] pulses of 1 to [gmax] cycles of the other level, at
   least the filter's width apart, on the wire of one char's window (the
   induction step, as rx Step: the receiver hunts from any h in the idle
   before the start). [fw] > 1: a majority-of-fw pad filter in front of
   the receiver (hypothetical: the engine has none). [where]: anywhere;
   off every place the receiver looks (the hunt [h, fall] and the reads);
   inside the data bits; in the idle before the start. *)
let glitch_problem ~p ~tol_ppm ~jitter ~filter:fw ~glitches:(ng, gmax) ~where () =
  let start_max = 4 * p in
  let span = start_max + hi_of (12 * p) tol_ppm + jitter + (2 * fw) + gmax + 4 in
  let w = width_for (span + (12 * p)) in
  let bits = [ char_bits (List.hd (data ~chars:1)) ] in
  let adv = { p; tol_ppm; jitter; idle_min = 0; idle_max = None; start_min = (2 * fw) + gmax + 4; start_max = Some start_max; max_pos = span } in
  let tx = period_tx ~w adv bits in
  let e = List.hd tx.edges and ideal = List.hd tx.ideal in
  let cs = ref [ tx.cs ] in
  let h = fresh ~w "hunt" in
  cs := (c ~w fw <=: h &&: (h <: List.hd e)) :: !cs;
  let gl =
    List.init ng (fun i ->
        let a = fresh ~w (pf "g%d" i) and len = fresh ~w (pf "glen%d" i) in
        cs := between (c ~w 1) len (c ~w gmax) :: between (c ~w fw) a (c ~w span) :: !cs;
        (a, a +: len))
  in
  List.iteri (fun i (a, _) -> if i > 0 then cs := (a >=: (snd (List.nth gl (i - 1)) +! max 1 fw)) :: !cs) gl;
  let sg = filtered ~n:fw (wave ~glitches:gl S.tru tx.wsegs) in
  let found, f, reads, pts = List.hd (period_rx ~p ~sample:(Protodsl.Ir.read_point Nrz p) ~n:n_bits ~chars:1 sg ~from:h) in
  (match where with
  | Anywhere -> ()
  | Avoid_reads ->
      List.iter
        (fun (a, b) ->
          cs := ((b <=: h) ||: (a >: f)) :: !cs;
          List.iter (fun s -> cs := S.bnot ((a <=: s) &&: (s <: b)) :: !cs) pts)
        gl
  | In_data -> List.iter (fun (a, b) -> cs := ((a >=: List.nth e 1) &&: (b <=: List.nth e 10)) :: !cs) gl
  | In_idle -> List.iter (fun (a, b) -> cs := ((a >: h) &&: (b <: List.hd e)) :: !cs) gl);
  (* the next start falls at I_11 - jitter or later, and comes out of the
     filter (fw-1)/2 later, or up to gmax earlier with a glitch before it *)
  let g = if fw > 1 then gmax else 0 in
  let post = List.nth pts (n_bits - 1) +! (jitter + g) <: List.nth ideal n_bits +! ((fw - 1) / 2) in
  let goal = S.ands (post :: found :: List.map2 S.eq reads (List.hd bits)) in
  let show ev =
    pf "glitches %s; hunt from %d; sent %s read %s (found %d, fall %d, reads at %s; edges %s)"
      (String.concat "," (List.map (fun (a, b) -> pf "[%d,%d)" (ev a) (ev b)) gl))
      (ev h) (bits_str ev (List.hd bits)) (bits_str ev reads) (ev found) (ev f) (ints_str ev pts) (ints_str ev e)
  in
  problem (S.ands !cs) goal show

let glitch_bound ~p ~tol_ppm ~jitter ~fw ~ng ~gmax =
  pf "p=%d tol=+/-%s jit=%d %s, %d glitch%s<=%dcyc/char" p (pct tol_ppm) jitter (if fw > 1 then pf "maj%d" fw else "no filter") ng (if ng > 1 then "es" else "") gmax

let glitch kind ~claim ~p ~tol_ppm ~jitter ~fw ~ng ~gmax ~where =
  let mk = glitch_problem ~p ~tol_ppm ~jitter ~filter:fw ~glitches:(ng, gmax) ~where in
  let bound = glitch_bound ~p ~tol_ppm ~jitter ~fw ~ng ~gmax in
  match kind with `Prove -> prove ~subject:"uart rx glitch" ~claim ~bound mk | `Teeth -> teeth ~subject:"uart rx glitch" ~claim ~bound mk

let glitch_limit ~claim ~p ~jitter ~fw ~ng ~gmax =
  boundary ~subject:"uart rx glitch" ~claim ~bound:(glitch_bound ~p ~tol_ppm:0 ~jitter ~fw ~ng ~gmax ^ " (tol searched)") ~lo:0 ~hi:60_000 ~step:1_000
    ~name:(fun v -> "+/-" ^ pct v)
    (fun tol_ppm -> glitch_problem ~p ~tol_ppm ~jitter ~filter:fw ~glitches:(ng, gmax) ~where:Anywhere ())

let cycle_check ~p ~tol_ppm ~jitter =
  let h = ref 0 in
  let r = prove ~subject:"uart rx" ~claim:"per-cycle and positional samplers agree" ~bound:"" (fun () -> let pb, hh = cycle_problem ~p ~tol_ppm ~jitter () in h := hh; pb) in
  { r with bound = pf "p=%d tol=+/-%s jit=%d, 1 char, %d cycles unrolled" p (pct tol_ppm) jitter !h ^ r.bound }

(* ---------------- all ---------------- *)

let all () : (string * (unit -> Jsverif.Report.t list)) list =
  let one f () = [ f () ] in
  [ ("rx", one (fun () -> rx ~p:16 ~tol_ppm:20_000 ~jitter:1 ~mode:Step ()));
    ("rxbmc", one (fun () -> rx ~p:16 ~tol_ppm:20_000 ~jitter:1 ~mode:(Bmc 2) ()));
    ("rx64", one (fun () -> rx ~p:64 ~tol_ppm:20_000 ~jitter:1 ~mode:Step ()));
    ("rxlim", fun () -> rx_limit ~p:16 ~jitter:1 ~mode:Step ());
    ("rxlim64", fun () -> rx_limit ~p:64 ~jitter:1 ~mode:Step ());
    ("tx", one (fun () -> tx ~p:16 ~tol_ppm:20_000 ~meta:1 ~mode:Step));
    ("txbmc", one (fun () -> tx ~p:16 ~tol_ppm:20_000 ~meta:1 ~mode:(Bmc 2)));
    ("tx64", one (fun () -> tx ~p:64 ~tol_ppm:20_000 ~meta:1 ~mode:Step));
    ("txlim", fun () -> tx_limit ~p:16 ~meta:1 ~mode:Step);
    ("cyc", one (fun () -> cycle_check ~p:16 ~tol_ppm:20_000 ~jitter:1));
    ("g1", one (fun () -> glitch `Teeth ~claim:"finding: 1-cycle glitch in a char flips a read bit" ~p:16 ~tol_ppm:0 ~jitter:0 ~fw:1 ~ng:1 ~gmax:1 ~where:In_data));
    ("g2", one (fun () -> glitch `Teeth ~claim:"finding: 1-cycle glitch in idle = false start" ~p:16 ~tol_ppm:0 ~jitter:0 ~fw:1 ~ng:1 ~gmax:1 ~where:In_idle));
    ("g3", one (fun () -> glitch `Prove ~claim:"no filter: glitches off every place rx looks" ~p:16 ~tol_ppm:20_000 ~jitter:1 ~fw:1 ~ng:2 ~gmax:4 ~where:Avoid_reads));
    ("g4", fun () -> glitch_limit ~claim:"maj3 pad filter, 1-cyc glitches anywhere: tol" ~p:16 ~jitter:1 ~fw:3 ~ng:2 ~gmax:1);
    ("g5", one (fun () -> glitch `Teeth ~claim:"teeth: maj3 filter, a 2-cycle glitch breaks rx" ~p:16 ~tol_ppm:0 ~jitter:0 ~fw:3 ~ng:1 ~gmax:2 ~where:Anywhere));
    ("g6", fun () -> glitch_limit ~claim:"maj5 pad filter, glitches<=2 anywhere: tol" ~p:16 ~jitter:1 ~fw:5 ~ng:2 ~gmax:2) ]
